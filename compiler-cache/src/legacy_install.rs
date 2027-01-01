// Copyright 2026 The Omega Institute
// SPDX-License-Identifier: Apache-2.0

//! Restore one verified legacy compiler frame from a physical generation volume.
//!
//! Ported from trureturing-tools 46ede580, lean_cache_generation.install_frame
//! and lean_release_index.extract_frame. The caller owns the trusted range and
//! the checked checkout directory. A corrupt frame ends the caller's range.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

spec fn next_component(component: u8, byte: u8) -> u8 {
    if byte == b'.' && component < 2 { (component + 1) as u8 } else { 3 }
}

spec fn path_tail(bytes: Seq<u8>, component: u8) -> bool
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        component == 3
    } else if bytes[0] == b'/' {
        component == 3 && path_tail(bytes.drop_first(), 0)
    } else {
        path_tail(bytes.drop_first(), next_component(component, bytes[0]))
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    ensures next == next_component(component, byte), next <= 3,
))]
fn component_byte(component: u8, byte: u8) -> u8 {
    if byte == b'.' && component < 2 {
        component + 1
    } else {
        3
    }
}

// Empty, dot, and dot-dot components have states 0, 1 and 2. Every other
// component has state 3. Match the archive spelling before joining any path.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == path_tail(path@, 0)))]
fn safe_path(path: &[u8]) -> bool {
    let mut component = 0u8;
    let mut i = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(path@.skip(0) == path@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= path.len(), component <= 3,
            path_tail(path@.skip(i as int), component) == path_tail(path@, 0),
        decreases path.len() - i,
    ))]
    while i < path.len() {
        let byte = path[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(path@.skip(i as int)[0] == byte);
            assert(path@.skip(i as int).drop_first() == path@.skip(i as int + 1));
            reveal_with_fuel(path_tail, 2);
        }
        if byte == b'/' {
            if component != 3 {
                return false;
            }
            component = 0;
        } else {
            component = component_byte(component, byte);
        }
        i += 1;
    }
    component == 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    ensures n <= block.len(),
        forall |i:int| 0 <= i < n ==> block@[i] == 0,
        n < block.len() ==> block@[n as int] != 0,
))]
fn zero_prefix(block: &[u8]) -> usize {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n <= block.len(), forall |i:int| 0 <= i < n ==> block@[i] == 0,
        decreases block.len() - n,
    ))]
    while n < block.len() && block[n] == 0 {
        n += 1;
    }
    n
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EntryAction {
    InvalidPath,
    InvalidMember,
    Ignore,
    Stage,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action =>
    ensures action == if !path_tail(path@, 0) { EntryAction::InvalidPath }
        else if !regular || !declared_first { EntryAction::InvalidMember }
        else if retired { EntryAction::Ignore }
        else { EntryAction::Stage },
))]
fn entry_action(path: &[u8], regular: bool, declared_first: bool, retired: bool) -> EntryAction {
    if !safe_path(path) {
        EntryAction::InvalidPath
    } else if !regular || !declared_first {
        EntryAction::InvalidMember
    } else if retired {
        EntryAction::Ignore
    } else {
        EntryAction::Stage
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (length_left == 0 && digest_matches && paths_left == 0),
))]
fn frame_complete(length_left: u64, digest_matches: bool, paths_left: usize) -> bool {
    length_left == 0 && digest_matches && paths_left == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (actual == declared)))]
fn artifact_complete(actual: u64, declared: u64) -> bool {
    actual == declared
}

#[cfg_attr(verus_keep_ghost, verus_spec(omit =>
    ensures omit == ((stratalint && raw_report) || (inspector && (report_zip || inputs))),
))]
fn retired_report(
    stratalint: bool,
    raw_report: bool,
    inspector: bool,
    report_zip: bool,
    inputs: bool,
) -> bool {
    (stratalint && raw_report) || (inspector && (report_zip || inputs))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExistingFile {
    Unsafe,
    Compare,
    Conflict,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice =>
    ensures choice == if symlink { ExistingFile::Unsafe }
        else if regular { ExistingFile::Compare } else { ExistingFile::Conflict },
))]
fn existing_file(symlink: bool, regular: bool) -> ExistingFile {
    if symlink {
        ExistingFile::Unsafe
    } else if regular {
        ExistingFile::Compare
    } else {
        ExistingFile::Conflict
    }
}

enum LocalState {
    Missing,
    Equal,
    Conflict,
}

#[cfg(verus_keep_ghost)]
verus! {

trait LocalFiles: Sized {
    type Error;

    spec fn observed(self, file: &str) -> (Self, Result<LocalState, Self::Error>);
    spec fn marked(self, file: &str) -> Self;
    fn observe(&mut self, file: &str) -> (r: Result<LocalState, Self::Error>)
        ensures (*final(self), r) == old(self).observed(file);
    fn mark(&mut self, file: &str)
        ensures *final(self) == old(self).marked(file);
}

spec fn inspected<L: LocalFiles>(local: L, files: Seq<&str>) -> (L, Result<bool, L::Error>)
    decreases files.len(),
{
    if files.len() == 0 {
        (local, Ok(true))
    } else {
        let (local, result) = local.observed(files[0]);
        match result {
            Err(e) => (local, Err(e)),
            Ok(LocalState::Conflict) => (local, Ok(false)),
            Ok(LocalState::Equal) => inspected(local, files.drop_first()),
            Ok(LocalState::Missing) => inspected(local.marked(files[0]), files.drop_first()),
        }
    }
}

}

#[cfg(not(verus_keep_ghost))]
trait LocalFiles {
    type Error;
    fn observe(&mut self, file: &str) -> Result<LocalState, Self::Error>;
    fn mark(&mut self, file: &str);
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures (*final(local), result) == inspected(*old(local), files@),
))]
fn inspect_files<L: LocalFiles>(local: &mut L, files: &[&str]) -> Result<bool, L::Error> {
    let mut i = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(files@.skip(0) == files@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= files.len(),
            inspected(*local, files@.skip(i as int)) == inspected(*old(local), files@),
        ensures i == files.len(),
            inspected(*local, files@.skip(i as int)) == inspected(*old(local), files@),
        decreases files.len() - i,
    ))]
    while i < files.len() {
        let file = files[i];
        #[cfg(verus_keep_ghost)]
        let before: Ghost<L> = verus_exec_expr!(Ghost(*local));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(files@.skip(i as int)[0] == file);
            assert(files@.skip(i as int).drop_first() == files@.skip(i as int + 1));
            reveal_with_fuel(inspected, 2);
        }
        let result = local.observe(file);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before@.observed(file) == (*local, result));
        }
        match result? {
            LocalState::Missing => local.mark(file),
            LocalState::Equal => {}
            LocalState::Conflict => return Ok(false),
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(i == files.len());
        assert(files@.skip(i as int) == Seq::<&str>::empty());
        reveal_with_fuel(inspected, 2);
    }
    Ok(true)
}

#[cfg(verus_keep_ghost)]
verus! {

trait FrameIo: Sized {
    type Error;
    type Stage;
    type Missing;

    spec fn staged(self) -> (Self, Result<Self::Stage, Self::Error>);
    spec fn inspected(self, stage: &Self::Stage) -> (Self, Result<Option<Self::Missing>, Self::Error>);
    spec fn linked(self, stage: &Self::Stage, missing: Self::Missing) -> (Self, Result<(), Self::Error>);

    fn stage(&mut self) -> (r: Result<Self::Stage, Self::Error>)
        ensures (*final(self), r) == old(self).staged();
    fn inspect(&mut self, stage: &Self::Stage) -> (r: Result<Option<Self::Missing>, Self::Error>)
        ensures (*final(self), r) == old(self).inspected(stage);
    fn link(&mut self, stage: &Self::Stage, missing: Self::Missing) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).linked(stage, missing);
}

spec fn frame_result<I: FrameIo>(io: I) -> (I, Result<bool, I::Error>) {
    let (io, stage) = io.staged();
    match stage {
        Err(e) => (io, Err(e)),
        Ok(stage) => {
            let (io, missing) = io.inspected(&stage);
            match missing {
                Err(e) => (io, Err(e)),
                Ok(None) => (io, Ok(false)),
                Ok(Some(missing)) => {
                    let (io, linked) = io.linked(&stage, missing);
                    (io, match linked { Err(e) => Err(e), Ok(()) => Ok(true) })
                },
            }
        },
    }
}

}

#[cfg(not(verus_keep_ghost))]
trait FrameIo {
    type Error;
    type Stage;
    type Missing;

    fn stage(&mut self) -> Result<Self::Stage, Self::Error>;
    fn inspect(&mut self, stage: &Self::Stage) -> Result<Option<Self::Missing>, Self::Error>;
    fn link(&mut self, stage: &Self::Stage, missing: Self::Missing) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures (*final(io), result) == frame_result(*old(io)),
))]
fn install_frame<I: FrameIo>(io: &mut I) -> Result<bool, I::Error> {
    let stage = io.stage()?;
    let Some(missing) = io.inspect(&stage)? else {
        return Ok(false);
    };
    io.link(&stage, missing)?;
    Ok(true)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        EntryAction, ExistingFile, FrameIo, LocalFiles, LocalState, artifact_complete,
        entry_action, existing_file, frame_complete, inspect_files, install_frame, retired_report,
        zero_prefix,
    };
    use crate::module_promotion::runtime::Scratch;
    use flate2::bufread::GzDecoder;
    use rustix::fs::{AtFlags, FileType, Mode, OFlags, fstat, open, openat, statat};
    use rustix::io::Errno;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeSet;
    use std::error::Error;
    use std::fs::{self, File, FileTimes};
    use std::io::{self, BufRead, BufReader, Read, Take};
    use std::os::fd::OwnedFd;
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const INCOMPLETE: &str = "Release member checksum, size or inventory mismatch";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::CLOEXEC)
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW);

    struct FrameInput<'a> {
        compressed: Take<&'a mut dyn Read>,
        digest: Sha256,
    }

    impl Read for FrameInput<'_> {
        // verus-boundary 9d43def2ba7f3224757089d5174c574215f1f5f6b546f3b450571daaeee17116 Read only the bytes allowed by std::io::Take and hash exactly those compressed bytes.
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let n = self.compressed.read(buf)?;
            self.digest.update(&buf[..n]);
            Ok(n)
        }
    }

    type Compressed<'a> = BufReader<FrameInput<'a>>;

    struct GzipFrame<'a> {
        member: Option<GzDecoder<Compressed<'a>>>,
        end: Option<Compressed<'a>>,
    }

    impl Read for GzipFrame<'_> {
        // verus-boundary 1f0ff7d05aab549bdfe8123ac468b9e9b16b3018b5300d54e874b09b61f1ba06 Drain native gzip members in order. The explicit zero-padding check matches the legacy gzip reader between members and at EOF.
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if buf.is_empty() || self.end.is_some() {
                return Ok(0);
            }
            loop {
                let member = self
                    .member
                    .as_mut()
                    .ok_or_else(|| io::Error::other(INCOMPLETE))?;
                let n = member.read(buf)?;
                if n != 0 {
                    return Ok(n);
                }
                let mut input = self
                    .member
                    .take()
                    .ok_or_else(|| io::Error::other(INCOMPLETE))?
                    .into_inner();
                loop {
                    let block = input.fill_buf()?;
                    if block.is_empty() {
                        self.end = Some(input);
                        return Ok(0);
                    }
                    let n = zero_prefix(block);
                    let next_member = n < block.len();
                    input.consume(n);
                    if next_member {
                        break;
                    }
                }
                self.member = Some(GzDecoder::new(input));
            }
        }
    }

    // verus-boundary bea318aa5c15db7e31f0ee7ea086b8d57b293002f9bdfb253977434bf22684ae Decode the tar mtime and any PAX override into a native timestamp shared by atime and mtime.
    fn archive_time(entry: &mut tar::Entry<'_, &mut GzipFrame<'_>>) -> Result<SystemTime> {
        let mut override_bytes = None;
        if let Some(extensions) = entry.pax_extensions()? {
            for item in extensions {
                let item = item?;
                if item.key_bytes() == b"mtime" {
                    override_bytes = Some(item.value_bytes().to_vec());
                }
            }
        }
        let time = if let Some(bytes) = override_bytes {
            let seconds = std::str::from_utf8(&bytes)?.parse::<f64>()?;
            let elapsed = Duration::try_from_secs_f64(seconds.abs())?;
            if seconds.is_sign_negative() {
                UNIX_EPOCH.checked_sub(elapsed)
            } else {
                UNIX_EPOCH.checked_add(elapsed)
            }
        } else {
            UNIX_EPOCH.checked_add(Duration::from_secs(entry.header().mtime()?))
        };
        time.ok_or_else(|| "invalid tar mtime".into())
    }

    // verus-boundary dd551c73221a02a53f3a7a73295e53530ccb4ff63481f486f55d9d6d17702c8f Copy one checked regular entry to an exclusive file in the private stage and preserve its archived mode and time.
    fn stage_file(
        entry: &mut tar::Entry<'_, &mut GzipFrame<'_>>,
        path: &Path,
        name: &str,
    ) -> Result<()> {
        let parent = path.parent().ok_or("missing staged compiler parent")?;
        fs::create_dir_all(parent)?;
        let mut output = File::create_new(path)?;
        let declared = entry.size();
        if !artifact_complete(io::copy(entry, &mut output)?, declared) {
            return Err(format!("truncated artifact: {name}").into());
        }
        output.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
        let time = archive_time(entry)?;
        output.set_times(FileTimes::new().set_accessed(time).set_modified(time))?;
        Ok(())
    }

    // verus-boundary 4f4fa9d76a44d7513e8704f1fcfc0dd7ebce04c5229ef77539ed9bef6e3326b1 Observe the native path text and apply the legacy retired-report predicate.
    fn retired(path: &Path) -> bool {
        let parent = path.parent();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        retired_report(
            parent == Some(Path::new("stratalint")),
            name.starts_with("raw-lean-report.json"),
            parent == Some(Path::new("lean-inspector")),
            name.starts_with("report.zip"),
            name == "inputs.json",
        )
    }

    // verus-boundary c5c2f0425c86f20f9148eb64a1ee54f4f6c1b475d4ac209ae2a0e50389fd293d Open a directory without following the last component. A missing root or directory is an absent artifact, and other native errors retain their kind.
    fn directory(outcome: rustix::io::Result<OwnedFd>, target: &Path) -> Result<Option<OwnedFd>> {
        match outcome {
            Ok(dir) => Ok(Some(dir)),
            Err(Errno::NOENT) => Ok(None),
            Err(Errno::LOOP | Errno::NOTDIR) => {
                Err(format!("unsafe local build path: {}", target.display()).into())
            }
            Err(error) => Err(error.into()),
        }
    }

    // verus-boundary 464cecd2d1e0f387311d588e594084625781583247298253c98ac83c02776db7 Hash the native file from its current descriptor without reopening its path.
    fn digest(mut file: File) -> Result<[u8; 32]> {
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        Ok(hash.finalize().into())
    }

    // verus-boundary 9390e14de2ae8e569f7ed7c9d7231de5441dd7ac124d16c25d160337e551ddfc Observe the destination via no-follow directory descriptors and hash regular files through the opened handles.
    fn local_state(destination: &Path, stage: &Path, name: &str) -> Result<LocalState> {
        let relative = Path::new(name);
        let target = destination.join(relative);
        let Some(mut dir) = directory(open(destination, DIRECTORY, Mode::empty()), &target)? else {
            return Ok(LocalState::Missing);
        };
        let parent = relative.parent().ok_or("missing local compiler parent")?;
        for part in parent.components() {
            let Some(child) = directory(
                openat(&dir, part.as_os_str(), DIRECTORY, Mode::empty()),
                &target,
            )?
            else {
                return Ok(LocalState::Missing);
            };
            dir = child;
        }
        let leaf = relative.file_name().ok_or("invalid local compiler path")?;
        let meta = match statat(&dir, leaf, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(meta) => meta,
            Err(Errno::NOENT) => return Ok(LocalState::Missing),
            Err(error) => return Err(error.into()),
        };
        let kind = FileType::from_raw_mode(meta.st_mode);
        match existing_file(kind == FileType::Symlink, kind == FileType::RegularFile) {
            ExistingFile::Unsafe => {
                Err(format!("unsafe local build path: {}", target.display()).into())
            }
            ExistingFile::Conflict => Ok(LocalState::Conflict),
            ExistingFile::Compare => {
                let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK;
                let file = match openat(&dir, leaf, flags, Mode::empty()) {
                    Ok(file) => file,
                    Err(Errno::LOOP) => {
                        return Err(format!("unsafe local build path: {}", target.display()).into());
                    }
                    Err(error) => return Err(error.into()),
                };
                if FileType::from_raw_mode(fstat(&file)?.st_mode) != FileType::RegularFile {
                    return Ok(LocalState::Conflict);
                }
                if digest(file.into())? == digest(File::open(stage.join(relative))?)? {
                    Ok(LocalState::Equal)
                } else {
                    Ok(LocalState::Conflict)
                }
            }
        }
    }

    struct VerifiedStage {
        scratch: Scratch,
        files: BTreeSet<String>,
    }

    struct Local<'a> {
        destination: &'a Path,
        scratch: &'a Path,
        missing: BTreeSet<String>,
    }

    impl LocalFiles for Local<'_> {
        type Error = Box<dyn Error>;

        // verus-boundary 5358443a8dda9837f169d128ead0539f0f5772c48f09d161b00372fdbaaf41fb Observe one filesystem path relative to the already checked destination.
        fn observe(&mut self, name: &str) -> Result<LocalState> {
            local_state(self.destination, self.scratch, name)
        }

        // verus-boundary 2a774ae534cbee7eb5eb3262d8ce431388cb872dc467109e3da031c72758b55d Insert the selected native path string into the missing set.
        fn mark(&mut self, name: &str) {
            self.missing.insert(name.to_owned());
        }
    }

    struct Reader<'a> {
        source: &'a mut dyn Read,
        bytes: u64,
        sha: &'a str,
        expected: BTreeSet<&'a str>,
        destination: &'a Path,
    }

    impl FrameIo for Reader<'_> {
        type Error = Box<dyn Error>;
        type Stage = VerifiedStage;
        type Missing = BTreeSet<String>;

        // verus-boundary e2006d67d1e7429336f2d31cb0ce5f38f4ae21eddae9845298f6a9bc17f65120 Bind native gzip/tar entries and the exclusive Scratch to the checked admission, extraction and frame-completion decisions.
        fn stage(&mut self) -> Result<VerifiedStage> {
            let parent = self
                .destination
                .parent()
                .ok_or("missing compiler build parent")?;
            let prefix = format!("legacy-compiler-frame-{}", uuid::Uuid::new_v4().simple());
            let scratch = Scratch::named(parent, &prefix)?;
            let input = FrameInput {
                compressed: (&mut self.source as &mut dyn Read).take(self.bytes),
                digest: Sha256::new(),
            };
            let mut gzip = GzipFrame {
                member: Some(GzDecoder::new(BufReader::new(input))),
                end: None,
            };
            let mut pending = self.expected.clone();
            let mut files = BTreeSet::new();
            {
                let mut archive = tar::Archive::new(&mut gzip);
                for entry in archive.entries()? {
                    let mut entry = entry?;
                    let name = std::str::from_utf8(&entry.path_bytes())?.to_owned();
                    let path = Path::new(&name);
                    let kind = entry.header().entry_type();
                    let regular = matches!(kind.as_byte(), 0 | b'0' | b'7' | b'S');
                    match entry_action(
                        name.as_bytes(),
                        regular,
                        pending.remove(name.as_str()),
                        retired(path),
                    ) {
                        EntryAction::InvalidPath => {
                            return Err(format!("invalid member path: {name}").into());
                        }
                        EntryAction::InvalidMember => {
                            return Err(format!("invalid archived member path: {name}").into());
                        }
                        EntryAction::Ignore => {}
                        EntryAction::Stage => {
                            stage_file(&mut entry, &scratch.0.join(path), &name)?;
                            files.insert(name);
                        }
                    }
                }
            }
            io::copy(&mut gzip, &mut io::sink())?;
            let input = gzip.end.ok_or(INCOMPLETE)?.into_inner();
            let digest = format!("{:x}", input.digest.finalize());
            if !frame_complete(input.compressed.limit(), digest == self.sha, pending.len()) {
                return Err(INCOMPLETE.into());
            }
            Ok(VerifiedStage { scratch, files })
        }

        // verus-boundary fc21877fec5774e591c31eabc6a19625be2e9fde45886e75ddf051de61cc85a3 Bind the sorted native stage paths and filesystem adapters to the checked conflict scan.
        fn inspect(&mut self, stage: &VerifiedStage) -> Result<Option<BTreeSet<String>>> {
            let names: Vec<_> = stage.files.iter().map(String::as_str).collect();
            let mut local = Local {
                destination: self.destination,
                scratch: &stage.scratch.0,
                missing: BTreeSet::new(),
            };
            if !inspect_files(&mut local, &names)? {
                return Ok(None);
            }
            Ok(Some(local.missing))
        }

        // verus-boundary a087a1e954eb8985903a0c7353d9a7aff1fa3840365944aae175dbc20efdddd4 Pass the owned private stage and preflighted missing paths to the existing no-follow installer and rollback.
        fn link(&mut self, stage: &VerifiedStage, missing: BTreeSet<String>) -> Result<()> {
            Ok(crate::scoped_install::install(
                self.destination,
                &stage.scratch.0,
                &missing,
            )?)
        }
    }

    /// Consume one validated row from the current range, leaving the next frame
    /// unread. Both successful installation and conflict consume exactly the
    /// frame; an error stops the caller's range at its first failure.
    // verus-boundary c36cd7f38020574911fd551b6e8d5d18dcac591e77c36ce4720c6a8d6e2c4c74 Borrow the caller's native Read and JSON row, then bind the checked frame flow to the real checkout destination.
    pub(crate) fn install(
        reader: &mut dyn Read,
        row: &Value,
        name: &str,
        destination: &Path,
    ) -> Result<bool> {
        let invalid = || format!("invalid generation target or extent: {name}");
        let bytes = row["bytes"]
            .as_u64()
            .filter(|size| *size > 0)
            .ok_or_else(invalid)?;
        let sha = row["sha256"].as_str().ok_or_else(invalid)?;
        let paths = row["paths"].as_array().ok_or_else(invalid)?;
        let expected = paths
            .iter()
            .map(|value| value.as_str().ok_or_else(invalid))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        install_frame(&mut Reader {
            source: reader,
            bytes,
            sha,
            expected,
            destination,
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::{Compression, write::GzEncoder};
        use serde_json::json;
        use std::io::{Cursor, Write};
        use std::os::unix::fs::symlink;

        const CORE: &str = "lib/lean/Core.olean";
        const TRACE: &str = "lib/lean/Core.trace";
        const SIDE: &str = "lib/lean/Side.olean";

        fn private() -> Result<Scratch> {
            let name = format!("legacy-install-test-{}", uuid::Uuid::new_v4().simple());
            Scratch::named(&std::env::temp_dir(), &name)
        }

        fn compressed(entries: &[(&str, &[u8])]) -> Result<Vec<u8>> {
            let mut tar = tar::Builder::new(Vec::new());
            for (name, bytes) in entries {
                let mut header = tar::Header::new_ustar();
                header.set_mode(0o644);
                header.set_mtime(19);
                header.set_size(bytes.len() as u64);
                tar.append_data(&mut header, name, *bytes)?;
            }
            gzip(&tar.into_inner()?)
        }

        fn gzip(bytes: &[u8]) -> Result<Vec<u8>> {
            let mut encoder = GzEncoder::new(Vec::new(), Compression::fast());
            encoder.write_all(bytes)?;
            Ok(encoder.finish()?)
        }

        fn row(bytes: &[u8], paths: &[&str]) -> Value {
            json!({"bytes": bytes.len(), "sha256": format!("{:x}", Sha256::digest(bytes)), "paths": paths})
        }

        struct ShortReads<R>(R);
        impl<R: Read> Read for ShortReads<R> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                let max = buf.len().min(7);
                self.0.read(&mut buf[..max])
            }
        }

        #[test]
        fn legacy_install_keeps_adjacent_frame_and_identical_files() -> Result<()> {
            let temp = private()?;
            let build = temp.0.join("build");
            let mut first = compressed(&[(CORE, b"artifact"), (TRACE, b"trace")])?;
            first.extend_from_slice(&[0; 12]);
            first.extend_from_slice(&gzip(b"")?);
            let next = compressed(&[(SIDE, b"next artifact")])?;
            let mut both = ShortReads(Cursor::new([first.as_slice(), next.as_slice()].concat()));
            let core = row(&first, &[CORE, TRACE]);
            let side = row(&next, &[SIDE]);
            assert!(install(&mut both, &core, "Core", &build)?);
            assert_eq!(both.0.position(), first.len() as u64);
            assert!(install(&mut both, &side, "Side", &build)?);
            assert_eq!(both.0.position(), (first.len() + next.len()) as u64);
            let path = build.join(CORE);
            let before = fs::metadata(&path)?;
            assert_eq!(before.modified()?, UNIX_EPOCH + Duration::from_secs(19));
            assert_eq!(before.permissions().mode() & 0o777, 0o644);
            fs::remove_file(build.join(TRACE))?;
            assert!(install(&mut first.as_slice(), &core, "Core", &build)?);
            use std::os::unix::fs::MetadataExt;
            assert_eq!(fs::metadata(&path)?.ino(), before.ino());
            assert_eq!(fs::read(build.join(TRACE))?, b"trace");
            assert_eq!(fs::read(build.join(SIDE))?, b"next artifact");
            Ok(())
        }

        #[test]
        fn legacy_install_conflict_and_link_leave_frame_uninstalled() -> Result<()> {
            let temp = private()?;
            let build = temp.0.join("build");
            fs::create_dir(&build)?;
            let first = compressed(&[("a", b"missing"), ("z", b"candidate")])?;
            let spec = row(&first, &["a", "z"]);
            fs::write(build.join("z"), b"existing")?;
            let mut stream = Cursor::new([first.as_slice(), b"next frame"].concat());
            assert!(!install(&mut stream, &spec, "Core", &build)?);
            assert_eq!(stream.position(), first.len() as u64);
            assert!(!build.join("a").exists());
            assert_eq!(fs::read(build.join("z"))?, b"existing");
            fs::remove_file(build.join("z"))?;
            let outside = temp.0.join("outside");
            fs::write(&outside, b"outside")?;
            symlink(&outside, build.join("z"))?;
            let error = install(&mut first.as_slice(), &spec, "Core", &build).unwrap_err();
            assert!(error.to_string().starts_with("unsafe local build path: "));
            assert_eq!(fs::read(&outside)?, b"outside");
            assert!(!build.join("a").exists());

            let parent = temp.0.join("external-directory");
            fs::create_dir(&parent)?;
            symlink(&parent, build.join("linked"))?;
            let frame = compressed(&[("linked/file", b"candidate")])?;
            let error = install(
                &mut frame.as_slice(),
                &row(&frame, &["linked/file"]),
                "Core",
                &build,
            )
            .unwrap_err();
            assert!(error.to_string().starts_with("unsafe local build path: "));
            assert!(!parent.join("file").exists());
            Ok(())
        }

        #[test]
        fn legacy_install_rejects_first_invalid_entry_before_bad_digest() -> Result<()> {
            let temp = private()?;
            let build = temp.0.join("build");
            let frame = compressed(&[(CORE, b"artifact"), (SIDE, b"undeclared")])?;
            let mut spec = row(&frame, &[CORE]);
            spec["sha256"] = json!("0".repeat(64));
            let error = install(&mut frame.as_slice(), &spec, "Core", &build).unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("invalid archived member path: {SIDE}")
            );
            assert!(!build.exists());

            let repeated = compressed(&[(CORE, b"artifact"), (CORE, b"duplicate")])?;
            let error = install(
                &mut repeated.as_slice(),
                &row(&repeated, &[CORE]),
                "Core",
                &build,
            )
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("invalid archived member path: {CORE}")
            );
            assert!(!build.exists());
            Ok(())
        }

        #[test]
        fn legacy_install_rejects_missing_digest_and_truncated_frames() -> Result<()> {
            let temp = private()?;
            let build = temp.0.join("build");
            let frame = compressed(&[(CORE, b"artifact")])?;
            let missing = row(&frame, &[CORE, TRACE]);
            let error = install(&mut frame.as_slice(), &missing, "Core", &build).unwrap_err();
            assert_eq!(error.to_string(), INCOMPLETE);
            let mut bad = row(&frame, &[CORE]);
            bad["sha256"] = json!("0".repeat(64));
            let error = install(&mut frame.as_slice(), &bad, "Core", &build).unwrap_err();
            assert_eq!(error.to_string(), INCOMPLETE);
            let mut short = &frame[..frame.len() - 1];
            assert!(install(&mut short, &row(&frame, &[CORE]), "Core", &build).is_err());
            assert!(!build.exists());
            Ok(())
        }
    }
}
