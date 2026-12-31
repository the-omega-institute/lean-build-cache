//! Stage an exact compiler product from a registered generator and restore a
//! copy whose receipt was authenticated by the caller's publication channel.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (ordinary && listed && !repeated),
))]
fn accepts_archive_entry(ordinary: bool, listed: bool, repeated: bool) -> bool {
    ordinary && listed && !repeated
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (announced == observed && same_digest && same_mode),
))]
fn matches_content(announced: u64, observed: u64, same_digest: bool, same_mode: bool) -> bool {
    announced == observed && same_digest && same_mode
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_schema && same_request && same_inventory),
))]
fn matches_request(same_schema: bool, same_request: bool, same_inventory: bool) -> bool {
    same_schema && same_request && same_inventory
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == if mode & 0o100 != 0 { 0o755u32 } else { 0o644u32 },
))]
fn output_mode(mode: u32) -> u32 {
    if mode & 0o100 != 0 { 0o755 } else { 0o644 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (length != 0 && !has_nul && !has_backslash && !dot && !dot_dot),
))]
fn allowed_component(
    length: usize,
    has_nul: bool,
    has_backslash: bool,
    dot: bool,
    dot_dot: bool,
) -> bool {
    length != 0 && !has_nul && !has_backslash && !dot && !dot_dot
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        accepts_archive_entry, allowed_component, matches_content, matches_request, output_mode,
    };
    use crate::publication_policy::{lowercase_hex, release_metadata_size};
    use flate2::{Compression, read::MultiGzDecoder, write::GzEncoder};
    use serde::{Deserialize, Serialize};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::{OsStr, OsString},
        fs::{self, DirBuilder, File},
        io::{self, Read, Seek},
        os::unix::fs::{DirBuilderExt, PermissionsExt},
        path::{Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    const RECEIPT: &str = "receipt.json";
    const PAYLOAD: &str = "payload.tar.gz";
    const REQUEST: &str = "generated-product-request.json";
    const SCHEMA: &str = "lean-generated-product/v1";
    const MAX_METADATA: u64 = 134_217_728;

    #[derive(Deserialize, Serialize, Eq, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Request {
        source: String,
        input_sha256: String,
        files: Vec<String>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Receipt {
        schema: String,
        request: Request,
        files: Vec<Member>,
        archive: Content,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Member {
        path: String,
        bytes: u64,
        sha256: String,
        mode: u32,
    }

    #[derive(Deserialize, Serialize, Eq, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Content {
        bytes: u64,
        sha256: String,
    }

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Remove only the exclusively created private directory after waiting for the consumer.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    // verus-boundary 61ba345090f48b1b93c423275fea89f27d2e54f51d46804ecced185ce0172de8 Reserve a private sibling of the intended output on the same filesystem.
    fn scratch(destination: &Path) -> Result<Scratch> {
        if destination.file_name().is_none() {
            return Err("expected a destination name".into());
        }
        let parent = destination.parent().ok_or("expected a destination name")?;
        let dir = parent.join(format!(".lean-generated-{}", uuid::Uuid::new_v4().simple()));
        DirBuilder::new().mode(0o700).create(&dir)?;
        Ok(Scratch(dir))
    }

    // verus-boundary 1aa026c7c9fbe1352a79166c7f0bc6a8c81802a3606852d63432d9b2804f79d4 Publish the ready directory without displacing an existing destination, including a concurrent winner.
    fn publish(source: &Path, destination: &Path) -> io::Result<()> {
        use rustix::fs::{CWD, RenameFlags, renameat_with};
        Ok(renameat_with(
            CWD,
            source,
            CWD,
            destination,
            RenameFlags::NOREPLACE,
        )?)
    }

    // verus-boundary 569e977eb596d9345b51b9778b82f419d4dd67afca3594084079afc14f1551d3 Bound and read one regular JSON input from a directory controlled by the caller.
    fn metadata(path: &Path, name: &str) -> Result<Vec<u8>> {
        let file = open_regular(path)?;
        let mut bytes = Vec::new();
        file.take(MAX_METADATA + 1).read_to_end(&mut bytes)?;
        if !release_metadata_size(name, bytes.len() as u64) {
            return Err(format!("invalid metadata size: {}", path.display()).into());
        }
        Ok(bytes)
    }

    // verus-boundary b1c7bcde39171ae61229dcd98102325db47c7eaebc91ef2f51d9b429d380b476 Open one file descriptor without following its final link and confirm it is a regular file.
    fn open_regular(path: &Path) -> Result<File> {
        use rustix::fs::{Mode, OFlags, open};
        let file = File::from(open(
            path,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK,
            Mode::empty(),
        )?);
        if !file.metadata()?.is_file() {
            return Err(format!("expected a regular file: {}", path.display()).into());
        }
        Ok(file)
    }

    // verus-boundary d39ba120298758847fc7f15a122667ff5203c21c636e275c3b1d286fb64b5fec Decode the caller's exact input receipt and normalize the declared regular member order.
    fn read_request(path: &Path) -> Result<Request> {
        let mut request: Request = serde_json::from_slice(&metadata(path, REQUEST)?)?;
        let good_path = |path: &String| {
            path.split('/').all(|part| {
                allowed_component(
                    part.len(),
                    part.contains('\0'),
                    part.contains('\\'),
                    part == ".",
                    part == "..",
                )
            })
        };
        if !lowercase_hex(request.source.as_bytes(), 40)
            || !lowercase_hex(request.input_sha256.as_bytes(), 64)
            || request.files.is_empty()
            || !request.files.iter().all(good_path)
        {
            return Err("invalid generated product request".into());
        }
        request.files.sort_unstable();
        if request.files.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("duplicate generated product path".into());
        }
        Ok(request)
    }

    // verus-boundary 08c80139bf061c9b1027cedb8a2b72a4c79f486e34d7ae7eb2841dbaef21b746 Check a producer-owned directory contains exactly the declared regular files and their directories.
    fn inventory(root: &Path, declared: &[String]) -> Result<()> {
        if !fs::symlink_metadata(root)?.is_dir() {
            return Err("generated product root is not a directory".into());
        }
        let mut directories = BTreeSet::new();
        for path in declared {
            directories.extend(Path::new(path).ancestors().skip(1));
        }
        let mut pending = vec![PathBuf::new()];
        let mut files = BTreeSet::new();
        while let Some(directory) = pending.pop() {
            for entry in fs::read_dir(root.join(&directory))? {
                let entry = entry?;
                let path = directory.join(entry.file_name());
                let kind = entry.file_type()?;
                if kind.is_dir() && directories.contains(path.as_path()) {
                    pending.push(path);
                } else if kind.is_file() {
                    let name = path
                        .into_os_string()
                        .into_string()
                        .map_err(|_| "non-Unicode generated product member")?;
                    files.insert(name);
                } else {
                    return Err(
                        format!("unexpected generated product entry: {}", path.display()).into(),
                    );
                }
            }
        }
        if !files.iter().eq(declared) {
            return Err("generated product files do not match request".into());
        }
        Ok(())
    }

    // verus-boundary f720922cd69e400d1989723f1825a8d3846973c71ce78b495e15264300c8ba29 Stream the original descriptor into the established SHA-256 digest and record its observed length.
    fn content(reader: &mut impl Read) -> io::Result<Content> {
        let mut hash = Sha256::new();
        let bytes = io::copy(reader, &mut hash)?;
        Ok(Content {
            bytes,
            sha256: format!("{:x}", hash.finalize()),
        })
    }

    // verus-boundary fb1593ce621d25697c2dc6b69891d52bfe056a8b9ca6b7b70bd2c3b7a96c402e Borrow the producer file, copy it to the archive and derive the member digest from those exact copied bytes.
    fn add_member(
        archive: &mut tar::Builder<GzEncoder<File>>,
        root: &Path,
        path: &str,
    ) -> Result<Member> {
        let file = open_regular(&root.join(path))?;
        let metadata = file.metadata()?;
        let bytes = metadata.len();
        let mode = output_mode(metadata.permissions().mode());
        let mut hash = Sha256::new();
        let mut read = 0;
        let mut header = tar::Header::new_gnu();
        header.set_entry_type(tar::EntryType::Regular);
        header.set_mode(mode);
        header.set_size(bytes);
        archive.append_data(
            &mut header,
            path,
            &mut ReadHash {
                reader: file.take(bytes),
                digest: &mut hash,
                bytes: &mut read,
            },
        )?;
        if read != bytes {
            return Err("generated product file length changed while staging".into());
        }
        Ok(Member {
            path: path.to_owned(),
            bytes,
            sha256: format!("{:x}", hash.finalize()),
            mode,
        })
    }

    struct ReadHash<'a, R> {
        reader: R,
        digest: &'a mut Sha256,
        bytes: &'a mut u64,
    }

    impl<R: Read> Read for ReadHash<'_, R> {
        // verus-boundary da3a189118481417131adbeacd57e327897622926e7512eb4decac84264f0ae4 Report stream chunks and account for exactly the bytes returned by the underlying descriptor.
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            let count = self.reader.read(buffer)?;
            self.digest.update(&buffer[..count]);
            *self.bytes += count as u64;
            Ok(count)
        }
    }

    // verus-boundary 3e11c10e8b033c790aa00433ad318f75aafb04d61f5879950ae522dd13447210 Materialize a producer's checked archive and receipt privately, then return the digest of the exposed receipt bytes.
    fn stage(request: &Path, product: &Path, destination: &Path) -> Result<String> {
        let request = read_request(request)?;
        inventory(product, &request.files)?;
        let ready = scratch(destination)?;
        let archive_path = ready.0.join(PAYLOAD);
        let mut writer = tar::Builder::new(GzEncoder::new(
            File::create(&archive_path)?,
            Compression::fast(),
        ));
        let mut files = Vec::with_capacity(request.files.len());
        for name in &request.files {
            files.push(add_member(&mut writer, product, name)?);
        }
        writer.into_inner()?.finish()?;
        let archive = content(&mut open_regular(&archive_path)?)?;
        let receipt = Receipt {
            schema: SCHEMA.into(),
            request,
            files,
            archive,
        };
        let bytes = serde_json::to_vec(&receipt)?;
        if !release_metadata_size(RECEIPT, bytes.len() as u64) {
            return Err("generated product receipt exceeds metadata limit".into());
        }
        fs::write(ready.0.join(RECEIPT), &bytes)?;
        publish(&ready.0, destination)?;
        Ok(format!("{:x}", Sha256::digest(&bytes)))
    }

    // verus-boundary 7dfd05cd5f1d3a229b5767342dde8d6e1c710b564fc7819c1474ba7dd7cf57d2 Extract only authenticated regular members, matching declared path, length and digest before calling a consumer.
    fn extract(archive: File, files: &[Member], directory: &Path) -> Result<()> {
        let expected = files
            .iter()
            .map(|row| (row.path.as_str(), row))
            .collect::<BTreeMap<_, _>>();
        let mut seen = BTreeSet::new();
        let mut archive = tar::Archive::new(MultiGzDecoder::new(archive));
        archive.set_ignore_zeros(true);
        for entry in archive.entries()? {
            let mut entry = entry?;
            let path = String::from_utf8(entry.path_bytes().into_owned())?;
            let regular = entry.header().entry_type().is_file();
            let row = expected.get(path.as_str());
            if !accepts_archive_entry(regular, row.is_some(), seen.contains(&path)) {
                return Err(format!("unexpected generated archive member: {path}").into());
            }
            let row = row.ok_or("missing generated receipt entry")?;
            if entry.size() != row.bytes
                || entry.header().mode()? != row.mode
                || row.mode != output_mode(row.mode)
            {
                return Err(format!("generated member size or mode mismatch: {path}").into());
            }
            let output = directory.join(&path);
            fs::create_dir_all(output.parent().ok_or("missing generated member parent")?)?;
            let mut output = File::create_new(output)?;
            let mut hash = Sha256::new();
            let mut read = 0;
            io::copy(
                &mut ReadHash {
                    reader: &mut entry,
                    digest: &mut hash,
                    bytes: &mut read,
                },
                &mut output,
            )?;
            if !matches_content(
                row.bytes,
                read,
                format!("{:x}", hash.finalize()) == row.sha256,
                true,
            ) {
                return Err(format!("generated member contents mismatch: {path}").into());
            }
            output.set_permissions(fs::Permissions::from_mode(row.mode))?;
            seen.insert(path);
        }
        if seen.len() != expected.len() {
            return Err("generated archive is missing declared files".into());
        }
        Ok(())
    }

    // verus-boundary 3437a6b0cd90dab42436b0ee08a32778a6e309a2457c0ab7be27836fcf779dd6 Reobserve the authoritative files after the consumer exits and reject changed bytes, modes or redirected paths.
    fn check_authority(ready: &Path, files: &[Member]) -> Result<()> {
        let root = ready.canonicalize()?;
        if root != ready {
            return Err("generated product consumer replaced the private directory".into());
        }
        for row in files {
            let path = root.join(&row.path);
            if path.canonicalize()? != path {
                return Err(format!("generated product consumer redirected {}", row.path).into());
            }
            let mut file = open_regular(&path)?;
            let actual = content(&mut file)?;
            let same_mode = file.metadata()?.permissions().mode() & 0o7777 == row.mode;
            if !matches_content(
                row.bytes,
                actual.bytes,
                actual.sha256 == row.sha256,
                same_mode,
            ) {
                return Err(format!("generated product consumer changed {}", row.path).into());
            }
        }
        Ok(())
    }

    // verus-boundary 3da0f874d50e4daf86c948a3ae6b3d8b804f7e36ddd55de449ecd64c3881b204 Verify the authorized receipt, copy into a private directory, wait for consumer acceptance and publish only into a vacant destination.
    fn restore(
        request: &Path,
        bundle: &Path,
        trusted_digest: &str,
        destination: &Path,
        check: impl FnOnce(&Path) -> Result<()>,
    ) -> Result<()> {
        let request = read_request(request)?;
        let bytes = metadata(&bundle.join(RECEIPT), RECEIPT)?;
        if format!("{:x}", Sha256::digest(&bytes)) != trusted_digest {
            return Err("generated product receipt digest mismatch".into());
        }
        let receipt: Receipt = serde_json::from_slice(&bytes)?;
        if !matches_request(
            receipt.schema == SCHEMA,
            receipt.request == request,
            receipt.files.iter().map(|row| &row.path).eq(&request.files),
        ) {
            return Err("generated product receipt does not match request".into());
        }
        let mut archive = open_regular(&bundle.join(PAYLOAD))?;
        if content(&mut archive)? != receipt.archive {
            return Err("generated product archive digest or length mismatch".into());
        }
        archive.rewind()?;
        let ready = scratch(destination)?;
        extract(archive, &receipt.files, &ready.0)?;
        let absolute = ready.0.canonicalize()?;
        check(&absolute)?;
        check_authority(&absolute, &receipt.files)?;
        publish(&ready.0, destination)?;
        Ok(())
    }

    // verus-boundary fc9b6d8c46a783ac4dcbc8cff62fa30c96933fe88ec971c3de341eacd023e28b Invoke the consumer selected by the caller and require its actual successful exit before publishing.
    fn consumer(command: &OsStr, args: &[OsString], stage: &Path) -> Result<()> {
        let result = Command::new(command)
            .args(args)
            .arg(stage)
            .stdin(Stdio::null())
            .status()?;
        if !result.success() {
            return Err(format!("generated product consumer failed: {result}").into());
        }
        Ok(())
    }

    // verus-boundary 6810e89383ce4c580f8d068238333ac5b4b830970ceec89aaee1971bedfccf02 Forward the stage or restore operands from the publisher and report the original command outcome.
    pub(crate) fn run(args: &[OsString], restoring: bool) -> ExitCode {
        let result = match (restoring, args) {
            (false, [request, product, output]) => stage(Path::new(request), Path::new(product), Path::new(output))
                .map(|digest| println!("{digest}")),
            (true, [request, bundle, digest, output, separator, command, args @ ..])
                if separator == "--" => digest.to_str()
                    .ok_or_else(|| "invalid trusted receipt digest".into())
                    .and_then(|digest| restore(
                        Path::new(request), Path::new(bundle), digest, Path::new(output),
                        |path| consumer(command, args, path),
                    )),
            _ => Err("expected stage-generated-product REQUEST PRODUCT DESTINATION or restore-generated-product REQUEST BUNDLE RECEIPT-SHA256 DESTINATION -- CONSUMER [ARG ...]".into()),
        };
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        struct Fixture {
            directory: Scratch,
            request: PathBuf,
            product: PathBuf,
            bundle: PathBuf,
            output: PathBuf,
        }

        impl Fixture {
            fn new() -> Result<Self> {
                let directory = scratch(&std::env::temp_dir().canonicalize()?.join("unused"))?;
                let request = directory.0.join("request.json");
                let product = directory.0.join("producer");
                let bundle = directory.0.join("bundle");
                let output = directory.0.join("output");
                fs::write(&request, br#"{
                    "source":"0123456789abcdef0123456789abcdef01234567",
                    "input_sha256":"4141414141414141414141414141414141414141414141414141414141414141",
                    "files":["native/main.o","lib/Foo.olean"]
                }"#)?;
                fs::create_dir_all(product.join("lib"))?;
                fs::create_dir(product.join("native"))?;
                fs::write(product.join("lib/Foo.olean"), b"olean")?;
                fs::write(product.join("native/main.o"), b"object")?;
                Ok(Self {
                    directory,
                    request,
                    product,
                    bundle,
                    output,
                })
            }

            fn stage(&self) -> Result<String> {
                stage(&self.request, &self.product, &self.bundle)
            }

            fn restore(&self, digest: &str, check: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
                restore(&self.request, &self.bundle, digest, &self.output, check)
            }
        }

        #[test]
        fn consumer_accepts_both_outputs_before_they_become_visible() -> Result<()> {
            let f = Fixture::new()?;
            let digest = f.stage()?;
            // The producer can be gone by the time a separate input consumer runs.
            fs::remove_dir_all(&f.product)?;
            f.restore(&digest, |path| {
                assert!(!f.output.exists());
                assert_eq!(path.parent(), Some(f.directory.0.as_path()));
                assert_eq!(fs::read(path.join("lib/Foo.olean"))?, b"olean");
                assert_eq!(fs::read(path.join("native/main.o"))?, b"object");
                fs::create_dir(path.join("projection"))?;
                std::os::unix::fs::symlink("../lib/Foo.olean", path.join("projection/Foo.olean"))?;
                Ok(())
            })?;
            assert_eq!(fs::read(f.output.join("projection/Foo.olean"))?, b"olean");
            assert_eq!(fs::read(f.output.join("native/main.o"))?, b"object");
            Ok(())
        }

        #[test]
        fn rejects_extra_missing_and_linked_producer_files() -> Result<()> {
            let f = Fixture::new()?;
            let native = f.product.join("native/main.o");
            fs::write(f.product.join("native/extra.o"), b"extra")?;
            assert!(f.stage().is_err());
            assert!(!f.bundle.exists());
            fs::remove_file(f.product.join("native/extra.o"))?;
            fs::remove_file(&native)?;
            assert!(f.stage().is_err());
            assert!(!f.bundle.exists());
            std::os::unix::fs::symlink("../lib/Foo.olean", &native)?;
            assert!(f.stage().is_err());
            assert!(!f.bundle.exists());
            Ok(())
        }

        #[test]
        fn untrusted_receipt_and_archive_are_never_given_to_the_consumer() -> Result<()> {
            let f = Fixture::new()?;
            let digest = f.stage()?;
            let absent = |_path: &Path| -> Result<()> { panic!("verified consumer must not run") };
            assert!(f.restore(&"9".repeat(64), absent).is_err());
            let replacement = f.directory.0.join("replacement");
            fs::write(f.product.join("native/main.o"), b"forged")?;
            let replacement_digest = stage(&f.request, &f.product, &replacement)?;
            assert_ne!(replacement_digest, digest);
            let result = restore(&f.request, &replacement, &digest, &f.output, absent);
            assert_eq!(
                result.unwrap_err().to_string(),
                "generated product receipt digest mismatch"
            );
            let request = fs::read_to_string(&f.request)?;
            fs::write(
                &f.request,
                request.replace(&"41".repeat(32), &"42".repeat(32)),
            )?;
            assert!(f.restore(&digest, absent).is_err());
            fs::write(&f.request, request)?;
            let path = f.bundle.join(PAYLOAD);
            let archive = fs::read(&path)?;
            fs::write(&path, &archive[..archive.len() - 1])?;
            assert!(f.restore(&digest, absent).is_err());
            let mut changed = archive;
            changed[8] ^= 1;
            fs::write(&path, changed)?;
            assert!(f.restore(&digest, absent).is_err());
            assert!(!f.output.exists());
            Ok(())
        }

        #[test]
        fn rejects_malformed_archive_inventory_even_with_an_authenticated_receipt() -> Result<()> {
            let f = Fixture::new()?;
            f.stage()?;
            let receipt_path = f.bundle.join(RECEIPT);
            let mut receipt: Receipt = serde_json::from_slice(&fs::read(&receipt_path)?)?;
            let payload = f.bundle.join(PAYLOAD);
            let absent = |_path: &Path| -> Result<()> { panic!("verified consumer must not run") };
            for files in [
                vec![("lib/Foo.olean", b"olean".as_slice())],
                vec![
                    ("lib/Foo.olean", b"olean".as_slice()),
                    ("native/main.o", b"object"),
                    ("extra", b"?"),
                ],
                vec![
                    ("lib/Foo.olean", b"olean".as_slice()),
                    ("native/main.o", b"badobj"),
                ],
                vec![
                    ("lib/Foo.olean", b"olean".as_slice()),
                    ("lib/Foo.olean", b"olean"),
                ],
            ] {
                let mut archive =
                    tar::Builder::new(GzEncoder::new(File::create(&payload)?, Compression::fast()));
                for (path, data) in files {
                    let mut header = tar::Header::new_gnu();
                    header.set_entry_type(tar::EntryType::Regular);
                    header.set_mode(0o644);
                    header.set_size(data.len() as u64);
                    archive.append_data(&mut header, path, data)?;
                }
                archive.into_inner()?.finish()?;
                receipt.archive = content(&mut open_regular(&payload)?)?;
                let bytes = serde_json::to_vec(&receipt)?;
                fs::write(&receipt_path, &bytes)?;
                assert!(
                    f.restore(&format!("{:x}", Sha256::digest(&bytes)), absent)
                        .is_err()
                );
                assert!(!f.output.exists());
            }
            Ok(())
        }

        #[test]
        fn consumer_rejection_cleans_scratch_and_an_existing_destination_survives() -> Result<()> {
            let f = Fixture::new()?;
            let digest = f.stage()?;
            let mut scratch_path = None;
            let result = f.restore(&digest, |path| {
                scratch_path = Some(path.to_owned());
                Err("consumer interrupted".into())
            });
            assert_eq!(result.unwrap_err().to_string(), "consumer interrupted");
            assert!(!scratch_path.unwrap().exists());
            assert!(!f.output.exists());

            let result = f.restore(&digest, |_| {
                fs::create_dir(&f.output)?;
                fs::write(f.output.join("retained"), b"concurrent winner")?;
                Ok(())
            });
            assert!(result.is_err());
            assert_eq!(fs::read(f.output.join("retained"))?, b"concurrent winner");
            assert!(!f.output.join("lib").exists());
            Ok(())
        }

        #[test]
        fn rejects_consumer_changes_to_authoritative_files_before_publication() -> Result<()> {
            let f = Fixture::new()?;
            let digest = f.stage()?;
            let result = f.restore(&digest, |path| {
                fs::write(path.join("lib/Foo.olean"), b"unsafe")?;
                Ok(())
            });
            assert!(result.is_err());
            assert!(!f.output.exists());
            Ok(())
        }
    }
}
