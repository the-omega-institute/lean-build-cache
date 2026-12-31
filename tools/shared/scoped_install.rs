//! Install authenticated files from a private stage on the destination filesystem.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_device && same_inode)
))]
fn can_rollback(same_device: bool, same_inode: bool) -> bool {
    same_device && same_inode
}

// Keep only one open parent chain. Records describe entries created by
// this operation, in creation order, including directories made before an error.
struct Created<F: Tree> {
    relative: F::Buf,
    identity: F::Stat,
    directory: bool,
}
type Journal<F> = Vec<Created<F>>;
type Io<F, T> = Result<T, <F as Tree>::Error>;
type Open<F> = Io<F, <F as Tree>::Dir>;

#[cfg(verus_keep_ghost)]
verus! {
trait Tree:Sized{
    type Path;
    type Part;
    type Buf;
    type Stat;
    type Error;
    type Dir;
    type Code;
    spec fn copied(self,fd:Self::Dir)->(Self,Open<Self>);
    spec fn opened(self,fd:Self::Dir,key:&Self::Part)->(Self,Result<Self::Dir,Self::Code>);
    spec fn created(self,fd:Self::Dir,key:&Self::Part)->(Self,Result<(),Self::Code>);
    spec fn observed(self,fd:Self::Dir)->(Self,Io<Self,Self::Stat>);
    spec fn missing(e:Self::Code)->bool;
    spec fn exists(e:Self::Code)->bool;
    spec fn converted(e:Self::Code)->Self::Error;
    spec fn empty()->Self::Buf;
    spec fn extended(prefix:Self::Buf,key:&Self::Part)->Self::Buf;
    fn duplicate(&mut self,fd:&Self::Dir)->(r:Open<Self>) ensures (*final(self),r)==old(self).copied(*fd);
    fn descend(&mut self,fd:&Self::Dir,key:&Self::Part)->(r:Result<Self::Dir,Self::Code>)
        ensures (*final(self),r)==old(self).opened(*fd,key);
    fn mkdir(&mut self,fd:&Self::Dir,key:&Self::Part)->(r:Result<(),Self::Code>)
        ensures (*final(self),r)==old(self).created(*fd,key);
    fn identify(&mut self,fd:&Self::Dir)->(r:Io<Self,Self::Stat>)
        ensures (*final(self),r)==old(self).observed(*fd);
    fn absent(e:&Self::Code)->(b:bool) ensures b==Self::missing(*e);
    fn occupied(e:&Self::Code)->(b:bool) ensures b==Self::exists(*e);
    fn error(e:Self::Code)->(r:Self::Error) ensures r==Self::converted(e);
    fn start()->(buf:Self::Buf) ensures buf==Self::empty();
    fn extend(prefix:&mut Self::Buf,key:&Self::Part)
        ensures *final(prefix)==Self::extended(*old(prefix),key);
    fn save(prefix:&Self::Buf)->(buf:Self::Buf) ensures buf==*prefix;
}
trait Components<'a>:Tree+'a{
    type Parts;
    spec fn parents(path:&'a Self::Path)->Seq<&'a Self::Part>;
    spec fn rest(it:&Self::Parts)->Seq<&'a Self::Part>;
    fn parts(path:&'a Self::Path)->(it:Self::Parts) ensures Self::rest(&it)==Self::parents(path);
    fn next(it:&mut Self::Parts)->(p:Option<&'a Self::Part>)
        ensures match p{
            None=>Self::rest(old(it)).len()==0,
            Some(key)=>Self::rest(old(it)).len()>0 && key==Self::rest(old(it))[0]
                && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
        };
}
type Progress<F>=(F,Seq<Created<F>>,Open<F>);
spec fn reopened<F:Tree>(io:F,dir:F::Dir,key:&F::Part,prefix:F::Buf,
    log:Seq<Created<F>>,fresh:bool)->Progress<F>{
    match io.opened(dir,key){
        (a,Err(e))=>(a,log,Err(F::converted(e))),
        (a,Ok(child))=>if fresh{
            match a.observed(child){
                (b,Err(e))=>(b,log,Err(e)),
                (b,Ok(id))=>(b,log.push(Created{relative:prefix,identity:id,directory:true}),Ok(child)),
            }
        }else{(a,log,Ok(child))}
    }
}
spec fn one_directory<F:Tree>(io:F,dir:F::Dir,key:&F::Part,prefix:F::Buf,
    log:Seq<Created<F>>,create:bool)->Progress<F>{
    match io.opened(dir,key){
        (a,Ok(child))=>(a,log,Ok(child)),
        (a,Err(e))=>if create && F::missing(e){
            match a.created(dir,key){
                (b,Ok(()))=>reopened(b,dir,key,prefix,log,true),
                (b,Err(code))=>if F::exists(code){reopened(b,dir,key,prefix,log,false)}
                    else{(b,log,Err(F::converted(code)))},
            }
        }else{(a,log,Err(F::converted(e)))}
    }
}
spec fn walk<F:Tree>(io:F,dir:F::Dir,parts:Seq<&F::Part>,prefix:F::Buf,
    log:Seq<Created<F>>,create:bool)->Progress<F> decreases parts.len(){
    if parts.len()==0{(io,log,Ok(dir))}else{
        let next=F::extended(prefix,parts[0]);
        match one_directory(io,dir,parts[0],next,log,create){
            (a,m,Err(e))=>(a,m,Err(e)),
            (a,m,Ok(child))=>walk(a,child,parts.drop_first(),next,m,create),
        }
    }
}
spec fn directory<'a,F:Components<'a>>(io:F,fd:F::Dir,path:&'a F::Path,log:Seq<Created<F>>,create:bool)->Progress<F>{
    match io.copied(fd){
        (a,Err(e))=>(a,log,Err(e)),
        (a,Ok(dir))=>walk(a,dir,F::parents(path),F::empty(),log,create)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Tree: Sized {
    type Path: ?Sized;
    type Part: ?Sized;
    type Buf;
    type Stat;
    type Error;
    type Dir;
    type Code;
    fn duplicate(&mut self, fd: &Self::Dir) -> Open<Self>;
    fn descend(&mut self, fd: &Self::Dir, key: &Self::Part) -> Result<Self::Dir, Self::Code>;
    fn mkdir(&mut self, fd: &Self::Dir, key: &Self::Part) -> Result<(), Self::Code>;
    fn identify(&mut self, fd: &Self::Dir) -> Io<Self, Self::Stat>;
    fn absent(e: &Self::Code) -> bool;
    fn occupied(e: &Self::Code) -> bool;
    fn error(e: Self::Code) -> Self::Error;
    fn start() -> Self::Buf;
    fn extend(prefix: &mut Self::Buf, key: &Self::Part);
    fn save(prefix: &Self::Buf) -> Self::Buf;
}
#[cfg(not(verus_keep_ghost))]
trait Components<'a>: Tree + 'a {
    type Parts;
    fn parts(path: &'a Self::Path) -> Self::Parts;
    fn next(it: &mut Self::Parts) -> Option<&'a Self::Part>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(log)@,out)==one_directory(*old(io),*dir,key,*prefix,old(log)@,create),
))]
fn child<F: Tree>(
    io: &mut F,
    dir: &F::Dir,
    key: &F::Part,
    prefix: &F::Buf,
    log: &mut Journal<F>,
    create: bool,
) -> Open<F> {
    match io.descend(dir, key) {
        Ok(child) => return Ok(child),
        Err(e) => {
            if !create || !F::absent(&e) {
                return Err(F::error(e));
            }
        }
    }
    let fresh = match io.mkdir(dir, key) {
        Ok(()) => true,
        Err(e) if F::occupied(&e) => false,
        Err(e) => return Err(F::error(e)),
    };
    let next = match io.descend(dir, key) {
        Ok(d) => d,
        Err(e) => return Err(F::error(e)),
    };
    if fresh {
        log.push(Created {
            relative: F::save(prefix),
            identity: io.identify(&next)?,
            directory: true,
        });
    }
    Ok(next)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(log)@,out)==directory(*old(io),*anchor,relative,old(log)@,create),
))]
fn parent<'a, F: Components<'a>>(
    io: &mut F,
    anchor: &F::Dir,
    relative: &'a F::Path,
    log: &mut Journal<F>,
    create: bool,
) -> Open<F> {
    let mut dir = io.duplicate(anchor)?;
    let mut prefix = F::start();
    let mut parts = F::parts(relative);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant directory(*old(io),*anchor,relative,old(log)@,create)==
            walk(*io,dir,F::rest(&parts),prefix,log@,create),
        decreases F::rest(&parts).len(),
    ))]
    loop {
        let Some(part) = F::next(&mut parts) else {
            return Ok(dir);
        };
        F::extend(&mut prefix, part);
        dir = child(io, &dir, part, &prefix, log, create)?;
    }
}
#[cfg(verus_keep_ghost)]
verus! {
trait Recovery:Tree{
    spec fn path(buf:&Self::Buf)->&Self::Path;
    spec fn name(path:&Self::Path)->&Self::Part;
    spec fn metadata(self,dir:Self::Dir,key:&Self::Part)->(Self,Io<Self,Self::Stat>);
    spec fn device(a:Self::Stat,b:Self::Stat)->bool;
    spec fn inode(a:Self::Stat,b:Self::Stat)->bool;
    spec fn removed(self,dir:Self::Dir,key:&Self::Part,directory:bool)->(Self,Io<Self,()>);
    fn borrow(buf:&Self::Buf)->(p:&Self::Path) ensures p==Self::path(buf);
    fn basename(path:&Self::Path)->(s:&Self::Part) ensures s==Self::name(path);
    fn stat(&mut self,dir:&Self::Dir,key:&Self::Part)->(r:Io<Self,Self::Stat>)
        ensures (*final(self),r)==old(self).metadata(*dir,key);
    fn same_device(a:&Self::Stat,b:&Self::Stat)->(b1:bool) ensures b1==Self::device(*a,*b);
    fn same_inode(a:&Self::Stat,b:&Self::Stat)->(b1:bool) ensures b1==Self::inode(*a,*b);
    fn unlink(&mut self,dir:&Self::Dir,key:&Self::Part)->(r:Io<Self,()>)
        ensures (*final(self),r)==old(self).removed(*dir,key,false);
    fn rmdir(&mut self,dir:&Self::Dir,key:&Self::Part)->(r:Io<Self,()>)
        ensures (*final(self),r)==old(self).removed(*dir,key,true);
}
spec fn reversed<F:Recovery+for<'a> Components<'a>>(io:F,anchor:F::Dir,entry:Created<F>)->(F,Io<F,()>){
    let relative=F::path(&entry.relative);
    match directory(io,anchor,relative,Seq::empty(),false){
        (a,_,Err(e))=>(a,Err(e)),
        (a,_,Ok(dir))=>{
            let name=F::name(relative);
            match a.metadata(dir,name){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(found))=>if F::device(found,entry.identity) && F::inode(found,entry.identity){
                    b.removed(dir,name,entry.directory)
                }else{(b,Ok(()))}
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Recovery: Tree {
    fn borrow(buf: &Self::Buf) -> &Self::Path;
    fn basename(path: &Self::Path) -> &Self::Part;
    fn stat(&mut self, dir: &Self::Dir, key: &Self::Part) -> Io<Self, Self::Stat>;
    fn same_device(a: &Self::Stat, b: &Self::Stat) -> bool;
    fn same_inode(a: &Self::Stat, b: &Self::Stat) -> bool;
    fn unlink(&mut self, dir: &Self::Dir, key: &Self::Part) -> Io<Self, ()>;
    fn rmdir(&mut self, dir: &Self::Dir, key: &Self::Part) -> Io<Self, ()>;
}

// Reopen each parent without creating anything. Compare the link itself
// with the recorded identity, even when a symlink now occupies that name.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==reversed(*old(io),*anchor,entry),
))]
fn rollback<F: Recovery + for<'a> Components<'a>>(
    io: &mut F,
    anchor: &F::Dir,
    entry: Created<F>,
) -> Io<F, ()> {
    let relative = F::borrow(&entry.relative);
    let dir = parent(io, anchor, relative, &mut Vec::new(), false)?;
    let name = F::basename(relative);
    let current = io.stat(&dir, name)?;
    if !can_rollback(
        F::same_device(&current, &entry.identity),
        F::same_inode(&current, &entry.identity),
    ) {
        return Ok(());
    }
    if entry.directory {
        io.rmdir(&dir, name)
    } else {
        io.unlink(&dir, name)
    }
}
#[cfg(not(verus_keep_ghost))]
pub use runtime::install;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use rustix::fs::{linkat, mkdirat, open, openat, statat, unlinkat};

    use rustix::fs::{AtFlags, FileType, Mode, OFlags, Stat};
    use rustix::io::Errno;
    use std::collections::BTreeSet;
    use std::io;
    use std::os::fd::OwnedFd;
    use std::path::{Path, PathBuf};

    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::CLOEXEC)
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW);

    use super::*;
    use std::ffi::OsStr;

    struct Local;
    impl Tree for Local {
        type Path = Path;
        type Part = OsStr;
        type Buf = PathBuf;
        type Stat = Stat;
        type Error = io::Error;
        type Dir = OwnedFd;
        type Code = Errno;
        // verus-boundary 256d15f29e3a25dc4d6308588a3247f533377c63370c0b2745f20f123013176f Duplicate the native anchor descriptor with its original I/O error.
        fn duplicate(&mut self, fd: &OwnedFd) -> io::Result<OwnedFd> {
            fd.try_clone()
        }
        // verus-boundary 7d13f8e5d6f3c88a1639abdf9ac88f2a11af51cfb1f9f108714bf9d5befa1a50 Open one parent component as a directory without following a symlink.
        fn descend(&mut self, fd: &OwnedFd, key: &OsStr) -> Result<OwnedFd, Errno> {
            openat(fd, key, DIRECTORY, Mode::empty())
        }
        // verus-boundary 7438897a18800e43521483176a3f87e0f8cb8806463d8bb5ac65f79b7a87190e Create one native directory under the open parent using the original mode and umask.
        fn mkdir(&mut self, fd: &OwnedFd, key: &OsStr) -> Result<(), Errno> {
            mkdirat(fd, key, Mode::from_raw_mode(0o777))
        }
        // verus-boundary 763fae5211993fa4ccaa299e4d0b949db5d384d4227d1aafd44a94bfc6e65e4e Observe the identity of the reopened directory descriptor.
        fn identify(&mut self, fd: &OwnedFd) -> io::Result<Stat> {
            Ok(rustix::fs::fstat(fd)?)
        }
        // verus-boundary 70d2ac5b11c198862b191f2c89cf48854b629c6db6524e74aba0a7af0c6070df Compare native errno with NOENT.
        fn absent(e: &Errno) -> bool {
            *e == Errno::NOENT
        }
        // verus-boundary 8657a02007fbc43d2d7605274d9913d9bcd06dbb402c1d9facb243361e514761 Compare native errno with EXIST.
        fn occupied(e: &Errno) -> bool {
            *e == Errno::EXIST
        }
        // verus-boundary 134d9306597fc3c5ceee2a3515acba69f614209cb28e73b89a9f47dcdca23e0b Preserve the native errno in std::io::Error.
        fn error(e: Errno) -> io::Error {
            e.into()
        }
        // verus-boundary 7058082de52fbf98aa28c6188a092de1a839d655fec6283841c951eac574e4e5 Construct the empty native relative path.
        fn start() -> PathBuf {
            PathBuf::new()
        }
        // verus-boundary 031d7c42273b3de4b0b09702a777b313411f524e024fdb23f1b5c73b83e868e0 Append one native path component to the current prefix.
        fn extend(prefix: &mut PathBuf, key: &OsStr) {
            prefix.push(key);
        }
        // verus-boundary 30ce815f847b1a1ec982ec9b19f2ac41b02ea46ef9e5f007100528cae7a2ca9c Own the exact native prefix for the creation journal.
        fn save(prefix: &PathBuf) -> PathBuf {
            prefix.clone()
        }
    }
    impl<'a> Components<'a> for Local {
        type Parts = std::path::Iter<'a>;
        // verus-boundary 41c3b9cfb24d89b6cb566992ed2a186e73574e143a1e194102fcf815910b3713 Borrow the components of the parent of the validated relative path.
        fn parts(path: &'a Path) -> Self::Parts {
            path.parent().unwrap().iter()
        }
        // verus-boundary 8fc34e3e7d805cb74a41e53269727075584698d4adbd52a490844c7a044b6ea5 Advance the native parent iterator once.
        fn next(it: &mut Self::Parts) -> Option<&'a OsStr> {
            it.next()
        }
    }
    impl Recovery for Local {
        // verus-boundary 76537691d7f9f9a767d6757f959c1de35fcc2a65b4374887149ec9c9827204c4 Borrow the original journal path without encoding it.
        fn borrow(buf: &PathBuf) -> &Path {
            buf.as_path()
        }
        // verus-boundary 5e6035b501418696c718218445d0ab2a8878a59320ba383e9cfeb2c3cb14b7d7 Extract the final native component of a validated path.
        fn basename(path: &Path) -> &OsStr {
            path.file_name().unwrap()
        }
        // verus-boundary acde1db1d7545c754d76c74840a15c567e5993c46fa51ff046097e5089abefca Observe the physical directory entry relative to its descriptor without following symlinks.
        fn stat(&mut self, dir: &OwnedFd, key: &OsStr) -> io::Result<Stat> {
            Ok(statat(dir, key, AtFlags::SYMLINK_NOFOLLOW)?)
        }
        // verus-boundary ca773c13227c6b7d0fba4145ffc9d9d2559b9aa78e5bbe6548043322c14921b5 Compare the device numbers returned by the operating system.
        fn same_device(a: &Stat, b: &Stat) -> bool {
            a.st_dev == b.st_dev
        }
        // verus-boundary 5845c661d1df7f576223982c4a7a091af6525a381b631ae8c19ba10d5071fab3 Compare the inode numbers returned by the operating system.
        fn same_inode(a: &Stat, b: &Stat) -> bool {
            a.st_ino == b.st_ino
        }
        // verus-boundary 9b71d4c0b8134875768bf60e7386ed50ca40a557d14bbfb70ee4d58d175beb5c Remove one file name from the opened directory.
        fn unlink(&mut self, dir: &OwnedFd, key: &OsStr) -> io::Result<()> {
            Ok(unlinkat(dir, key, AtFlags::empty())?)
        }
        // verus-boundary ee211f244fb8703bf53c2a7364842a67c8a135886b6966f4166af8f853ae44e3 Remove one empty directory with the native REMOVEDIR flag.
        fn rmdir(&mut self, dir: &OwnedFd, key: &OsStr) -> io::Result<()> {
            Ok(unlinkat(dir, key, AtFlags::REMOVEDIR)?)
        }
    }
    /// The caller owns the private stage and supplies verified, normalized relative names.
    /// The root may be absent, but its parent must exist. Hard links never overwrite.
    pub fn install(root: &Path, stage: &Path, files: &BTreeSet<String>) -> io::Result<()> {
        if files.is_empty() {
            return Ok(());
        }
        let Some(base) = root.file_name() else {
            return Err(io::ErrorKind::InvalidInput.into());
        };
        if files
            .iter()
            .any(|s| s.split('/').any(|p| matches!(p, "" | "." | "..")))
        {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let base_parent = root
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let anchor = open(base_parent, DIRECTORY, Mode::empty())?;
        let staged = open(stage, DIRECTORY, Mode::empty())?;
        let mut journal = Vec::new();
        let result = files.iter().try_for_each(|file| -> io::Result<()> {
            let source = Path::new(file);
            let dir = parent(&mut Local, &staged, source, &mut vec![], false)?;
            let name = source.file_name().unwrap();
            let identity = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
            if FileType::from_raw_mode(identity.st_mode) != FileType::RegularFile {
                return Err(io::ErrorKind::InvalidData.into());
            }
            let relative = Path::new(base).join(source);
            let target = parent(&mut Local, &anchor, &relative, &mut journal, true)?;
            linkat(&dir, name, &target, name, AtFlags::empty())?;
            journal.push(Created {
                relative,
                identity,
                directory: false,
            });
            Ok(())
        });
        if result.is_err() {
            for entry in journal.into_iter().rev() {
                // Preserve the installation error and keep rolling back independent paths.
                let _ = rollback(&mut Local, &anchor, entry);
            }
        }
        result
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;
        use std::fs;

        #[derive(Default)]
        struct Script {
            opens: VecDeque<Result<u32, &'static str>>,
            creates: VecDeque<Result<(), &'static str>>,
            ids: VecDeque<io::Result<(u32, u32)>>,
            trace: Vec<String>,
            fail_clone: bool,
            removals: VecDeque<io::Result<()>>,
        }
        fn fail(message: &'static str) -> io::Error {
            io::Error::other(message)
        }
        impl Tree for Script {
            type Path = Path;
            type Part = OsStr;
            type Buf = PathBuf;
            type Stat = (u32, u32);
            type Error = io::Error;
            type Dir = u32;
            type Code = &'static str;
            fn duplicate(&mut self, fd: &u32) -> io::Result<u32> {
                self.trace.push(format!("dup {fd}"));
                if self.fail_clone {
                    return Err(fail("clone"));
                }
                Ok(*fd)
            }
            fn descend(&mut self, fd: &u32, key: &OsStr) -> Result<u32, Self::Code> {
                self.trace
                    .push(format!("open {fd} {}", key.to_str().unwrap()));
                self.opens.pop_front().unwrap()
            }
            fn mkdir(&mut self, fd: &u32, key: &OsStr) -> Result<(), Self::Code> {
                self.trace
                    .push(format!("mkdir {fd} {}", key.to_str().unwrap()));
                self.creates.pop_front().unwrap()
            }
            fn identify(&mut self, fd: &u32) -> io::Result<Self::Stat> {
                self.trace.push(format!("id {fd}"));
                self.ids.pop_front().unwrap()
            }
            fn absent(e: &Self::Code) -> bool {
                *e == "absent"
            }
            fn occupied(e: &Self::Code) -> bool {
                *e == "exists"
            }
            fn error(e: Self::Code) -> io::Error {
                fail(e)
            }
            fn start() -> PathBuf {
                Local::start()
            }
            fn extend(prefix: &mut PathBuf, key: &OsStr) {
                Local::extend(prefix, key)
            }
            fn save(prefix: &PathBuf) -> PathBuf {
                Local::save(prefix)
            }
        }
        impl<'a> Components<'a> for Script {
            type Parts = std::path::Iter<'a>;
            fn parts(path: &'a Path) -> Self::Parts {
                Local::parts(path)
            }
            fn next(it: &mut Self::Parts) -> Option<&'a OsStr> {
                Local::next(it)
            }
        }

        #[test]
        fn parent_duplicates_the_anchor_and_walks_only_the_parent_chain() {
            let mut io = Script::default();
            let mut log = vec![];
            assert_eq!(
                parent(&mut io, &1, Path::new("file"), &mut log, false).unwrap(),
                1
            );
            io.opens.extend([Ok(2), Ok(3)]);
            assert_eq!(
                parent(&mut io, &1, Path::new("a/b/file"), &mut log, true).unwrap(),
                3
            );
            assert_eq!(io.trace, ["dup 1", "dup 1", "open 1 a", "open 2 b"]);
            assert!(log.is_empty());
        }
        #[test]
        fn parent_never_creates_on_read_or_after_a_non_missing_open_error() {
            for (create, code) in [(false, "absent"), (true, "denied"), (false, "loop")] {
                let mut io = Script::default();
                io.opens.push_back(Err(code));
                let mut log = vec![];
                assert_eq!(
                    parent(&mut io, &8, Path::new("a/b/c"), &mut log, create)
                        .unwrap_err()
                        .to_string(),
                    code
                );
                assert_eq!(io.trace, ["dup 8", "open 8 a"]);
                assert!(log.is_empty());
            }
            let mut io = Script {
                fail_clone: true,
                ..Default::default()
            };
            assert_eq!(
                parent(&mut io, &8, Path::new("a/b"), &mut vec![], true)
                    .unwrap_err()
                    .to_string(),
                "clone"
            );
            assert_eq!(io.trace, ["dup 8"]);
        }
        #[test]
        fn parent_reopens_existing_directories_but_records_only_fresh_prefixes() {
            let mut io = Script::default();
            io.opens.extend([
                Err("absent"),
                Ok(2),
                Err("absent"),
                Ok(3),
                Err("absent"),
                Ok(4),
            ]);
            io.creates.extend([Ok(()), Err("exists"), Ok(())]);
            io.ids.extend([Ok((10, 2)), Ok((10, 4))]);
            let mut log = vec![];
            assert_eq!(
                parent(&mut io, &1, Path::new("a/b/c/file"), &mut log, true).unwrap(),
                4
            );
            assert_eq!(
                io.trace,
                [
                    "dup 1",
                    "open 1 a",
                    "mkdir 1 a",
                    "open 1 a",
                    "id 2",
                    "open 2 b",
                    "mkdir 2 b",
                    "open 2 b",
                    "open 3 c",
                    "mkdir 3 c",
                    "open 3 c",
                    "id 4"
                ]
            );
            assert_eq!(log.len(), 2);
            assert_eq!(log[0].relative, Path::new("a"));
            assert_eq!(log[1].relative, Path::new("a/b/c"));
            assert_eq!((log[0].identity, log[1].identity), ((10, 2), (10, 4)));
            assert!(log.iter().all(|e| e.directory));
        }
        #[test]
        fn parent_keeps_only_recorded_prefixes_on_mkdir_reopen_and_stat_failures() {
            for code in ["mkdir", "reopen", "id"] {
                let mut io = Script::default();
                io.opens.extend([
                    Err("absent"),
                    Ok(2),
                    Err("absent"),
                    if code == "reopen" { Err(code) } else { Ok(3) },
                ]);
                io.creates
                    .extend([Ok(()), if code == "mkdir" { Err(code) } else { Ok(()) }]);
                io.ids.extend([Ok((4, 5)), Err(fail("id"))]);
                let mut log = vec![];
                assert_eq!(
                    parent(&mut io, &1, Path::new("a/b/c/file"), &mut log, true)
                        .unwrap_err()
                        .to_string(),
                    code
                );
                assert_eq!(log.len(), 1);
                assert_eq!(log[0].relative, Path::new("a"));
                assert_eq!(
                    io.trace.last().unwrap(),
                    match code {
                        "mkdir" => "mkdir 2 b",
                        "reopen" => "open 2 b",
                        _ => "id 3",
                    }
                );
            }
        }

        struct Scratch(PathBuf);
        impl Scratch {
            fn new() -> Self {
                use std::os::unix::fs::DirBuilderExt;
                use std::sync::atomic::{AtomicUsize, Ordering};
                static NEXT: AtomicUsize = AtomicUsize::new(0);
                let p = std::env::temp_dir().join(format!(
                    "scoped-install-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                fs::DirBuilder::new().mode(0o700).create(&p).unwrap();
                Self(p)
            }
        }
        impl Drop for Scratch {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }
        #[test]
        fn parent_rejects_a_symlink_component_and_preserves_native_path_bytes() {
            use std::os::unix::{ffi::OsStrExt, fs::symlink};
            let tmp = Scratch::new();
            let anchor = open(&tmp.0, DIRECTORY, Mode::empty()).unwrap();
            let raw = OsStr::from_bytes(b"x\xff");
            let bytes = Path::new(raw).join("f");
            let mut parts = Local::parts(&bytes);
            assert_eq!(Local::next(&mut parts), Some(raw));
            assert!(Local::next(&mut parts).is_none());
            let folder = OsStr::new("x β");
            let path = Path::new(folder).join("f");
            let mut log = vec![];
            let taken = parent(&mut Local, &anchor, &path, &mut log, true).unwrap();
            assert_eq!(log.len(), 1);
            assert_eq!(log[0].relative, Path::new(folder));
            assert_eq!(
                log[0].identity.st_ino,
                rustix::fs::fstat(&taken).unwrap().st_ino
            );
            symlink(tmp.0.join(folder), tmp.0.join("alias")).unwrap();
            assert!(
                parent(
                    &mut Local,
                    &anchor,
                    Path::new("alias/new/file"),
                    &mut log,
                    true
                )
                .is_err()
            );
            assert_eq!(log.len(), 1);
            assert!(!tmp.0.join(folder).join("new").exists());
        }
        impl Recovery for Script {
            fn borrow(buf: &PathBuf) -> &Path {
                Local::borrow(buf)
            }
            fn basename(path: &Path) -> &OsStr {
                Local::basename(path)
            }
            fn stat(&mut self, dir: &u32, key: &OsStr) -> io::Result<Self::Stat> {
                self.trace
                    .push(format!("stat {dir} {}", key.to_str().unwrap()));
                self.ids.pop_front().unwrap()
            }
            fn same_device(a: &Self::Stat, b: &Self::Stat) -> bool {
                a.0 == b.0
            }
            fn same_inode(a: &Self::Stat, b: &Self::Stat) -> bool {
                a.1 == b.1
            }
            fn unlink(&mut self, dir: &u32, key: &OsStr) -> io::Result<()> {
                self.trace
                    .push(format!("unlink {dir} {}", key.to_str().unwrap()));
                self.removals.pop_front().unwrap()
            }
            fn rmdir(&mut self, dir: &u32, key: &OsStr) -> io::Result<()> {
                self.trace
                    .push(format!("rmdir {dir} {}", key.to_str().unwrap()));
                self.removals.pop_front().unwrap()
            }
        }
        fn entry(directory: bool) -> Created<Script> {
            Created {
                relative: PathBuf::from("a/file"),
                identity: (4, 6),
                directory,
            }
        }
        #[test]
        fn rollback_requires_both_identity_fields_and_the_original_entry_kind() {
            for directory in [false, true] {
                for current in [(4, 6), (3, 6), (4, 7), (3, 7)] {
                    let mut io = Script::default();
                    io.opens.push_back(Ok(2));
                    io.ids.push_back(Ok(current));
                    io.removals.push_back(Ok(()));
                    rollback(&mut io, &1, entry(directory)).unwrap();
                    let mut trace = vec!["dup 1", "open 1 a", "stat 2 file"];
                    if current == (4, 6) {
                        trace.push(if directory {
                            "rmdir 2 file"
                        } else {
                            "unlink 2 file"
                        });
                    }
                    assert_eq!(io.trace, trace);
                }
            }
        }
        #[test]
        fn rollback_never_creates_a_missing_parent_and_returns_each_observation_error() {
            for (msg, n) in [("absent", 2), ("stat", 3), ("remove", 4)] {
                let mut io = Script::default();
                io.opens.push_back(if n == 2 { Err(msg) } else { Ok(2) });
                io.ids
                    .push_back(if n == 3 { Err(fail(msg)) } else { Ok((4, 6)) });
                io.removals.push_back(Err(fail(msg)));
                assert_eq!(
                    rollback(&mut io, &1, entry(false)).unwrap_err().to_string(),
                    msg
                );
                assert_eq!(io.trace.len(), n);
            }
        }
        #[test]
        fn rollback_does_not_follow_a_replacement_link_to_the_original_inode() {
            use std::os::unix::fs::symlink;
            let tmp = Scratch::new();
            let anchor = open(&tmp.0, DIRECTORY, Mode::empty()).unwrap();
            let path = tmp.0.join("entry");
            fs::write(&path, b"unchanged").unwrap();
            let identity = Local.stat(&anchor, OsStr::new("entry")).unwrap();
            fs::rename(&path, tmp.0.join("other")).unwrap();
            symlink("other", &path).unwrap();
            rollback(
                &mut Local,
                &anchor,
                Created {
                    relative: PathBuf::from("entry"),
                    identity,
                    directory: false,
                },
            )
            .unwrap();
            assert!(path.is_symlink());
            assert_eq!(fs::read(&path).unwrap(), b"unchanged");
        }
        #[test]
        fn rollback_unlinks_only_the_recorded_file_then_removes_the_empty_directory() {
            let tmp = Scratch::new();
            let anchor = open(&tmp.0, DIRECTORY, Mode::empty()).unwrap();
            let relative = Path::new("new/f");
            let mut log = vec![];
            let dir = parent(&mut Local, &anchor, relative, &mut log, true).unwrap();
            fs::write(tmp.0.join(relative), b"test").unwrap();
            let identity = Local.stat(&dir, OsStr::new("f")).unwrap();
            rollback(
                &mut Local,
                &anchor,
                Created {
                    relative: relative.to_path_buf(),
                    identity,
                    directory: false,
                },
            )
            .unwrap();
            assert!(tmp.0.join("new").is_dir());
            assert!(!tmp.0.join(relative).exists());
            rollback(&mut Local, &anchor, log.pop().unwrap()).unwrap();
            assert!(!tmp.0.join("new").exists());
        }
    }
}
