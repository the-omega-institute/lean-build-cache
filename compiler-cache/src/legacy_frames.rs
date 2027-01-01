//! Read legacy compiler frames only for members still missing after normal seeds.
//! The planner already authenticated the checkpoint. Never use a URL from a plan.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

struct Frame {
    name: String,
    volume: String,
    total: u64,
    offset: u64,
    bytes: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn adjacent(a: Frame, b: Frame) -> bool {
    a.volume@ == b.volume@ && a.offset as int + a.bytes == b.offset
}

spec fn length(rows: Seq<Frame>, i: int, n: u64) -> Option<u64>
    decreases rows.len() - i
{
    if i < 0 || i >= rows.len() || n as int + rows[i].bytes > u64::MAX { None }
    else {
        let next = (n + rows[i].bytes) as u64;
        if i+1 < rows.len() && adjacent(rows[i],rows[i+1]) { length(rows,i+1,next) }
        else { Some(next) }
    }
}

trait Reader: Sized {
    type Error;
    spec fn absent(&self, name: Seq<char>)->bool;
    spec fn ordinary(&self, name: Seq<char>)->bool;
    spec fn offered(&self, name: Seq<char>)->bool;
    spec fn projected(&self, names: Seq<String>)->Result<Vec<Frame>, Self::Error>;
    spec fn ready(self)->(Self,Result<(), Self::Error>);
    spec fn opened(self, first: Frame, bytes: u64)->(Self,Result<(), Self::Error>);
    spec fn installed(self, row: Frame)->(Self,Result<bool, Self::Error>);
    spec fn exhausted(self)->(Self,Result<(), Self::Error>);
    spec fn shared(self, names: Seq<String>)->(Self,Result<(), Self::Error>);
    spec fn overflow()->Self::Error;
    fn missing(&self, name: &str)->(r:bool) ensures r==self.absent(name@);
    fn plain(&self, name: &str)->(r:bool) ensures r==self.ordinary(name@);
    fn contains(&self, name: &str)->(r:bool) ensures r==self.offered(name@);
    fn project(&self, names: &[String])->(r:Result<Vec<Frame>,Self::Error>)
        ensures r==self.projected(names@);
    fn prepare(&mut self)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).ready();
    fn open(&mut self, first: &Frame, bytes: u64)->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).opened(*first,bytes);
    fn install(&mut self, row: &Frame)->(r:Result<bool,Self::Error>)
        ensures (*final(self),r)==old(self).installed(*row);
    fn end(&mut self)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).exhausted();
    fn share(&mut self, names: &[String])->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).shared(names@);
    fn bad_length()->(r:Self::Error) ensures r==Self::overflow();
}

spec fn wanted<R:Reader>(io: &R, scope: Seq<String>)->Seq<String>
    decreases scope.len()
{
    if scope.len()==0 { Seq::empty() } else {
        let prev=wanted(io,scope.drop_last());
        let name=scope.last();
        if io.absent(name@) && io.ordinary(name@) && io.offered(name@) { prev.push(name) }
        else { prev }
    }
}

spec fn begin<R:Reader>(io:R, rows:Seq<Frame>, i:int)->(R,Result<(),R::Error>){
    if i>0 && adjacent(rows[i-1],rows[i]) { (io,Ok(())) }
    else { match length(rows,i,0) {
        None=>(io,Err(R::overflow())),
        Some(n)=>io.opened(rows[i],n),
    }}
}

spec fn consume<R:Reader>(io:R, rows:Seq<Frame>, i:int, full:bool)->(R,Result<bool,R::Error>)
    decreases rows.len()-i
{
    if i>=rows.len(){(io,Ok(full))}
    else { match begin(io,rows,i) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(()))=>match a.installed(rows[i]) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(hit))=> {
                let finish=if i+1<rows.len() && adjacent(rows[i],rows[i+1]) {(b,Ok(()))}
                    else {b.exhausted()};
                match finish {
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(()))=>consume(c,rows,i+1,full && hit),
                }
            },
        },
    }}
}

spec fn outcome<R:Reader>(io:R, scope: Seq<String>)->(R,Result<(),R::Error>){
    let names=wanted(&io,scope);
    if names.len()==0 {(io,Ok(()))}
    else {match io.projected(names) {
        Err(e)=>(io,Err(e)),
        Ok(frames)=>match io.ready(){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(()))=>match consume(a,frames@,0,true){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(false))=>(b,Ok(())),
                (b,Ok(true))=>b.shared(names),
            },
        },
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Reader: Sized {
    type Error;
    fn missing(&self, name: &str) -> bool;
    fn plain(&self, name: &str) -> bool;
    fn contains(&self, name: &str) -> bool;
    fn project(&self, names: &[String]) -> Result<Vec<Frame>, Self::Error>;
    fn prepare(&mut self) -> Result<(), Self::Error>;
    fn open(&mut self, first: &Frame, bytes: u64) -> Result<(), Self::Error>;
    fn install(&mut self, row: &Frame) -> Result<bool, Self::Error>;
    fn end(&mut self) -> Result<(), Self::Error>;
    fn share(&mut self, names: &[String]) -> Result<(), Self::Error>;
    fn bad_length() -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==adjacent(*a,*b)))]
fn consecutive(a: &Frame, b: &Frame) -> bool {
    a.volume.as_str() == b.volume.as_str() && a.offset.checked_add(a.bytes) == Some(b.offset)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires start<rows.len(), ensures out==length(rows@,start as int,0)))]
fn range_bytes(rows: &[Frame], start: usize) -> Option<u64> {
    let mut i = start;
    let mut n = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<rows.len(), length(rows@,start as int,0)==length(rows@,i as int,n),
        decreases rows.len()-i,
    ))]
    loop {
        n = n.checked_add(rows[i].bytes)?;
        if i + 1 == rows.len() || !consecutive(&rows[i], &rows[i + 1]) {
            return Some(n);
        }
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==wanted(io,scope@)))]
fn candidates<R: Reader>(io: &R, scope: &[String]) -> Vec<String> {
    let mut names = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=scope.len(),names@==wanted(io,scope@.take(i as int)),
        decreases scope.len()-i,
    ))]
    while i < scope.len() {
        let name = &scope[i];
        if io.missing(name) && io.plain(name) && io.contains(name) {
            names.push(name.clone());
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=scope@.take(i+1);
            assert(prefix.last()==scope@[i as int]);
            vstd::assert_seqs_equal!(prefix.drop_last(),scope@.take(i as int));
            assert(names@==wanted(io,prefix));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(scope@.take(i as int), scope@); }
    names
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==consume(*old(io),rows@,0,true),
))]
fn read_frames<R: Reader>(io: &mut R, rows: &[Frame]) -> Result<bool, R::Error> {
    let mut full = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),consume(*old(io),rows@,0,true)==consume(*io,rows@,i as int,full),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if i == 0 || !consecutive(&rows[i - 1], &rows[i]) {
            let Some(n) = range_bytes(rows, i) else {
                return Err(R::bad_length());
            };
            io.open(&rows[i], n)?;
        }
        // A deferred frame prevents sharing this selection, but subsequent
        // frames still have to be consumed and checked.
        let hit = io.install(&rows[i])?;
        full = full && hit;
        if i + 1 == rows.len() || !consecutive(&rows[i], &rows[i + 1]) {
            io.end()?;
        }
        i += 1;
    }
    Ok(full)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==outcome(*old(io),scope@),
))]
fn restore<R: Reader>(io: &mut R, scope: &[String]) -> Result<(), R::Error> {
    let names = candidates(io, scope);
    if names.is_empty() {
        return Ok(());
    }
    let frames = io.project(&names)?;
    io.prepare()?;
    if read_frames(io, &frames)? {
        io.share(&names)?;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==if ok {Ok(())} else {Err("invalid legacy compiler inventory")},
))]
fn checked(ok: bool) -> Result<(), &'static str> {
    if ok {
        Ok(())
    } else {
        Err("invalid legacy compiler inventory")
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==if root_link || parent_link {Err("generation reader requires a private build directory")} else {Ok(())},
))]
fn private_build(root_link: bool, parent_link: bool) -> Result<(), &'static str> {
    if root_link || parent_link {
        Err("generation reader requires a private build directory")
    } else {
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==if bytes==0 {Ok(())} else {Err("volume range exceeds its planned frames")},
))]
fn exhausted(bytes: usize) -> Result<(), &'static str> {
    if bytes == 0 {
        Ok(())
    } else {
        Err("volume range exceeds its planned frames")
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::share_snapshot;
    use crate::{legacy_discovery, legacy_install, legacy_receipt, staged_asset};
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        io::Read,
        path::Path,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    use std::time::{Duration, Instant};

    pub(crate) struct Session {
        deadline: Instant,
        redirects: staged_asset::runtime::Redirects,
        locate: Box<dyn FnMut(&str, u64) -> Result<(String, u64)>>,
    }

    // verus-boundary d5dfdb821e8604e89c887306e57261d80409d154d446ef26e0e843e62102f42b Start the assignment's one monotonic clock from the registered timeout and retain its Release object buckets.
    pub(crate) fn start() -> Result<Session> {
        let setting = std::env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds = crate::operation_budget::operation_timeout(
            setting.as_ref().map(|x| x.as_encoded_bytes()),
        )
        .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let deadline = Instant::now() + Duration::from_secs(u64::from(seconds));
        Ok(Session {
            deadline,
            redirects: Default::default(),
            locate: Box::new(legacy_discovery::runtime::volume_reader(deadline)),
        })
    }

    struct Delivery<'a, L> {
        index: &'a Value,
        installed: BTreeSet<&'a str>,
        modules: &'a Value,
        destination: &'a Path,
        deadline: Instant,
        redirects: staged_asset::runtime::Redirects,
        locate: L,
        stream: Option<Box<dyn Read>>,
    }

    impl<L: FnMut(&str, u64) -> Result<(String, u64)>> Reader for Delivery<'_, L> {
        type Error = Box<dyn Error>;

        // verus-boundary 7a6a502bb2807526d1a26796910a025f46ac664b3ab2ac52c268e89dff2432be Test membership in the set of files already restored by earlier workers.
        fn missing(&self, name: &str) -> bool {
            !self.installed.contains(name)
        }

        // verus-boundary 45851181c02211c1c1d7a3b11989e01a8cc65f8f084154f097930e73f85f20ac Observe the worker's checked extra_builds list for a compiler module.
        fn plain(&self, name: &str) -> bool {
            self.modules[name]["extra_builds"]
                .as_array()
                .is_some_and(Vec::is_empty)
        }

        // verus-boundary 9535d5be30d3983f05cc544504559a367ea52b2c214d755fe4d90e53977fa43e Observe membership in the original JSON target table, including present nulls.
        fn contains(&self, name: &str) -> bool {
            self.index["targets"].get(name).is_some()
        }

        // verus-boundary f1e5d25302f8dbeeb92b3a5405c294e28c31200c6344794041dd11f4b1318732 Project only the selected JSON records and their original volume lengths, then decode the validated descriptors in physical order.
        fn project(&self, names: &[String]) -> Result<Vec<Frame>> {
            let mut targets = serde_json::Map::new();
            let mut volumes = serde_json::Map::new();
            for name in names {
                let row = &self.index["targets"][name];
                let volume = row["volume"].as_str().ok_or("invalid legacy volume")?;
                targets.insert(name.clone(), row.clone());
                volumes.insert(volume.into(), self.index["volumes"][volume].clone());
            }
            let mut selected = json!({"source":self.index["source"]});
            selected["targets"] = Value::Object(targets);
            selected["volumes"] = Value::Object(volumes);
            checked(legacy_receipt::runtime::valid_selection(&selected))?;
            let mut rows = Vec::with_capacity(names.len());
            for name in names {
                let row = &selected["targets"][name];
                let volume = row["volume"].as_str().ok_or("invalid legacy volume")?;
                rows.push(Frame {
                    name: name.clone(),
                    volume: volume.into(),
                    total: selected["volumes"][volume]
                        .as_u64()
                        .ok_or("invalid legacy volume size")?,
                    offset: row["offset"].as_u64().ok_or("invalid frame offset")?,
                    bytes: row["bytes"].as_u64().ok_or("invalid frame size")?,
                });
            }
            rows.sort_unstable_by(|a, b| (&a.volume, a.offset).cmp(&(&b.volume, b.offset)));
            Ok(rows)
        }

        // verus-boundary 0c599c865503d7ae81484dcbed4967de6afbb38525aa6b86abfb535dfa0ddedd Observe the checkout build paths without following final symlinks and create the original parent directory.
        fn prepare(&mut self) -> Result<()> {
            let parent = self.destination.parent().ok_or("missing build parent")?;
            private_build(self.destination.is_symlink(), parent.is_symlink())?;
            Ok(std::fs::create_dir_all(parent)?)
        }

        // verus-boundary e169e88653fb0eeceae9b071dab8de7654dea035d35b4f1e407975f26ae4db91 Bind the approved object bucket and ID to the exact contiguous byte range.
        fn open(&mut self, first: &Frame, bytes: u64) -> Result<()> {
            let (tag, id) = (self.locate)(&first.volume, first.total)?;
            self.stream = Some(staged_asset::runtime::open_range(
                &tag,
                id,
                &first.volume,
                first.total,
                first.offset,
                bytes,
                self.deadline,
                self.redirects.clone(),
            )?);
            Ok(())
        }

        // verus-boundary 4e0dbbca081c4f887d200bc578a9dece98531dc0e74c9d8af7ce61735df164b5 Hand the current stream and unmodified target row to the single-frame installer.
        fn install(&mut self, row: &Frame) -> Result<bool> {
            let stream = self
                .stream
                .as_deref_mut()
                .ok_or("missing generation range")?;
            legacy_install::runtime::install(
                stream,
                &self.index["targets"][&row.name],
                &row.name,
                self.destination,
            )
        }

        // verus-boundary 1586924f995874408638161419a8d1adbd712dc3d694ffe6acdde66861d47fa2 Read the one-byte EOF probe and drop the finished range before opening another.
        fn end(&mut self) -> Result<()> {
            let mut stream = self.stream.take().ok_or("missing generation range")?;
            exhausted(stream.read(&mut [0; 1])?)?;
            Ok(())
        }

        // verus-boundary f32148ba86b3ff078a3e7d4f1c2b199db20aa0103c11ecc5e067570ca923a12b Bind the materialized file lists and module overlay map to the original verified copy operation.
        fn share(&mut self, names: &[String]) -> Result<()> {
            let manifest: BTreeMap<_, _> = names
                .iter()
                .map(|name| (name.clone(), self.index["targets"][name].clone()))
                .collect();
            share_snapshot(self.destination, self.destination, self.modules, &manifest)
        }

        // verus-boundary 9385eb0a64423e7c2ea67b42f7d1e4c877f07d54d6fe97f6dfd20fea9a75f859 Box the range overflow diagnostic for the worker.
        fn bad_length() -> Self::Error {
            "invalid legacy range length".into()
        }
    }

    // verus-boundary 6ef22348b29736042b75a3f2221599cb6bb3279fd9483b4c39b02a623813c02b Bind the current Lake checkout and per-assignment observations to the verified restore traversal.
    pub(crate) fn restore(
        session: &mut Session,
        index: &Value,
        members: &[String],
        installed: &[String],
        modules: &Value,
    ) -> Result<()> {
        super::restore(
            &mut Delivery {
                index,
                installed: installed.iter().map(String::as_str).collect(),
                modules,
                destination: Path::new(".lake/build"),
                deadline: session.deadline,
                redirects: session.redirects.clone(),
                locate: &mut session.locate,
                stream: None,
            },
            members,
        )
    }

    #[test]
    fn project_only_missing_plain_rows_in_physical_order() {
        let one = "1".repeat(64);
        let two = "2".repeat(64);
        let row = |k: &str, v: &str, offset| {
            json!({
                "key":k.repeat(64), "sha256":"5".repeat(64), "volume":v,
                "bytes":4, "offset":offset, "deps":["Unavailable"], "paths":[k]
            })
        };
        let mut index = json!({
            "source":"b".repeat(40),
            "targets":{"A":row("a",&two,1), "B":row("b",&one,4),
                "C":row("c",&one,0), "Unavailable":null, "Extra":null},
            "volumes":{(&one):8,(&two):5,"unused":null}
        });
        let plain = json!({"extra_builds":[]});
        let modules = json!({"A":plain,"B":plain,"C":plain,"Unavailable":plain,
            "Extra":{"extra_builds":["plugin"]}, "Absent":plain});
        let project = |source: &Value| {
            let io = Delivery {
                index: source,
                installed: BTreeSet::from(["Unavailable"]),
                modules: &modules,
                destination: Path::new("unused"),
                deadline: Instant::now(),
                redirects: Default::default(),
                locate: |_: &str, _: u64| -> Result<(String, u64)> { panic!("unexpected lookup") },
                stream: None,
            };
            let names = candidates(
                &io,
                &["Extra", "A", "B", "Unavailable", "C", "Absent"].map(str::to_owned),
            );
            assert_eq!(names, ["A", "B", "C"]);
            io.project(&names)
        };
        let frames = project(&index).unwrap();
        assert_eq!(
            frames
                .iter()
                .map(|f| (f.name.as_str(), f.offset, f.total))
                .collect::<Vec<_>>(),
            [("C", 0, 8), ("B", 4, 8), ("A", 1, 5)]
        );
        index["targets"]["B"]["offset"] = json!(3);
        assert_eq!(
            project(&index).err().unwrap().to_string(),
            "invalid legacy compiler inventory"
        );
        index["targets"]["B"]["offset"] = json!(4);
        index["volumes"][&two] = json!(4);
        assert!(project(&index).is_err());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Probe {
        events: Vec<String>,
        stop: &'static str,
    }

    fn frame(name: &str, volume: &str, offset: u64, bytes: u64) -> Frame {
        Frame {
            name: name.into(),
            volume: volume.into(),
            total: 99,
            offset,
            bytes,
        }
    }

    impl Reader for Probe {
        type Error = &'static str;
        fn missing(&self, name: &str) -> bool {
            name != "installed"
        }
        fn plain(&self, name: &str) -> bool {
            name != "extra"
        }
        fn contains(&self, name: &str) -> bool {
            name != "absent"
        }
        fn project(&self, names: &[String]) -> Result<Vec<Frame>, Self::Error> {
            assert_eq!(names, ["a", "b", "c", "d"]);
            if self.stop == "inventory" {
                return Err("inventory");
            }
            Ok(vec![
                frame("a", "v", 10, 8),
                frame("b", "v", 18, 3),
                frame("c", "v", 22, 5),
                frame("d", "w", 27, 4),
            ])
        }
        fn prepare(&mut self) -> Result<(), Self::Error> {
            self.events.push("prepare".into());
            if self.stop == "link" {
                Err("link")
            } else {
                Ok(())
            }
        }
        fn open(&mut self, first: &Frame, bytes: u64) -> Result<(), Self::Error> {
            self.events
                .push(format!("{}@{}+{bytes}", first.volume, first.offset));
            if self.stop == "volume" {
                Err("volume")
            } else {
                Ok(())
            }
        }
        fn install(&mut self, row: &Frame) -> Result<bool, Self::Error> {
            self.events.push(row.name.clone());
            match (&*row.name, self.stop) {
                ("a", "conflict") => Ok(false),
                ("b", "checksum") => Err("checksum"),
                _ => Ok(true),
            }
        }
        fn end(&mut self) -> Result<(), Self::Error> {
            self.events.push("end".into());
            if self.stop == "trailing" {
                Err("trailing")
            } else {
                Ok(())
            }
        }
        fn share(&mut self, names: &[String]) -> Result<(), Self::Error> {
            assert_eq!(names, ["a", "b", "c", "d"]);
            self.events.push("share".into());
            if self.stop == "copy" {
                Err("copy")
            } else {
                Ok(())
            }
        }
        fn bad_length() -> Self::Error {
            "overflow"
        }
    }

    #[test]
    fn contiguous_frames_share_one_read_and_a_conflict_suppresses_overlays() {
        let mut names = ["installed", "extra", "absent"].map(str::to_owned).to_vec();
        let mut io = Probe {
            stop: "",
            events: vec![],
        };
        assert_eq!(restore(&mut io, &names), Ok(()));
        assert!(io.events.is_empty());
        names.extend(["a", "b", "c", "d"].map(str::to_owned));
        let all = "prepare v@10+11 a b end v@22+5 c end w@27+4 d end";
        let shared = format!("{all} share");
        for (stop, expected, events) in [
            ("", Ok(()), shared.as_str()),
            ("conflict", Ok(()), all),
            ("inventory", Err("inventory"), ""),
            ("link", Err("link"), "prepare"),
            ("volume", Err("volume"), "prepare v@10+11"),
            ("checksum", Err("checksum"), "prepare v@10+11 a b"),
            ("trailing", Err("trailing"), "prepare v@10+11 a b end"),
            ("copy", Err("copy"), shared.as_str()),
        ] {
            let mut io = Probe {
                stop,
                events: vec![],
            };
            assert_eq!(restore(&mut io, &names), expected);
            assert_eq!(io.events.join(" "), events);
        }
    }

    #[test]
    fn malformed_extent_and_unsafe_checkout_are_rejected() {
        let rows = [frame("a", "v", 0, u64::MAX), frame("b", "v", u64::MAX, 1)];
        let mut io = Probe {
            stop: "",
            events: vec![],
        };
        assert_eq!(read_frames(&mut io, &rows), Err("overflow"));
        assert!(io.events.is_empty());
        for a in [false, true] {
            for b in [false, true] {
                assert_eq!(private_build(a, b).is_ok(), !(a || b));
            }
            assert_eq!(checked(a).is_ok(), a);
        }
        assert!(exhausted(0).is_ok());
        assert!(exhausted(1).is_err());
    }
}
