//! Ask Lake whether a single target can be used without a build or cache fetch.
pub mod admission;
#[path = "compiler_pin.rs"]
pub mod compiler_pin;
#[path = "pin_selection.rs"]
pub mod pin_selection;
#[path = "policy.rs"]
pub mod policy;
#[path = "publication_policy.rs"]
pub mod publication_policy;

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[derive(Debug, PartialEq, Eq)]
pub enum Observation {
    Exited(Option<i64>, Vec<u8>, Vec<u8>),
    Timeout,
    Io(Vec<u8>),
}

pub struct Request<'a> {
    pub program: &'static str,
    pub args: [&'a str; 4],
    pub timeout_secs: u64,
}

pub trait Lake {
    // Untrusted result. No assumptions about Lake's output or exit status.
    fn run(&mut self, request: Request<'_>) -> Observation;
}

pub struct Report<'a> {
    pub target: &'a str,
    pub observation: Option<Observation>,
}

pub open spec fn name_byte(c: u8) -> bool {
    (65 <= c <= 90) || (97 <= c <= 122) || (48 <= c <= 57) || c == 95 || c == 39
}

pub open spec fn module_name(s: Seq<u8>) -> bool {
    s.len() > 0 && s.last() != 46 &&
    forall|i: int| 0 <= i < s.len() ==> name_byte(#[trigger] s[i]) ||
        (s[i] == 46 && i > 0 && s[i-1] != 46)
}

fn valid(s: &[u8]) -> (ok: bool)
    ensures ok == module_name(s@),
{
    if s.len() == 0 || s[s.len() - 1] == b'.' {
        return false;
    }
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> name_byte(#[trigger] s@[j]) ||
                (s@[j] == 46 && j > 0 && s@[j-1] != 46),
        decreases s.len() - i,
    {
        let c = s[i];
        if c == b'.' {
            if i == 0 || s[i-1] == b'.' {
                return false;
            }
        } else if !((b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z')
            || (b'0' <= c && c <= b'9') || c == b'_' || c == 39) {
            return false;
        }
        i += 1;
    }
    true
}

fn request(target: &str) -> (req: Request<'_>)
    ensures
        req.program == "lake",
        req.args[0] == "build",
        req.args[1] == "--no-cache",
        req.args[2] == "--no-build",
        req.args[3] == target,
        req.timeout_secs == 300,
{
    Request {
        program: "lake",
        args: ["build", "--no-cache", "--no-build", target],
        timeout_secs: 300,
    }
}

pub fn probe<'a, L: Lake>(target: &'a str, lake: &mut L) -> (report: Report<'a>)
    ensures
        report.target == target,
        report.observation.is_some() == module_name(vstd::utf8::encode_utf8(target@)),
{
    if !valid(target.as_bytes()) {
        return Report { target, observation: None };
    }
    Report { target, observation: Some(lake.run(request(target))) }
}

/// CLI entry point. Arguments exclude the executable name.
pub fn inspect<'a, L: Lake>(args: &'a [String], lake: &mut L) -> (report: Report<'a>)
    ensures
        args.len() != 1 ==> report.target == "" && report.observation.is_none(),
        args.len() == 1 ==> report.target@ == args[0]@,
        report.observation.is_some() == (args.len() == 1 &&
            module_name(vstd::utf8::encode_utf8(args[0]@))),
{
    if args.len() != 1 {
        return Report { target: "", observation: None };
    }
    probe(args[0].as_str(), lake)
}

impl<'a> Report<'a> {
    pub fn status(&self) -> (out: (&'static str, u8))
        ensures out == match self.observation {
            None => ("invalid", 2u8),
            Some(Observation::Timeout) => ("timeout", 124u8),
            Some(Observation::Exited(Some(0), _, _)) => ("ready", 0u8),
            Some(Observation::Exited(Some(3), _, _)) => ("missing", 3u8),
            _ => ("failed", 1u8),
        },
    {
        match &self.observation {
            None => ("invalid", 2),
            Some(Observation::Timeout) => ("timeout", 124),
            Some(Observation::Exited(Some(0), _, _)) => ("ready", 0),
            Some(Observation::Exited(Some(3), _, _)) => ("missing", 3),
            _ => ("failed", 1),
        }
    }
}

}

#[cfg(not(verus_keep_ghost))]
mod local;
#[cfg(not(verus_keep_ghost))]
pub use local::LocalLake;

#[path = "transport.rs"]
pub mod transport;

#[path = "compiler_archive.rs"]
pub mod compiler_archive;
#[path = "compiler_checkout.rs"]
pub mod compiler_checkout;
#[path = "compiler_imports.rs"]
pub mod compiler_imports;
#[path = "compiler_layout.rs"]
pub mod compiler_layout;
#[path = "compiler_legacy.rs"]
pub mod compiler_legacy;
#[path = "compiler_pending.rs"]
pub mod compiler_pending;
#[path = "compiler_receipts.rs"]
pub mod compiler_receipts;
#[path = "compiler_recovery.rs"]
pub mod compiler_recovery;
#[path = "compiler_schedule.rs"]
pub mod compiler_schedule;
#[path = "compiler_selection.rs"]
pub mod compiler_selection;
#[path = "compiler_workers.rs"]
pub mod compiler_workers;
#[path = "compiler_writer.rs"]
pub mod compiler_writer;
#[path = "legacy_discovery.rs"]
pub mod legacy_discovery;
#[path = "legacy_keys.rs"]
pub mod legacy_keys;
#[path = "legacy_receipt.rs"]
pub mod legacy_receipt;
#[path = "shard_plan.rs"]
pub mod shard_plan;
#[path = "source_graph.rs"]
pub mod source_graph;
#[path = "plan.rs"]
pub mod plan;
