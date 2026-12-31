//! JSON-line protocol used to authorize a private filesystem stage.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::{BufRead, Write};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A returning native read consumes a positive line, reports EOF, or fails.
// Termination assumes finitely many log lines before a reply, EOF or failure.
// No limit is imposed on the peer by the runtime.
#[cfg(verus_keep_ghost)]
verus! {
trait Source: Sized {
    type Record;
    type Error;
    spec fn remaining(self) -> nat;
    spec fn line(self) -> (Self, Result<(usize, String), Self::Error>);
    spec fn parsed(text: Seq<char>) -> Result<Self::Record, Self::Error>;
    spec fn text(record: Self::Record, key: Seq<char>) -> Option<Seq<char>>;
    spec fn message(text: Seq<char>) -> Self::Error;

    fn read_record(&mut self) -> (r: Result<(usize, String), Self::Error>)
        ensures (*final(self),r)==old(self).line(),
            r matches Ok((count,_)) && count > 0 ==> final(self).remaining()<old(self).remaining();
    fn decode(text: &str) -> (r: Result<Self::Record,Self::Error>)
        ensures r==Self::parsed(text@);
    fn property<'a>(record:&'a Self::Record, key:&str) -> (r: Option<&'a str>)
        ensures Self::text(*record,key@) == match r {Some(t)=>Some(t@),None=>None};
    fn error(text:&'static str) -> (r: Self::Error)
        ensures r==Self::message(text@);
}

trait Log: Sized {
    type Error;
    spec fn printed(self, text: Seq<char>) -> Self;
    spec fn flushed(self) -> (Self, Result<(), Self::Error>);
    fn show(&mut self,text:&str)
        ensures *final(self)==old(self).printed(text@);
    fn sync(&mut self) -> (r: Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).flushed();
}

spec fn observed<I:Source,L:Log<Error=I::Error>>(input:I,logs:L)
    -> Option<(I,L,Result<I::Record,I::Error>)>
    decreases input.remaining()
{
    match input.line(){
        (next,Err(e)) => Some((next,logs,Err(e))),
        (next,Ok((n,line))) => if n==0 {
            Some((next,logs,Err(I::message("cache observation stream closed"@))))
        } else {
            match I::parsed(line@){
                Err(e)=>Some((next,logs,Err(e))),
                Ok(value)=>match I::text(value,"log"@){
                    None=>Some((next,logs,Ok(value))),
                    Some(text)=>match logs.printed(text).flushed(){
                        (out,Err(e))=>Some((next,out,Err(e))),
                        (out,Ok(()))=> if next.remaining()<input.remaining() {
                            observed(next,out)
                        }else{None},
                    },
                },
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Source {
    type Record;
    type Error;
    fn read_record(&mut self) -> std::result::Result<(usize, String), Self::Error>;
    fn decode(text: &str) -> std::result::Result<Self::Record, Self::Error>;
    fn property<'a>(record: &'a Self::Record, key: &str) -> Option<&'a str>;
    fn error(text: &'static str) -> Self::Error;
}

#[cfg(not(verus_keep_ghost))]
trait Log {
    type Error;
    fn show(&mut self, text: &str);
    fn sync(&mut self) -> std::result::Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures
    Some((*final(input),*final(logs),r))==observed(*old(input),*old(logs)),
))]
fn observe<I: Source, L: Log<Error = I::Error>>(
    input: &mut I,
    logs: &mut L,
) -> std::result::Result<I::Record, I::Error> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            observed(*old(input),*old(logs))==observed(*input,*logs),
        decreases input.remaining(),
    ))]
    loop {
        let (count, line) = input.read_record()?;
        if count == 0 {
            return Err(I::error("cache observation stream closed"));
        }
        let value = I::decode(line.as_str())?;
        if let Some(log) = I::property(&value, "log") {
            logs.show(log);
            logs.sync()?;
        } else {
            return Ok(value);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead> Source for I {
    type Record = Value;
    type Error = Box<dyn std::error::Error>;
    // verus-boundary 6f42139a077c8942b5d540aa4ff98900d431b6fc58d5d0d01b63c67f5b2572b2 Return one native BufRead line and its original count or I/O error. The log prefix is assumed finite for a terminating exchange.
    fn read_record(&mut self) -> Result<(usize, String)> {
        let mut line = String::new();
        let count = self.read_line(&mut line)?;
        Ok((count, line))
    }
    // verus-boundary 74a45502c68e2a3cbbe9e1580ebb709cd537d433523cfb5269252922bdab71c5 Deserialize the full UTF-8 line with serde_json, preserving its first parse error.
    fn decode(text: &str) -> Result<Value> {
        Ok(serde_json::from_str(text)?)
    }
    // verus-boundary abe1a8ec1226cbc6a23bafa2d9f25e50de45d2fed08339e0610c8b9531187551 Borrow the specified JSON property only when serde_json sees a string.
    fn property<'a>(record: &'a Value, key: &str) -> Option<&'a str> {
        record.get(key).and_then(Value::as_str)
    }
    // verus-boundary 00a2cc667d9709f3fc8c52a435c3b37f41b11408a7be7034eceb4b81d8216737 Box the supplied static stream diagnosis.
    fn error(text: &'static str) -> Self::Error {
        text.into()
    }
}

#[cfg(not(verus_keep_ghost))]
struct Console;
#[cfg(not(verus_keep_ghost))]
impl Log for Console {
    type Error = Box<dyn std::error::Error>;
    // verus-boundary 9f96570e0c74ed7e7b27a20336d059a77bd9dae5349b08c4b16041e9745c4e4c Print the supplied text through the existing standard output macro, including its native panic behavior.
    fn show(&mut self, text: &str) {
        print!("{text}");
    }
    // verus-boundary d638a200e6d323a9f6b4fd47c2c30376b1d649adb5744fbb0fc3b288e3a731fc Return the native result of flushing standard output.
    fn sync(&mut self) -> Result<()> {
        Ok(std::io::stdout().flush()?)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9ad8665f1f0c55c3fc8cafe458701b10be1c3b7512e872fda151e9a897fb6c58 Forward the supplied BufRead stream and the native console to the verified observation loop.
pub(crate) fn receive(reader: &mut impl BufRead) -> Result<Value> {
    observe(reader, &mut Console)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Reply: Sized {
    type Record;
    type Error;

    spec fn encoded(self, value: Self::Record) -> (Self, Result<(), Self::Error>);
    spec fn terminated(self) -> (Self, Result<(), Self::Error>);
    spec fn flushed(self) -> (Self, Result<(), Self::Error>);

    fn encode(&mut self, value: &Self::Record) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).encoded(*value);
    fn line_feed(&mut self) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).terminated();
    fn flush_reply(&mut self) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).flushed();
}

spec fn sent<W: Reply>(writer: W, value: W::Record) -> (W, Result<(), W::Error>) {
    match writer.encoded(value) {
        (w, Err(e)) => (w, Err(e)),
        (w, Ok(())) => match w.terminated() {
            (line, Err(e)) => (line, Err(e)),
            (line, Ok(())) => line.flushed(),
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Reply {
    type Record;
    type Error;
    fn encode(&mut self, value: &Self::Record) -> std::result::Result<(), Self::Error>;
    fn line_feed(&mut self) -> std::result::Result<(), Self::Error>;
    fn flush_reply(&mut self) -> std::result::Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (*final(writer), r) == sent(*old(writer), *value),
))]
fn reply<W: Reply>(writer: &mut W, value: &W::Record) -> std::result::Result<(), W::Error> {
    writer.encode(value)?;
    writer.line_feed()?;
    writer.flush_reply()
}

#[cfg(not(verus_keep_ghost))]
impl<W: Write> Reply for W {
    type Record = Value;
    type Error = Box<dyn std::error::Error>;

    // verus-boundary 1f156312ab15f2a7b518feae0b641de4bc03910a061eec9f3330643b764a7188 Stream this JSON value through serde_json and preserve its error type and partial writes.
    fn encode(&mut self, value: &Value) -> Result<()> {
        Ok(serde_json::to_writer(self, value)?)
    }

    // verus-boundary 63c5ac74793871eeaf39099e612c8679d00046581dc993b853619f688961fcf5 Write a single LF with Rust's original formatted writer and return its I/O error.
    fn line_feed(&mut self) -> Result<()> {
        Ok(writeln!(self)?)
    }

    // verus-boundary 929c77b79e887e09054bd981b83279f844bd7692dc3ceaa07fb5e1c9b0a400b2 Forward Write::flush on this writer, preserving its I/O error.
    fn flush_reply(&mut self) -> Result<()> {
        Ok(self.flush()?)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8471d1a55c23a07eb931fc2d071fa1294981d31f8143022a0e7ff6a7227fccd5 Pass the borrowed native writer and value to the verified reply sequence without conversion.
pub(crate) fn send(writer: &mut impl Write, value: &Value) -> Result<()> {
    reply(writer, value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::io;

    #[derive(Default)]
    struct Writer {
        bytes: Vec<u8>,
        stop: Option<usize>,
        flushes: Vec<usize>,
        fail_flush: bool,
    }

    impl Write for Writer {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let left = self.stop.unwrap_or(usize::MAX) - self.bytes.len();
            if left == 0 {
                return Err(io::Error::other("write"));
            }
            let n = left.min(bytes.len()).min(2);
            self.bytes.extend_from_slice(&bytes[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.flushes.push(self.bytes.len());
            if self.fail_flush {
                return Err(io::Error::other("flush"));
            }
            Ok(())
        }
    }

    #[test]
    fn each_reply_ends_in_one_line_feed_before_its_flush() {
        let mut w = Writer::default();
        let expected = "{\"context\":\"α\\n\\\"β\\\"\"}\n";
        send(&mut w, &json!({"context":"α\n\"β\""})).unwrap();
        assert_eq!(w.bytes, expected.as_bytes());
        send(&mut w, &Value::Null).unwrap();
        assert_eq!(&w.bytes[expected.len()..], b"null\n");
        assert_eq!(w.flushes, [expected.len(), expected.len() + 5]);
    }

    #[test]
    fn short_json_and_line_feed_writes_stop_before_flush_and_keep_error_types() {
        for stop in 0..5 {
            let mut w = Writer {
                stop: Some(stop),
                fail_flush: true,
                ..Writer::default()
            };
            let e = send(&mut w, &Value::Null).unwrap_err();
            if stop < 4 {
                assert!(e.downcast_ref::<serde_json::Error>().unwrap().is_io());
            } else {
                assert_eq!(e.downcast_ref::<io::Error>().unwrap().to_string(), "write");
            }
            assert_eq!(w.bytes, &b"null\n"[..stop]);
            assert!(w.flushes.is_empty());
        }
        let mut w = Writer {
            fail_flush: true,
            ..Writer::default()
        };
        let e = send(&mut w, &json!(true)).unwrap_err();
        assert_eq!(e.downcast_ref::<io::Error>().unwrap().to_string(), "flush");
        assert_eq!(w.bytes, b"true\n");
        assert_eq!(w.flushes, [5]);
    }

    #[test]
    fn non_string_log_is_an_observation_and_later_input_stays_unread() {
        for record in [
            json!({"log":null,"n":1}),
            json!({"log":42}),
            json!({"log":["abc"]}),
            json!({"Log":"T"}),
            json!({"log":false}),
            json!(null),
        ] {
            let line = format!("{record}\r\n");
            let mut reader = io::Cursor::new(format!("{line}true"));
            assert_eq!(receive(&mut reader).unwrap(), record);
            assert_eq!(reader.position(), line.len() as u64);
            assert_eq!(receive(&mut reader).unwrap(), json!(true));
            assert_eq!(
                receive(&mut reader).unwrap_err().to_string(),
                "cache observation stream closed"
            );
        }
    }

    #[test]
    fn receive_stops_on_the_first_line_or_json_error_and_preserves_eof() {
        let mut input = &b"\xff\n\n{broken\n{\"log\":\"\"}\n"[..];
        let err = receive(&mut input).unwrap_err();
        assert_eq!(
            err.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        assert_eq!(input, b"\n{broken\n{\"log\":\"\"}\n");
        assert!(
            receive(&mut input)
                .unwrap_err()
                .downcast_ref::<serde_json::Error>()
                .unwrap()
                .is_eof()
        );
        assert!(
            receive(&mut input)
                .unwrap_err()
                .downcast_ref::<serde_json::Error>()
                .unwrap()
                .is_syntax()
        );
        assert_eq!(input, b"{\"log\":\"\"}\n");
        assert_eq!(
            receive(&mut input).unwrap_err().to_string(),
            "cache observation stream closed"
        );
        assert!(input.is_empty());
    }

    #[derive(Default)]
    struct Logs {
        events: Vec<Option<String>>,
        stop_at: Option<usize>,
    }

    impl Log for Logs {
        type Error = Box<dyn std::error::Error>;

        fn show(&mut self, text: &str) {
            self.events.push(Some(text.to_string()));
        }
        fn sync(&mut self) -> Result<()> {
            self.events.push(None);
            if Some(self.events.len()) == self.stop_at {
                return Err(io::Error::other("flush").into());
            }
            Ok(())
        }
    }

    #[test]
    fn each_text_log_including_empty_is_printed_and_flushed_before_the_observation() {
        let mut input =
            &b"{\"log\":\"\",\"result\":7}\n{\"log\":\"\\u03b1\\n\\\"x\\\"\"}\n{\"log\":null}\n0\n"
                [..];
        let mut logs = Logs::default();
        assert_eq!(observe(&mut input, &mut logs).unwrap(), json!({"log":null}));
        assert_eq!(
            logs.events,
            [
                Some("".to_string()),
                None,
                Some("α\n\"x\"".to_string()),
                None
            ]
        );
        assert_eq!(input, b"0\n");
    }

    #[test]
    fn a_failed_log_flush_prevents_even_reading_the_next_line() {
        let mut input = &b"{\"log\":\"before\"}\n{\"log\":\"end\"}\nbroken\n"[..];
        let mut logs = Logs {
            stop_at: Some(4),
            ..Logs::default()
        };
        let err = observe(&mut input, &mut logs).unwrap_err();
        assert_eq!(
            err.downcast_ref::<io::Error>().unwrap().to_string(),
            "flush"
        );
        assert_eq!(input, b"broken\n");
        assert_eq!(
            logs.events,
            [
                Some("before".to_string()),
                None,
                Some("end".to_string()),
                None
            ]
        );
    }
}
