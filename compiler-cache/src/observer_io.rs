//! JSON-line protocol used to authorize a private filesystem stage.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::{BufRead, Write};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn receive(reader: &mut impl BufRead) -> Result<Value> {
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Err("cache observation stream closed".into());
        }
        let value: Value = serde_json::from_str(&line)?;
        if let Some(log) = value.get("log").and_then(Value::as_str) {
            print!("{log}");
            std::io::stdout().flush()?;
        } else {
            return Ok(value);
        }
    }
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
}
