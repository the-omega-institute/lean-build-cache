// Apache-2.0. Ported from staged_compiler.rs at 0932320c and observer_io.rs
// at 58fe3106. The serializer and SHA-256 implementation are external codecs.
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == (codepoint >= 0x7f)))]
fn needs_ascii_escape(codepoint: u32) -> bool {
    codepoint >= 0x7f
}

verus! {

// Model the original lowercase four-digit format on each UTF-16 word.
spec fn digit(n: u16) -> u8 {
    if n < 10 { (48 + n) as u8 } else { (87 + n) as u8 }
}

fn hex(n: u16) -> (byte: u8)
    requires n < 16,
    ensures byte == digit(n),
{
    if n < 10 { b'0' + n as u8 } else { b'a' + (n - 10) as u8 }
}

spec fn append(s: Seq<u8>, w: u16) -> Seq<u8> {
    if w < 127 {
        s.push(w as u8)
    } else {
        s.push(92).push(117).push(digit(w / 4096)).push(digit(w / 256 % 16))
            .push(digit(w / 16 % 16)).push(digit(w % 16))
    }
}

spec fn encoded_prefix(words: Seq<u16>, n: nat) -> Seq<u8>
    decreases n
{
    if n == 0 { Seq::empty() }
    else { append(encoded_prefix(words, (n - 1) as nat), words[n - 1]) }
}

// Non-BMP scalars use two non-ASCII words. Both are escaped in input order.
fn encode(words: &[u16]) -> (encoded: Vec<u8>)
    ensures encoded@ == encoded_prefix(words@, words@.len()),
{
    let mut encoded = Vec::with_capacity(words.len());
    let mut i = 0;
    while i < words.len()
        invariant i <= words.len(), encoded@ == encoded_prefix(words@, i as nat),
        decreases words.len() - i,
    {
        let word = words[i];
        if needs_ascii_escape(word as u32) {
            encoded.push(b'\\');
            encoded.push(b'u');
            encoded.push(hex(word / 4096));
            encoded.push(hex(word / 256 % 16));
            encoded.push(hex(word / 16 % 16));
            encoded.push(hex(word % 16));
        } else {
            encoded.push(word as u8);
        }
        i += 1;
    }
    encoded
}

}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ce5ee5fa3195573284e1a4c8ae9cbac509e3d052b29c87cbb2301d76e403683b Convert serde_json output through the standard UTF-16 codec and return the verified encoder output as UTF-8.
pub fn wire_json(value: &Value) -> Result<String> {
    let serialized = serde_json::to_string(value)?;
    let words = serialized.encode_utf16().collect::<Vec<_>>();
    Ok(String::from_utf8(encode(&words))?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ca136fe79959241bfdcfc064ae6ad36d4ec8f1816d7283e6262a0beafb551293 Forward the exact serialized bytes to sha2 and format its digest as lowercase hex.
pub fn fingerprint(value: &Value) -> Result<String> {
    Ok(format!("{:x}", Sha256::digest(wire_json(value)?)))
}
