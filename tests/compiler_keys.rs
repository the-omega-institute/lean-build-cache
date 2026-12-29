// Apache-2.0. Adapted from compiler-cache tests at 0932320c and 58fe3106.
// Supply module observations directly instead of starting external programs.
use lean_build_cache::{
    observer_io::{fingerprint, wire_json},
    publication_policy::{resolved_mathlib, same_leaf_input, unoverridden},
};
use serde_json::json;
use sha2::{Digest, Sha256};

#[test]
fn compact_json_preserves_sequences_and_escapes_utf16_words() {
    let value = json!({"z": ["D5.Root", "Leaf"], "a": ["λ", "𝔸", "\u{7f}", "\n", "\\", "\""]});
    let expected =
        r#"{"a":["\u03bb","\ud835\udd38","\u007f","\n","\\","\""],"z":["D5.Root","Leaf"]}"#;
    assert_eq!(wire_json(&value).unwrap(), expected);
    assert_eq!(
        fingerprint(&value).unwrap(),
        format!("{:x}", Sha256::digest(expected.as_bytes()))
    );
    let mut reordered = value.clone();
    reordered["z"] = json!(["Leaf", "D5.Root"]);
    assert_ne!(
        fingerprint(&value).unwrap(),
        fingerprint(&reordered).unwrap()
    );
}

#[test]
fn compiler_environment_uses_the_resolved_package_and_refuses_overrides() {
    assert_eq!(resolved_mathlib(&[]), None);
    assert_eq!(resolved_mathlib(&[b"mathlib", b"mathlib"]), None);
    assert_eq!(
        resolved_mathlib(&[b"local".as_slice(), b"mathlib".as_slice()]),
        Some(1)
    );
    assert!(unoverridden(b"", b"", b"", b""));
    assert!(!unoverridden(b"", b"", b"", b"-Dfoo=true"));
    assert!(same_leaf_input(b"path", b"path", b"key", b"key"));
    assert!(!same_leaf_input(b"path", b"path", b"key", b"changed"));
}

// Direct byte comparison with the original 0932320c wire format.
#[test]
fn wire_matches_the_deployed_formatter() {
    use std::fmt::Write;
    for input in [
        String::new(),
        (0..=0xffff).filter_map(char::from_u32).collect(),
        "\u{10000}\u{1d538}\u{1f600}\u{10ffff}".to_owned(),
    ] {
        let value = json!([input, {"import":"D5.Root","options":["-j1","-j2"]}]);
        let serialized = serde_json::to_string(&value).unwrap();
        let mut encoded = String::with_capacity(serialized.len());
        for character in serialized.chars() {
            if character as u32 >= 0x7f {
                for word in character.encode_utf16(&mut [0; 2]) {
                    write!(encoded, "\\u{word:04x}").unwrap();
                }
            } else {
                encoded.push(character);
            }
        }
        assert_eq!(wire_json(&value).unwrap(), encoded);
        assert_eq!(
            fingerprint(&value).unwrap(),
            format!("{:x}", Sha256::digest(&encoded))
        );
    }
}

#[test]
fn pin_selects_the_original_import_family() {
    use lean_build_cache::compiler_keys::Package;
    let package = Package {
        plain: "plain".into(),
        mathlib: "mathlib".into(),
        complete: "complete".into(),
    };
    for name in ["Init", "Lean.Data", "Lake", "Std"] {
        assert_eq!(package.pin(false, &[name.into()]), "plain");
    }
    assert_eq!(package.pin(false, &[]), "plain");
    for name in [
        "Mathlib.Data",
        "Archive",
        "Counterexamples",
        "Batteries",
        "Qq",
        "Aesop",
        "ProofWidgets",
        "ImportGraph",
        "LeanSearchClient",
        "Plausible",
        "Cli",
    ] {
        assert_eq!(package.pin(false, &["Init".into(), name.into()]), "mathlib");
    }
    for name in ["", "MathlibExtra", "Λ", "D5.Root"] {
        assert_eq!(
            package.pin(false, &["Mathlib.Data".into(), name.into()]),
            "complete"
        );
    }
    assert_eq!(package.pin(true, &[]), "complete");
}

// Real compiler-plan inputs at 22368a34. All source bytes and the index were
// read separately. This test has no filesystem, network or command dependency.
#[test]
fn reproduce_published_keys_and_preserve_dependency_order() {
    use lean_build_cache::compiler_keys::{Environment, Package, keyed_target};
    let fixture: serde_json::Value =
        serde_json::from_str(include_str!("compiler-inputs.json")).unwrap();
    let environment: Environment =
        serde_json::from_value(fixture["compiler_environment"].clone()).unwrap();
    let pkg = Package {
        plain: fingerprint(&fixture["plain"]).unwrap(),
        mathlib: fingerprint(&fixture["mathlib"]).unwrap(),
        complete: String::new(),
    };
    let owner = fixture["owner"].as_str().unwrap();
    let build = fixture["build"].as_str().unwrap();
    let settings = fingerprint(&fixture["settings"]).unwrap();
    for row in fixture["modules"].as_array().unwrap() {
        let path = row["path"].as_str().unwrap();
        let file_sha = row["sha"].as_str().unwrap();
        let mut keys: Vec<(String, String)> = serde_json::from_value(row["keys"].clone()).unwrap();
        let external: Vec<String> = serde_json::from_value(row["external"].clone()).unwrap();
        let pin = pkg.pin(false, &external);
        let compute = |env: &Environment,
                       selected: &str,
                       cfg: &str,
                       input: &str,
                       deps: &[(String, String)]| {
            let address = keyed_target(env, owner, selected, path, build, cfg, input, deps);
            fingerprint(&serde_json::to_value(address).unwrap()).unwrap()
        };
        let expected = row["expected"].as_str().unwrap();
        assert_eq!(
            compute(&environment, pin, &settings, file_sha, &keys),
            expected
        );
        assert_ne!(
            compute(&environment, &pkg.plain, &settings, file_sha, &keys),
            expected
        );
        assert_ne!(
            compute(&environment, pin, &settings, "changed", &keys),
            expected
        );
        assert_ne!(
            compute(&environment, pin, "changed", file_sha, &keys),
            expected
        );
        let mut alternate = environment.clone();
        alternate.2 = "fixture".into();
        assert_ne!(
            compute(&alternate, pin, &settings, file_sha, &keys),
            expected
        );
        alternate = environment.clone();
        alternate.1 = vec!["linux-x64".into()];
        assert_ne!(
            compute(&alternate, pin, &settings, file_sha, &keys),
            expected
        );
        if keys.len() == 2 {
            keys.reverse();
            assert_ne!(
                compute(&environment, pin, &settings, file_sha, &keys),
                expected
            );
        }
    }
}
