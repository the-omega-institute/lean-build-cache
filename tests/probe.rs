use lean_build_cache::{Lake, Observation, Request, inspect, probe};

struct Fake(Option<Observation>);

impl Lake for Fake {
    fn run(&mut self, request: Request<'_>) -> Observation {
        assert_eq!(request.program, "lake");
        assert_eq!(
            request.args,
            ["build", "--no-cache", "--no-build", "Foo.Bar"]
        );
        assert_eq!(request.timeout_secs, 300);
        self.0.take().expect("unexpected or repeated command")
    }
}

#[test]
fn api_and_cli_preserve_the_requested_target_and_raw_evidence() {
    for (status, label, code) in [
        (Some(0), "ready", 0),
        (Some(3), "missing", 3),
        (Some(1), "failed", 1),
        (Some(124), "failed", 1),
        (None, "failed", 1),
    ] {
        let args = ["Foo.Bar".to_string()];
        let observation = || Observation::Exited(status, b"stdout".to_vec(), b"stderr".to_vec());
        for report in [
            probe("Foo.Bar", &mut Fake(Some(observation()))),
            inspect(&args, &mut Fake(Some(observation()))),
        ] {
            assert_eq!(report.target, "Foo.Bar");
            assert_eq!(report.status(), (label, code));
            assert_eq!(report.observation, Some(observation()));
        }
    }
}

#[test]
fn timeout_and_launch_failure_are_never_cache_misses() {
    for (observation, status) in [
        (Observation::Timeout, ("timeout", 124)),
        (Observation::Io(b"no lake".to_vec()), ("failed", 1)),
    ] {
        let args = ["Foo.Bar".to_string()];
        let report = inspect(&args, &mut Fake(Some(observation)));
        assert_eq!(report.status(), status);
        assert_eq!(report.target, "Foo.Bar");
    }
}

#[test]
fn reject_invalid_input_before_invoking_lake() {
    for args in [
        vec![],
        vec!["Foo", "Bar"],
        vec![""],
        vec!["--update"],
        vec![".Foo"],
        vec!["Foo..Bar"],
        vec!["Foo."],
        vec!["Foo/Bar"],
        vec!["Foo\nBar"],
    ] {
        let args = args.into_iter().map(str::to_owned).collect::<Vec<_>>();
        let report = inspect(&args, &mut Fake(None));
        assert_eq!(report.status(), ("invalid", 2));
        assert_eq!(report.observation, None);
    }
}

#[test]
fn cli_does_not_escape_valid_apostrophes_or_split_invalid_names_across_lines() {
    for (target, expected) in [
        ("Foo.Bar'", "ready\tFoo.Bar'\n"),
        ("bad\nname", "invalid\tbad\\nname\n"),
    ] {
        let report = lean_build_cache::Report {
            target,
            observation: if target == "Foo.Bar'" {
                Some(Observation::Exited(
                    Some(0),
                    b"out".to_vec(),
                    b"err".to_vec(),
                ))
            } else {
                None
            },
        };
        let (mut out, mut err) = (Vec::new(), Vec::new());
        report.write_to(&mut out, &mut err).unwrap();
        assert_eq!(out, expected.as_bytes());
        if target == "Foo.Bar'" {
            assert_eq!(err, b"outerrlake exit Some(0)\n");
        }
    }
}
