//! The `shomei` command on a small project (`toolchain/cli.md`): the
//! commands of M0.4 and their exit codes.
//!
//! The official Lean toolchain is required; without it the test reports
//! that it did not run (and fails under `SHOMEI_REQUIRE_GATES`).

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

fn shomei(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = Command::new(env!("CARGO_BIN_EXE_shomei"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run shomei");
    (status.code().unwrap_or(-1), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

#[test]
fn the_commands_check_export_and_report() {
    if let Err(e) = shomei_host::Host::discover(Some(shomei_host::HostKind::Lean)) {
        assert!(std::env::var_os("SHOMEI_REQUIRE_GATES").is_none(), "the official Lean toolchain is required: {e}");
        eprintln!("[cli] NOT RUN: {e}");
        return;
    }
    let dir = std::env::temp_dir().join(format!("shomei-m04-cli-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let fixture = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../shomei-build/tests/fixtures/project");
    copy_dir(&fixture, &dir);

    // Invocations that are wrong exit with 64 or more and do nothing.
    let (code, out, _) = shomei(&dir, &["--version"]);
    assert_eq!(code, 0);
    assert!(out.starts_with("shomei ") && out.contains("4.36.0"), "{out}");
    assert_eq!(shomei(&dir, &["--help"]).0, 0);
    assert_eq!(shomei(&dir, &["check", "--no-such-option"]).0, 64);
    assert_eq!(shomei(&dir, &["frobnicate"]).0, 64);
    assert_eq!(shomei(&dir, &["report", "--host", "lean"]).0, 74, "no run yet");

    // Without the fallback nothing can be decided yet.
    let (code, _, err) = shomei(&dir, &["check", "--host", "lean", "--fallback", "none"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("Demo.Basic"), "{err}");

    // The whole project has a hole and axioms that are not allowed.
    let (code, out, err) = shomei(&dir, &["check", "--host", "lean"]);
    assert_eq!(code, 1, "{err}");
    assert!(out.is_empty());
    assert!(err.contains("Demo.Gaps: Demo.unfinished") && err.contains("Demo.assumed"), "{err}");
    // Allowing the axioms leaves the hole.
    let (code, _, err) = shomei(&dir, &["check", "--host", "lean", "--axioms", "Demo.assumed,compiler"]);
    assert_eq!(code, 1, "{err}");
    assert!(err.contains("Demo.unfinished") && !err.contains("Demo.assumed"), "{err}");

    // A module that is all proved, named as a module and as a file.
    let (code, out, err) = shomei(&dir, &["check", "--host", "lean", "Demo.Proofs", "--report", "json"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.starts_with("{\"project\":\"demo\",\"host\":\"lean\"") && out.contains("\"failed\":0"), "{out}");
    // A theorem Shomei proves is its own; a definition is the host's.
    assert!(out.contains("\"name\":\"Demo.Tree.size_mirror\",\"kind\":\"thm\",\"origin\":\"own\",\"status\":\"checked\""), "{out}");
    assert!(out.contains("\"name\":\"Demo.Tree.size\",\"kind\":\"def\",\"origin\":\"declaration\",\"status\":\"checked\""), "{out}");
    // Without proofs, the statement of a theorem is Shomei's and its proof the host's.
    let (code, out, err) = shomei(&dir, &["check", "--host", "lean", "Demo.Proofs", "--report", "json", "--no-proofs", "--no-reuse"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("\"name\":\"Demo.Tree.size_mirror\",\"kind\":\"thm\",\"origin\":\"proofBody\",\"status\":\"checked\""), "{out}");
    // With every module taken whole from the host, as with a host that writes no elaboration data.
    let (code, out, err) = shomei(&dir, &["check", "--host", "lean", "Demo.Proofs", "--report", "json", "--module-stage", "--no-reuse"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("\"name\":\"Demo.Tree.size_mirror\",\"kind\":\"thm\",\"origin\":\"module\",\"status\":\"checked\""), "{out}");
    assert!(out.contains("\"stages\":{\"scan: project\":{\"wallSeconds\":"), "{out}");
    let (code, _, err) = shomei(&dir, &["check", "--host", "lean", "Demo/Proofs.lean", "--kernel", "none"]);
    assert_eq!(code, 2, "{err}");

    // The breakdown of the last run.
    let (code, out, _) = shomei(&dir, &["report", "--host", "lean"]);
    assert_eq!(code, 0);
    assert!(out.contains("self rate: 0.0% of declarations") && out.contains("fallback: module"), "{out}");
    let (code, out, _) = shomei(&dir, &["report", "--host", "lean", "--json"]);
    assert_eq!(code, 0);
    assert!(out.contains("\"kernel\":\"none\""), "{out}");

    // The pack of the dependencies.
    let (code, out, err) = shomei(&dir, &["env", "status", "--host", "lean"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("roots: Lean Std") && out.contains("checked: yes") && out.contains("current: yes"), "{out}");

    // The environment written out, in both formats, and checked as a whole.
    let written = dir.join("proofs.ndjson");
    let (code, _, err) = shomei(&dir, &["export", "--host", "lean", "Demo.Proofs", "-o", written.to_str().unwrap(), "--verify"]);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("the kernel accepts all"), "{err}");
    let first = std::fs::read_to_string(&written).unwrap();
    assert!(first.starts_with("{\"meta\":"));
    let packed = dir.join("proofs.susz");
    let (code, _, err) = shomei(&dir, &["export", "--host", "lean", "Demo.Proofs", "-o", packed.to_str().unwrap(), "--verify"]);
    assert_eq!(code, 0, "{err}");
    assert!(std::fs::metadata(&packed).unwrap().len() > 0);
    assert_eq!(shomei(&dir, &["export", "--host", "lean"]).0, 64, "no output file");

    // The host's files compared with themselves, and with a changed copy.
    let exports = dir.join(".lake/shomei");
    let (code, _, err) = shomei(&dir, &["diff", exports.to_str().unwrap(), exports.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("0 differ"), "{err}");
    let changed = dir.join("changed");
    copy_dir(&exports, &changed);
    let text = std::fs::read_to_string(changed.join("decls.ndjson")).unwrap();
    // `Demo.two_eq : 1 + 1 = 2` becomes a statement about another number.
    let record = text.lines().find(|l| l.contains("\"natVal\":\"2\"")).expect("the literal 2");
    std::fs::write(changed.join("decls.ndjson"), text.replace(record, &record.replace("\"natVal\":\"2\"", "\"natVal\":\"3\""))).unwrap();
    let (code, out, err) = shomei(&dir, &["diff", exports.to_str().unwrap(), changed.to_str().unwrap()]);
    assert_eq!(code, 1, "{err}");
    assert!(out.lines().any(|l| l.starts_with("differs: ") && l.contains("type of")), "{out}");

    // The server (M1.4): requests on standard input, a line each, on the pack the check made.  The requests
    // about a session are answered in the order they come, so the snapshot is there for the checks after it.
    let mut server = Command::new(env!("CARGO_BIN_EXE_shomei"))
        .args(["serve", "--host", "lean", "--jobs", "2"])
        .current_dir(&dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("run shomei serve");
    {
        use std::io::Write;
        let mut input = server.stdin.take().unwrap();
        for request in [
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#,
            r#"{"jsonrpc":"2.0","id":2,"method":"env/open","params":{"imports":["Init"]}}"#,
            r#"{"jsonrpc":"2.0","id":3,"method":"check","params":{"snapshot":1,"source":"theorem cli_t (a b : Nat) : a + b = b + a := Nat.add_comm a b"}}"#,
            r#"{"jsonrpc":"2.0","id":4,"method":"check","params":{"snapshot":1,"source":"theorem cli_u : 1 = 2 := rfl"}}"#,
            r#"{"jsonrpc":"2.0","id":5,"method":"no/such"}"#,
        ] {
            writeln!(input, "{request}").unwrap();
        }
    }
    let answered = server.wait_with_output().expect("the server ends with its input");
    assert!(answered.status.success());
    let answers = String::from_utf8_lossy(&answered.stdout).into_owned();
    let answer = |id: u32| answers.lines().find(|l| l.contains(&format!("\"id\":{id},"))).unwrap_or_else(|| panic!("no answer to {id}: {answers}"));
    assert!(answer(1).contains("\"lean\":\"4.36.0\"") && answer(1).contains("check/batch"), "{answers}");
    assert!(answer(2).contains("\"snapshot\":1"), "{answers}");
    assert!(answer(3).contains("\"status\":\"checked\"") && answer(3).contains("cli_t"), "{answers}");
    assert!(answer(4).contains("\"status\":\"failed\""), "{answers}");
    assert!(answer(5).contains("-32601"), "{answers}");

    // Another Lean version is refused before anything is done.
    std::fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    let (code, _, err) = shomei(&dir, &["check", "--host", "lean"]);
    assert!(code >= 64, "{err}");
    assert!(err.contains("v4.36.0"), "{err}");

    let _ = std::fs::remove_dir_all(&dir);
}
