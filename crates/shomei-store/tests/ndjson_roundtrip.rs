//! The lean4export reader and writer keep every field of every declaration:
//! what is read, written and read again is the same list of declarations, and
//! the bytes written are stable.

use shomei_store::{
    Decl, Store,
    ndjson::{self, Reader, Record, Writer},
};
use std::path::PathBuf;

fn fixture(rel: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../shomei-aitp/tests").join(rel);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

fn read_all(store: &Store, text: &str) -> Vec<Decl> {
    let mut decls = Vec::new();
    ndjson::read(store, text.as_bytes(), |d| {
        decls.push(d);
        Ok(())
    })
    .unwrap();
    decls
}

fn write_all(store: &Store, decls: &[Decl]) -> String {
    let mut out = ndjson::header().into_bytes();
    let mut w = Writer::new(store);
    for d in decls {
        w.decl(d, &mut out);
    }
    String::from_utf8(out).unwrap()
}

#[test]
fn fixtures_round_trip() {
    for rel in ["fixtures/lsp_eta.ndjson", "fixtures/eq_bad.ndjson", "k_like/cast_good.ndjson", "k_like/cast_bad.ndjson"] {
        let text = fixture(rel);
        let store = Store::new();
        let decls = read_all(&store, &text);
        assert!(!decls.is_empty(), "{rel}");
        let written = write_all(&store, &decls);

        // Read back into the same store: maximal sharing makes equal
        // declarations equal values.
        assert_eq!(read_all(&store, &written), decls, "{rel}");
        // And into a fresh store: writing is a function of the declarations.
        let fresh = Store::new();
        let again = read_all(&fresh, &written);
        assert_eq!(write_all(&fresh, &again), written, "{rel}");

    }
}

#[test]
fn a_bundle_is_self_contained() {
    let text = fixture("k_like/cast_good.ndjson");
    let store = Store::new();
    let decls = read_all(&store, &text);
    for d in &decls {
        let bundle = String::from_utf8(ndjson::bundle(&store, d)).unwrap();
        let mut reader = Reader::without_header(&store);
        let mut got = Vec::new();
        for line in bundle.lines() {
            if let Record::Decl(d) = reader.line(line).unwrap() {
                got.push(d);
            }
        }
        assert_eq!(got, [d.clone()]);
    }
}

#[test]
fn the_reader_is_strict() {
    let header = ndjson::header();
    let reject = |lines: &str| {
        let store = Store::new();
        let text = format!("{header}{lines}");
        ndjson::read(&store, text.as_bytes(), |_| Ok(())).unwrap_err()
    };
    // No header.
    let store = Store::new();
    assert!(ndjson::read(&store, &b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n"[..], |_| Ok(())).is_err());
    // Unknown indices, redefinitions, extra and missing fields.
    assert!(reject("{\"in\":1,\"str\":{\"pre\":7,\"str\":\"a\"}}\n").message.contains("unknown name index"));
    assert!(reject("{\"ie\":0,\"sort\":0}\n{\"ie\":0,\"sort\":0}\n").message.contains("defined twice"));
    assert!(reject("{\"ie\":0,\"sort\":0,\"extra\":1}\n").message.contains("two fields"));
    assert!(reject("{\"app\":{\"arg\":0},\"ie\":1}\n").message.contains("expected the fields"));
    assert!(reject("{\"bvar\":0,\"ie\":0}\n{\"axiom\":{\"levelParams\":[],\"name\":0,\"type\":0}}\n")
        .message
        .contains("expected the fields"));
    assert!(reject("{\"ie\":0,\"natVal\":\"12x\"}\n").message.contains("decimal digits"));
    let e = reject("{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"sort\":9}\n");
    assert_eq!(e.line, 3);
}
