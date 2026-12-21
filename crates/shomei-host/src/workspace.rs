//! Lake projects (`toolchain/cli.md` of the specification).
//!
//! Shomei works on existing Lake projects without changes.  It reads
//! `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` itself.  A
//! `lakefile.lean` is a Lean program, which Shomei does not evaluate: the
//! host translates it to the same TOML form.

use crate::toolchain::{HostError, LEAN_TOOLCHAIN, LEAN_VERSION, LeanToolchain, Result, err, io_err, run};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    time::Duration,
};

/// The value of a Lean option given in a project's configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionValue {
    Bool(bool),
    Nat(u64),
    Str(String),
}

/// Which modules a library pattern covers (`Lake.Glob`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Glob {
    /// `Foo`: the module.
    One(String),
    /// `Foo.*`: the modules under it.
    Submodules(String),
    /// `Foo.+`: the module and the modules under it.
    AndSubmodules(String),
}

impl Glob {
    fn parse(text: &str) -> Glob {
        if let Some(prefix) = text.strip_suffix(".*") {
            Glob::Submodules(prefix.to_string())
        } else if let Some(prefix) = text.strip_suffix(".+") {
            Glob::AndSubmodules(prefix.to_string())
        } else {
            Glob::One(text.to_string())
        }
    }
}

/// A `lean_lib` of a package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lib {
    pub name: String,
    /// The directory the library's module names are relative to.
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    pub globs: Vec<Glob>,
    /// Options for every module of the library: the package's, then the
    /// library's own.
    pub options: BTreeMap<String, OptionValue>,
}

/// A dependency of the project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub dir: PathBuf,
}

/// A resolved Lake project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Workspace {
    pub root: PathBuf,
    pub package: String,
    pub libs: Vec<Lib>,
    pub default_targets: Vec<String>,
    /// The dependencies, in the order of the manifest.
    pub packages: Vec<Package>,
}

/// An import in a file's header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderImport {
    pub module: String,
    pub public: bool,
    pub meta: bool,
    pub all: bool,
}

/// The header of a Lean file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Header {
    /// The file starts with `module`.
    pub is_module: bool,
    /// The file starts with `prelude`: `Init` is not imported implicitly.
    pub is_prelude: bool,
    pub imports: Vec<HeaderImport>,
}

/// Skip whitespace and comments.
fn skip_trivia(src: &str, mut at: usize) -> usize {
    let bytes = src.as_bytes();
    loop {
        while at < bytes.len() && bytes[at].is_ascii_whitespace() {
            at += 1;
        }
        if bytes[at..].starts_with(b"--") {
            while at < bytes.len() && bytes[at] != b'\n' {
                at += 1;
            }
        } else if bytes[at..].starts_with(b"/-") {
            let mut depth = 1;
            at += 2;
            while at < bytes.len() && depth > 0 {
                if bytes[at..].starts_with(b"/-") {
                    depth += 1;
                    at += 2;
                } else if bytes[at..].starts_with(b"-/") {
                    depth -= 1;
                    at += 2;
                } else {
                    at += 1;
                }
            }
        } else {
            return at;
        }
    }
}

/// The token at `at`: a run of characters up to whitespace.
fn word(src: &str, at: usize) -> &str {
    let rest = &src[at..];
    &rest[..rest.find(|c: char| c.is_whitespace()).unwrap_or(rest.len())]
}

/// The module name at the start of `text` and the bytes it takes.  A
/// component may be written between `«` and `»`.
fn module_name(text: &str) -> (String, usize) {
    let mut name = String::new();
    let mut quoted = false;
    for (at, c) in text.char_indices() {
        match c {
            '«' => quoted = true,
            '»' => quoted = false,
            c if c.is_whitespace() && !quoted => return (name, at),
            c => name.push(c),
        }
    }
    (name, text.len())
}

/// Read the header of a Lean file: `module`, `prelude` and the imports.
pub fn read_header(src: &str) -> Header {
    let mut header = Header::default();
    let mut at = skip_trivia(src, 0);
    if word(src, at) == "module" {
        header.is_module = true;
        at = skip_trivia(src, at + "module".len());
    }
    if word(src, at) == "prelude" {
        header.is_prelude = true;
        at = skip_trivia(src, at + "prelude".len());
    }
    loop {
        let mut import = HeaderImport { module: String::new(), public: false, meta: false, all: false };
        let mut next = at;
        if word(src, next) == "public" {
            import.public = true;
            next = skip_trivia(src, next + "public".len());
        }
        if word(src, next) == "meta" {
            import.meta = true;
            next = skip_trivia(src, next + "meta".len());
        }
        if word(src, next) != "import" {
            break;
        }
        next = skip_trivia(src, next + "import".len());
        if word(src, next) == "all" {
            import.all = true;
            next = skip_trivia(src, next + "all".len());
        }
        let (name, len) = module_name(&src[next..]);
        if name.is_empty() {
            break;
        }
        import.module = name;
        header.imports.push(import);
        at = skip_trivia(src, next + len);
    }
    header
}

fn toml_options(table: Option<&toml::Value>, into: &mut BTreeMap<String, OptionValue>) {
    fn walk(prefix: &str, value: &toml::Value, into: &mut BTreeMap<String, OptionValue>) {
        match value {
            toml::Value::Boolean(b) => {
                into.insert(prefix.to_string(), OptionValue::Bool(*b));
            }
            toml::Value::Integer(n) => {
                into.insert(prefix.to_string(), OptionValue::Nat((*n).max(0) as u64));
            }
            toml::Value::String(s) => {
                into.insert(prefix.to_string(), OptionValue::Str(s.clone()));
            }
            // `pp.unicode.fun = true` is the nested table `pp.unicode.fun`.
            toml::Value::Table(t) => {
                for (k, v) in t {
                    let name = if prefix.is_empty() { k.clone() } else { format!("{prefix}.{k}") };
                    walk(&name, v, into);
                }
            }
            _ => {}
        }
    }
    if let Some(value) = table {
        walk("", value, into);
    }
}

fn strings(value: Option<&toml::Value>) -> Option<Vec<String>> {
    Some(value?.as_array()?.iter().filter_map(|v| v.as_str().map(str::to_string)).collect())
}

impl Workspace {
    /// Resolve the project at `root`.
    pub fn resolve(root: &Path, toolchain: &LeanToolchain) -> Result<Self> {
        let root = root.canonicalize().map_err(|e| io_err(root.display(), e))?;
        check_toolchain_file(&root)?;
        let config = Self::config_toml(&root, toolchain)?;
        let config: toml::Table =
            config.parse().map_err(|e| HostError(format!("{}: invalid configuration: {e}", root.display())))?;
        let package = match config.get("name").and_then(|v| v.as_str()) {
            Some(name) => name.trim_matches(['«', '»']).to_string(),
            None => return err(format!("{}: the configuration has no package name", root.display())),
        };
        let package_src = root.join(config.get("srcDir").and_then(|v| v.as_str()).unwrap_or("."));
        let mut package_options = BTreeMap::new();
        toml_options(config.get("leanOptions"), &mut package_options);
        let mut libs = Vec::new();
        for lib in config.get("lean_lib").and_then(|v| v.as_array()).into_iter().flatten() {
            let Some(name) = lib.get("name").and_then(|v| v.as_str()) else {
                return err(format!("{}: a lean_lib has no name", root.display()));
            };
            let name = name.trim_matches(['«', '»']).to_string();
            let roots = strings(lib.get("roots")).unwrap_or_else(|| vec![name.clone()]);
            let globs = strings(lib.get("globs"))
                .map(|g| g.iter().map(|g| Glob::parse(g)).collect())
                .unwrap_or_else(|| roots.iter().map(|r| Glob::One(r.clone())).collect());
            let mut options = package_options.clone();
            toml_options(lib.get("leanOptions"), &mut options);
            libs.push(Lib {
                name,
                src_dir: package_src.join(lib.get("srcDir").and_then(|v| v.as_str()).unwrap_or(".")),
                roots,
                globs,
                options,
            });
        }
        let default_targets = strings(config.get("defaultTargets")).unwrap_or_default();
        let packages = read_manifest(&root)?;
        Ok(Self { root, package, libs, default_targets, packages })
    }

    /// The project's configuration as TOML text.
    fn config_toml(root: &Path, toolchain: &LeanToolchain) -> Result<String> {
        let toml_path = root.join("lakefile.toml");
        if toml_path.is_file() {
            return std::fs::read_to_string(&toml_path).map_err(|e| io_err(toml_path.display(), e));
        }
        let lean_path = root.join("lakefile.lean");
        let source = std::fs::read(&lean_path)
            .map_err(|_| HostError(format!("{}: no lakefile.toml or lakefile.lean", root.display())))?;
        // The host evaluates the Lean configuration once; the answer is kept
        // for as long as the file does not change.
        let key: String = Sha256::digest(&source).iter().take(16).map(|b| format!("{b:02x}")).collect();
        let cache = crate::tool::cache_dir()?.join("lakefile").join(format!("{key}.toml"));
        if !cache.is_file() {
            let parent = cache.parent().expect("cache directory");
            std::fs::create_dir_all(parent).map_err(|e| io_err(parent.display(), e))?;
            let staging = parent.join(format!(".{key}.{}.toml", std::process::id()));
            let out = run(
                toolchain.command(&toolchain.lake()).arg("translate-config").arg("toml").arg(&staging).current_dir(root),
                Duration::from_secs(600),
            )?;
            if !out.success || !staging.is_file() {
                let _ = std::fs::remove_file(&staging);
                return err(format!(
                    "{}: the host could not evaluate lakefile.lean:\n{}",
                    root.display(),
                    out.diagnostics()
                ));
            }
            std::fs::rename(&staging, &cache).map_err(|e| io_err(cache.display(), e))?;
        }
        std::fs::read_to_string(&cache).map_err(|e| io_err(cache.display(), e))
    }

    /// The directory of the project's own compiled modules.
    pub fn build_dir(&self) -> PathBuf {
        self.root.join(".lake/build/lib/lean")
    }

    /// Where the host finds compiled modules: the dependencies, the project,
    /// then the toolchain.
    pub fn lean_path(&self, toolchain: &LeanToolchain) -> Vec<PathBuf> {
        let mut path: Vec<PathBuf> = self.packages.iter().map(|p| p.dir.join(".lake/build/lib/lean")).collect();
        path.push(self.build_dir());
        path.push(toolchain.root.join("lib/lean"));
        path
    }

    /// The library a module belongs to, and its source file.
    pub fn find_module(&self, module: &str) -> Option<(&Lib, PathBuf)> {
        let relative = PathBuf::from(module.replace('.', "/")).with_extension("lean");
        self.libs.iter().find_map(|lib| {
            let path = lib.src_dir.join(&relative);
            (lib.covers(module) && path.is_file()).then_some((lib, path))
        })
    }

    /// The modules of a library with their source files: the ones its
    /// patterns name, and the modules of the project those import.
    pub fn lib_modules(&self, lib: &Lib) -> Result<BTreeMap<String, PathBuf>> {
        let mut found = BTreeMap::new();
        let mut pending: Vec<String> = Vec::new();
        for glob in &lib.globs {
            match glob {
                Glob::One(module) => pending.push(module.clone()),
                Glob::Submodules(prefix) | Glob::AndSubmodules(prefix) => {
                    if matches!(glob, Glob::AndSubmodules(_)) {
                        pending.push(prefix.clone());
                    }
                    let mut under = BTreeSet::new();
                    collect_lean_files(&lib.src_dir.join(prefix.replace('.', "/")), prefix, &mut under)?;
                    pending.extend(under);
                }
            }
        }
        while let Some(module) = pending.pop() {
            if found.contains_key(&module) {
                continue;
            }
            let path = lib.src_dir.join(module.replace('.', "/")).with_extension("lean");
            if !path.is_file() {
                continue;
            }
            let source = std::fs::read_to_string(&path).map_err(|e| io_err(path.display(), e))?;
            for import in read_header(&source).imports {
                if self.libs.iter().any(|l| l.src_dir.join(import.module.replace('.', "/")).with_extension("lean").is_file())
                {
                    pending.push(import.module);
                }
            }
            found.insert(module, path);
        }
        Ok(found)
    }
}

impl Lib {
    /// Whether a module name falls under the library's roots.
    pub fn covers(&self, module: &str) -> bool {
        self.roots.iter().any(|root| module == root || module.strip_prefix(root.as_str()).is_some_and(|r| r.starts_with('.')))
    }
}

fn collect_lean_files(dir: &Path, prefix: &str, into: &mut BTreeSet<String>) -> Result<()> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Ok(());
    };
    for entry in entries {
        let entry = entry.map_err(|e| io_err(dir.display(), e))?;
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            collect_lean_files(&path, &format!("{prefix}.{name}"), into)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            into.insert(format!("{prefix}.{stem}"));
        }
    }
    Ok(())
}

/// Check that the project asks for the Lean version Shomei targets.
pub fn check_toolchain_file(root: &Path) -> Result<()> {
    let path = root.join("lean-toolchain");
    let text = std::fs::read_to_string(&path).map_err(|e| io_err(path.display(), e))?;
    let wanted = text.trim();
    let version = wanted.strip_prefix("leanprover/lean4:").map(|v| v.strip_prefix('v').unwrap_or(v));
    if version == Some(LEAN_VERSION) {
        Ok(())
    } else {
        err(format!("{}: the project uses `{wanted}`, but Shomei supports `{LEAN_TOOLCHAIN}` only", path.display()))
    }
}

/// The dependencies listed in `lake-manifest.json`.
fn read_manifest(root: &Path) -> Result<Vec<Package>> {
    use shomei_store::json;
    let path = root.join("lake-manifest.json");
    let Ok(text) = std::fs::read_to_string(&path) else {
        // A project without dependencies need not have a manifest.
        return Ok(Vec::new());
    };
    let bad = |e: json::JsonError| HostError(format!("{}: {e}", path.display()));
    let manifest = json::object(text.trim()).map_err(bad)?;
    let packages_dir = match manifest.get("packagesDir") {
        Some(raw) => json::string(raw).map_err(bad)?.into_owned(),
        None => ".lake/packages".to_string(),
    };
    let mut packages = Vec::new();
    for item in json::array(manifest.req("packages").map_err(bad)?).map_err(bad)? {
        let package = json::object(item.map_err(bad)?).map_err(bad)?;
        let name = package.str("name").map_err(bad)?.trim_matches(['«', '»']).to_string();
        let dir = match package.get("dir") {
            // A dependency on a local directory.
            Some(raw) if package.get("type") == Some("\"path\"") => root.join(json::string(raw).map_err(bad)?.as_ref()),
            _ => root.join(&packages_dir).join(&name),
        };
        packages.push(Package { name, dir });
    }
    Ok(packages)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headers() {
        let h = read_header("/- copyright -/\nimport A.B\nimport C -- trailing\n\ntheorem import : True := trivial");
        assert!(!h.is_module && !h.is_prelude);
        assert_eq!(h.imports.iter().map(|i| i.module.as_str()).collect::<Vec<_>>(), ["A.B", "C"]);

        let h = read_header(
            "module\n\npublic import Mathlib.Init\nimport all Foo.Bar\npublic meta import Lean.Elab\nmeta import «Odd Name».X\n\n/-! doc -/\n@[expose] public section",
        );
        assert!(h.is_module);
        let flags: Vec<_> = h.imports.iter().map(|i| (i.module.as_str(), i.public, i.meta, i.all)).collect();
        assert_eq!(
            flags,
            [
                ("Mathlib.Init", true, false, false),
                ("Foo.Bar", false, false, true),
                ("Lean.Elab", true, true, false),
                ("Odd Name.X", false, true, false),
            ]
        );
        assert!(read_header("prelude\nimport Init.Core").is_prelude);
        assert!(read_header("/- /- nested -/ still a comment -/ def x := 1").imports.is_empty());
    }

    #[test]
    fn globs() {
        assert_eq!(Glob::parse("Foo"), Glob::One("Foo".into()));
        assert_eq!(Glob::parse("Foo.+"), Glob::AndSubmodules("Foo".into()));
        assert_eq!(Glob::parse("Foo.Bar.*"), Glob::Submodules("Foo.Bar".into()));
    }
}
