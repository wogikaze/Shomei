//! The `shomei` command (`toolchain/cli.md` of the specification).
//!
//! Exit codes follow the kernel's command: 0 when every declaration asked
//! about is checked, 1 when one is in error, 2 when none is in error but
//! one is left without a verdict, and 64 or more for a wrong invocation,
//! failed input or output, or a defect of Shomei itself.

use shomei_build::{
    PackOptions, ProjectOptions, ProjectReport, check_project,
    diff::{Side, diff_aux, diff_decls},
    export::{Format, check_written, write_environment},
    pack_build::{build_pack, full_decls, is_current, locate, manifest_field},
    project::{KernelPolicy, dependency_roots, project_modules},
};
use shomei_host::{DeclFiles, Host, HostError, HostKind, Workspace, workspace::check_toolchain_file};
use shomei_store::{Store, pack};
use std::{
    path::{Path, PathBuf},
    process::ExitCode,
    time::Duration,
};

const USAGE: u8 = 64;
const FAILED_IO: u8 = 74;

const HELP: &str = "\
shomei: a fast checker for a strict subset of Lean 4 (v4.36.0)

Usage: shomei <command> [options] [arguments]

Commands:
  check [TARGET...]     Check the project, or the given modules or files of it
  env build             Make the environment pack of the project's dependencies
  env status            Show the pack: its identity and whether it is checked
  export -o FILE        Write the checked environment as NDJSON or susz
  report                Show the breakdown of the last run
  serve                 Answer requests on standard input (JSON-RPC 2.0, one a
                        line): env/open, check, check/batch, proof/start, …
  lsp                   Serve an editor on standard input (the Language Server
                        Protocol)
  diff LEFT RIGHT       Compare two directories of host files declaration by declaration

Options:
  -d, --dir DIR         The project (default: the current directory)
  --host NAME           The host: leap or lean (default: leap when installed)
  --fallback POLICY     none, unsupported or all (default: all)
  --kernel POLICY       When the kernel checks: decl, end or none (default: decl)
  --axioms LIST         Axioms to allow besides the standard three, separated
                        by commas; `compiler` allows the ones that trust the
                        compiler (native_decide, bv_decide)
  --jobs N              Threads to use (default: the number of cores)
  --report FORMAT       Print the report on standard output: json
  --pack FILE           Use this pack instead of the one in the cache
  --pack-roots LIST     The modules whose import closure is the pack (default:
                        the roots of the libraries the project imports); other
                        modules of the dependencies are taken from the host
  --fuel N              The kernel's budget for one declaration
  --timeout SECONDS     The limit for one run of the host
  --no-reuse            Ask the host again even when its files are current, and
                        process every module again
  --no-reuse-modules    Process every module again, with the host's files as
                        they are
  --module-stage        Take every module whole from the host (what a host that
                        writes no elaboration data, such as Leap, gives anyway)
  --optimistic          Elaborate each file once before the host's part of it
                        is taken up, and keep what stands
  --no-proofs           Do not elaborate proofs: every theorem takes the host's
  --clock               Divide the processor time of the elaboration by kinds of
                        work (simp, type classes, definitional equality,
                        decision procedures) in the report
  --host-times          Ask the official Lean what time each declaration takes
                        it, to weight the self rate by (elaborates every file
                        once more; --jobs of them at once)
  --unregistered-builtins
                        Use Shomei's versions of tactics and notations also
                        where the library's source is not one they were checked
                        against (the report says so)
  --no-check            (env build) Do not check the dependencies with the kernel
  --format FORMAT       (export) ndjson or susz (default: by the file name)
  --verify              (export) Check the written file with the kernel as a whole
  --json                (report) Print the report as JSON
  -h, --help            Show this text
  -V, --version         Show the version
";

/// A wrong invocation, or a failure that is not a verdict.
struct Failure {
    code: u8,
    message: String,
}

fn usage<T>(message: impl Into<String>) -> Result<T, Failure> {
    Err(Failure { code: USAGE, message: message.into() })
}

impl From<HostError> for Failure {
    fn from(e: HostError) -> Self {
        Failure { code: FAILED_IO, message: e.0 }
    }
}

#[derive(Default)]
struct Args {
    command: Vec<String>,
    dir: Option<PathBuf>,
    host: Option<HostKind>,
    fallback: Option<String>,
    kernel: Option<KernelPolicy>,
    axioms: Vec<String>,
    report: Option<String>,
    pack: Option<PathBuf>,
    pack_roots: Option<Vec<String>>,
    out: Option<PathBuf>,
    format: Option<Format>,
    fuel: Option<usize>,
    timeout: Option<Duration>,
    no_reuse: bool,
    no_reuse_modules: bool,
    module_stage: bool,
    optimistic: bool,
    no_proofs: bool,
    clock: bool,
    host_times: bool,
    no_check: bool,
    unregistered_builtins: bool,
    jobs: Option<usize>,
    verify: bool,
    json: bool,
}

fn parse(raw: &[String]) -> Result<Args, Failure> {
    let mut args = Args::default();
    let mut i = 0;
    let value = |i: &mut usize, flag: &str| -> Result<String, Failure> {
        *i += 1;
        raw.get(*i).cloned().ok_or_else(|| Failure { code: USAGE, message: format!("{flag} needs a value") })
    };
    while i < raw.len() {
        let arg = raw[i].as_str();
        match arg {
            "-d" | "--dir" => args.dir = Some(PathBuf::from(value(&mut i, arg)?)),
            "--host" => {
                args.host = Some(match value(&mut i, arg)?.as_str() {
                    "leap" => HostKind::Leap,
                    "lean" => HostKind::Lean,
                    other => return usage(format!("--host: `{other}` is neither leap nor lean")),
                })
            }
            "--fallback" => {
                let policy = value(&mut i, arg)?;
                if !["none", "unsupported", "all"].contains(&policy.as_str()) {
                    return usage(format!("--fallback: `{policy}` is not none, unsupported or all"));
                }
                args.fallback = Some(policy);
            }
            "--kernel" => {
                let policy = value(&mut i, arg)?;
                args.kernel = Some(
                    KernelPolicy::from_name(&policy)
                        .ok_or_else(|| Failure { code: USAGE, message: format!("--kernel: `{policy}` is not decl, end or none") })?,
                );
            }
            "--axioms" => args.axioms.extend(value(&mut i, arg)?.split(',').filter(|a| !a.is_empty()).map(String::from)),
            "--jobs" | "-j" => {
                let jobs = value(&mut i, arg)?;
                match jobs.parse::<usize>() {
                    // The readers of sources work side by side; the module
                    // stage checks in one thread.
                    Ok(n) if n > 0 => args.jobs = Some(n),
                    _ => return usage(format!("--jobs: `{jobs}` is not a positive number")),
                }
            }
            "--report" => {
                let format = value(&mut i, arg)?;
                if format != "json" {
                    return usage(format!("--report: `{format}` is not json"));
                }
                args.report = Some(format);
            }
            "--pack" => args.pack = Some(PathBuf::from(value(&mut i, arg)?)),
            "--pack-roots" => {
                args.pack_roots = Some(value(&mut i, arg)?.split(',').filter(|r| !r.is_empty()).map(String::from).collect())
            }
            "-o" | "--out" => args.out = Some(PathBuf::from(value(&mut i, arg)?)),
            "--format" => {
                let format = value(&mut i, arg)?;
                args.format = Some(
                    Format::from_name(&format)
                        .ok_or_else(|| Failure { code: USAGE, message: format!("--format: `{format}` is not ndjson or susz") })?,
                );
            }
            "--fuel" => {
                let fuel = value(&mut i, arg)?;
                args.fuel = Some(fuel.parse().map_err(|_| Failure { code: USAGE, message: format!("--fuel: `{fuel}` is not a number") })?);
            }
            "--timeout" => {
                let seconds = value(&mut i, arg)?;
                let seconds: u64 =
                    seconds.parse().map_err(|_| Failure { code: USAGE, message: format!("--timeout: `{seconds}` is not a number of seconds") })?;
                args.timeout = Some(Duration::from_secs(seconds));
            }
            "--no-reuse" => args.no_reuse = true,
            "--no-reuse-modules" => args.no_reuse_modules = true,
            "--module-stage" => args.module_stage = true,
            "--optimistic" => args.optimistic = true,
            "--no-proofs" => args.no_proofs = true,
            "--clock" => args.clock = true,
            "--host-times" => args.host_times = true,
            "--no-check" => args.no_check = true,
            "--unregistered-builtins" => args.unregistered_builtins = true,
            "--verify" => args.verify = true,
            "--json" => args.json = true,
            flag if flag.starts_with('-') && flag.len() > 1 => return usage(format!("unknown option {flag}")),
            _ => args.command.push(arg.to_string()),
        }
        i += 1;
    }
    Ok(args)
}

/// The project a command works on.
struct Context {
    host: Host,
    workspace: Workspace,
}

fn context(args: &Args) -> Result<Context, Failure> {
    let dir = match &args.dir {
        Some(dir) => dir.clone(),
        None => std::env::current_dir().map_err(|e| Failure { code: FAILED_IO, message: e.to_string() })?,
    };
    // The version is checked before anything else is done (toolchain/cli.md).
    check_toolchain_file(&dir)?;
    let host = Host::discover(args.host)?;
    let workspace = Workspace::resolve(&dir, &host.lean)?;
    Ok(Context { host, workspace })
}

fn project_options(args: &Args, targets: &[String]) -> ProjectOptions {
    let mut options = ProjectOptions {
        targets: targets.to_vec(),
        pack_roots: args.pack_roots.clone(),
        pack: args.pack.clone(),
        reuse_exports: !args.no_reuse,
        reuse_modules: !args.no_reuse && !args.no_reuse_modules,
        jobs: args.jobs.unwrap_or_else(shomei_build::read::default_threads),
        stages: !args.module_stage,
        optimistic: args.optimistic,
        proofs: !args.no_proofs,
        clock: args.clock,
        host_times: args.host_times.then(|| args.jobs.unwrap_or_else(shomei_build::read::default_threads)),
        unregistered_builtins: args.unregistered_builtins,
        kernel: args.kernel.unwrap_or_default(),
        fuel: args.fuel,
        ..ProjectOptions::default()
    };
    for axiom in &args.axioms {
        if axiom == "compiler" {
            options.allow_compiler_trust = true;
        } else {
            options.allowed_axioms.push(axiom.clone());
        }
    }
    if let Some(timeout) = args.timeout {
        options.timeout = timeout;
        options.pack_options.timeout = timeout;
    }
    options.pack_options.reuse_exports = !args.no_reuse;
    options
}

/// Where the reports of the last run are kept.
fn report_files(workspace: &Workspace) -> (PathBuf, PathBuf) {
    let dir = workspace.root.join(".lake/shomei");
    (dir.join("report.json"), dir.join("report.txt"))
}

fn save_report(workspace: &Workspace, report: &ProjectReport) {
    let (json, text) = report_files(workspace);
    if let Some(dir) = json.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    // The report is a convenience: failing to keep it is not a failure of the run.
    let _ = std::fs::write(json, report.to_json());
    let _ = std::fs::write(text, report.summary());
}

fn run_check(args: &Args, targets: &[String]) -> Result<(Context, ProjectReport), Failure> {
    let context = context(args)?;
    let report = check_project(&context.host, &context.workspace, &project_options(args, targets))?;
    save_report(&context.workspace, &report);
    Ok((context, report))
}

fn print_verdict(report: &ProjectReport) {
    for problem in report.problems() {
        eprintln!("error: {problem}");
    }
    let t = report.totals();
    if !report.builtins.unregistered.is_empty() && report.unregistered_builtins {
        eprintln!("warning: {}", report.builtins.describe(true));
    }
    eprintln!(
        "{}: {} declarations in {} modules: {} checked, {} failed, {} disallowed, {} incomplete, {} undecided, {} unverified",
        report.project,
        t.decls,
        report.modules.iter().filter(|m| !m.dependency).count(),
        t.checked,
        t.failed,
        t.disallowed,
        t.incomplete,
        t.undecided,
        t.unverified
    );
}

fn check(args: &Args, targets: &[String]) -> Result<u8, Failure> {
    if args.fallback.as_deref() == Some("none") {
        // Before M1 Shomei elaborates nothing itself: without the host
        // every module is left without a verdict.
        let context = context(args)?;
        let modules = project_modules(&context.workspace, targets)?;
        for module in modules.keys() {
            eprintln!("undecided: {module}: the module needs the host, and the fallback is off");
        }
        return Ok(2);
    }
    let (_, report) = run_check(args, targets)?;
    print_verdict(&report);
    if args.report.is_some() {
        println!("{}", report.to_json());
    }
    Ok(report.exit_code() as u8)
}

fn env_command(args: &Args, sub: &[String]) -> Result<u8, Failure> {
    let context = context(args)?;
    let (host, workspace) = (&context.host, &context.workspace);
    let modules = project_modules(workspace, &[])?;
    let roots = match &args.pack_roots {
        Some(roots) => roots.clone(),
        None => dependency_roots(workspace, host, &modules)?,
    };
    let location = locate(workspace, &roots)?;
    let pack_file = args.pack.clone().unwrap_or_else(|| location.pack.clone());
    match sub.first().map(String::as_str) {
        Some("build") => {
            let timeout = args.timeout.unwrap_or(Duration::from_secs(4 * 3600));
            let built = host.build(workspace, &[], timeout)?;
            if !built.success {
                return Err(Failure {
                    code: FAILED_IO,
                    message: format!("the host failed to build the project:\n{}", built.diagnostics()),
                });
            }
            let options = PackOptions {
                check: !args.no_check,
                exports: Some(location.exports.clone()),
                reuse_exports: !args.no_reuse,
                timeout,
                threads: args.jobs.unwrap_or_else(shomei_build::read::default_threads),
            };
            let report = shomei_build::elab_data::making(&pack_file, || build_pack(host, workspace, &roots, &pack_file, &options))?;
            println!("{}", pack_file.display());
            eprintln!(
                "pack {}: {} modules, {} constants, {} instances, {} simp entries, {:.1} MiB, {}",
                &report.info.identity_hex()[..16],
                report.modules,
                report.constants,
                report.instances,
                report.simp_entries,
                report.bytes as f64 / (1 << 20) as f64,
                if report.info.checked { "checked by the kernel" } else { "not checked" }
            );
            for stage in &report.timings {
                eprintln!("  {:<50} {:>9.1} s", stage.name, stage.wall.as_secs_f64());
            }
            Ok(0)
        }
        Some("status") => {
            println!("roots: {}", roots.join(" "));
            println!("pack: {}", pack_file.display());
            if !pack_file.is_file() {
                println!("state: not built (run `shomei env build`)");
                return Ok(2);
            }
            let opened = match pack::open(&pack_file) {
                Ok(opened) => opened,
                Err(e) => {
                    println!("state: cannot be used ({e}); run `shomei env build`");
                    return Ok(2);
                }
            };
            println!("identity: {}", opened.info.identity_hex());
            println!(
                "checked: {}",
                if opened.info.checked { "yes, every declaration by the bundled kernel" } else { "no, the host is trusted" }
            );
            println!("current: {}", if is_current(&opened.info) { "yes" } else { "no, made by another version" });
            for key in ["lean", "shomei", "hostTool", "host", "packages", "axioms"] {
                if let Some(value) = manifest_field(&opened.info, key) {
                    println!("{key}: {value}");
                }
            }
            println!(
                "contents: {} modules, {} constants, {} instances, {} simp entries",
                opened.env.module_count(),
                opened.env.const_count(),
                opened.env.instance_count(),
                opened.env.simp_count()
            );
            let known = shomei_build::catalog::read_or_make(workspace, &pack_file, shomei_build::read::default_threads())?;
            println!("{}", known.check().describe(false));
            Ok(0)
        }
        _ => usage("env: expected `build` or `status`"),
    }
}

fn export(args: &Args, targets: &[String]) -> Result<u8, Failure> {
    let Some(out) = &args.out else { return usage("export: -o FILE is required") };
    let (context, report) = run_check(args, targets)?;
    // The environment is what the kernel accepted: declarations that are
    // not complete or build on axioms that are not allowed are part of it,
    // and the exit code still tells of them.
    let code = report.exit_code() as u8;
    print_verdict(&report);
    let timeout = args.timeout.unwrap_or(Duration::from_secs(4 * 3600));
    let dependencies = full_decls(&context.host, &context.workspace, &report.roots, &report.pack_exports, timeout)?;
    let format = args.format.unwrap_or_else(|| Format::of_path(out));
    let summary = write_environment(&report, &dependencies, out, format)?;
    eprintln!(
        "{}: {} declarations of the project after {:.1} MiB of the dependencies' ({:.1} MiB of NDJSON)",
        out.display(),
        summary.project_decls,
        summary.dependency_bytes as f64 / (1 << 20) as f64,
        summary.bytes as f64 / (1 << 20) as f64
    );
    if args.verify {
        match check_written(out) {
            Ok(n) => eprintln!("{}: the kernel accepts all {n} declarations", out.display()),
            Err(e) => {
                eprintln!("error: {}: the kernel rejects the written environment: {}", out.display(), e.0);
                return Ok(1);
            }
        }
    }
    Ok(code)
}

fn report(args: &Args) -> Result<u8, Failure> {
    let context = context(args)?;
    let (json, text) = report_files(&context.workspace);
    let file = if args.json { json } else { text };
    match std::fs::read_to_string(&file) {
        Ok(content) => {
            println!("{}", content.trim_end());
            Ok(0)
        }
        Err(_) => Err(Failure { code: FAILED_IO, message: "there is no report: run `shomei check` first".to_string() }),
    }
}

/// The host's files in a directory, as `shomei check` leaves them.
fn files_in(dir: &Path) -> DeclFiles {
    DeclFiles { decls: dir.join("decls.ndjson"), modules: dir.join("decls.modules.ndjson"), axioms: None }
}

fn diff(dirs: &[String]) -> Result<u8, Failure> {
    let [left, right] = dirs else { return usage("diff: expected two directories") };
    let (left, right) = (Path::new(left), Path::new(right));
    let store = Store::new();
    let all = |_: &str| true;
    let (a, b) = (Side::read(&store, &files_in(left), &all)?, Side::read(&store, &files_in(right), &all)?);
    // A constant from outside the two sides is taken not to be a theorem:
    // the comparison is then the stricter one.
    let decls = diff_decls(&store, &a, &b, &|_| false);
    for name in &decls.only_left {
        println!("only left: {name}");
    }
    for name in &decls.only_right {
        println!("only right: {name}");
    }
    for difference in &decls.differences {
        println!("differs: {}: {}: {}", difference.module, difference.name, difference.what.join("; "));
    }
    eprintln!("{}", decls.summary());
    let mut agrees = decls.agrees();
    let (aux_left, aux_right) = (left.join("aux.private.ndjson"), right.join("aux.private.ndjson"));
    if aux_left.is_file() && aux_right.is_file() {
        let aux = diff_aux(&store, &aux_left, &aux_right, &all, &|_| false)?;
        for entry in &aux.only_left {
            println!("only left: {entry}");
        }
        for entry in &aux.only_right {
            println!("only right: {entry}");
        }
        eprintln!(
            "{} entries of auxiliary information compared: {} only on the left, {} only on the right",
            aux.compared,
            aux.only_left.len(),
            aux.only_right.len()
        );
        agrees &= aux.agrees();
    }
    Ok(if agrees { 0 } else { 1 })
}

/// The pack of the project here, and the project.
fn pack_of_project(args: &Args) -> Option<(Context, PathBuf)> {
    let context = context(args).ok()?;
    let modules = project_modules(&context.workspace, &[]).ok()?;
    let roots = match &args.pack_roots {
        Some(roots) => roots.clone(),
        None => dependency_roots(&context.workspace, &context.host, &modules).ok()?,
    };
    let pack = locate(&context.workspace, &roots).ok()?.pack;
    Some((context, pack))
}

/// `shomei lsp`: the language server on standard input and output (`toolchain/lsp.md`).
fn lsp(args: &Args) -> Result<u8, Failure> {
    let project = pack_of_project(args);
    let Some(pack) = args.pack.clone().or_else(|| project.as_ref().map(|(_, pack)| pack.clone())) else {
        return usage("lsp: no project here, and no --pack");
    };
    let sources = project.as_ref().map(|(context, _)| shomei_build::pack_build::source_roots(&context.workspace, &context.host)).unwrap_or_default();
    let settings = shomei_build::lsp::Settings { pack, sources, host: project.as_ref().filter(|_| args.fallback.as_deref() != Some("none")).map(|(context, _)| context.host.clone()), workspace: project.map(|(context, _)| context.workspace) };
    shomei_build::lsp::serve(settings, std::io::stdin().lock(), std::io::stdout());
    Ok(0)
}

/// `shomei serve`: the server on standard input and output (`toolchain/server-api.md`).
fn serve(args: &Args) -> Result<u8, Failure> {
    // The pack `env/open` opens when it names none: the one given, or the one of the project here.
    let project = pack_of_project(args);
    let pack = args.pack.clone().or_else(|| project.as_ref().map(|(_, pack)| pack.clone()));
    let jobs = args.jobs.unwrap_or_else(shomei_build::read::default_threads);
    let server = shomei_build::server::Server::new(jobs, pack);
    // The host is there for what Shomei does not support, unless it is not wanted.  (Each request says itself what is
    // to go there.)
    if args.fallback.as_deref() != Some("none")
        && let Some((context, _)) = &project
        && let Ok(side) = shomei_build::fallback::Side::new(&context.host, &context.workspace, jobs.div_ceil(4), args.timeout.unwrap_or(Duration::from_secs(600)))
    {
        server.set_host(side);
    }
    server.serve(std::io::stdin().lock(), std::io::stdout());
    Ok(0)
}

fn run(raw: &[String]) -> Result<u8, Failure> {
    if raw.iter().any(|a| a == "-h" || a == "--help") || raw.is_empty() {
        print!("{HELP}");
        return Ok(if raw.is_empty() { USAGE } else { 0 });
    }
    if raw.iter().any(|a| a == "-V" || a == "--version") {
        println!("shomei {} (Lean {})", env!("CARGO_PKG_VERSION"), shomei_host::toolchain::LEAN_VERSION);
        return Ok(0);
    }
    let args = parse(raw)?;
    let Some((command, rest)) = args.command.split_first() else { return usage("no command given (see --help)") };
    match command.as_str() {
        "check" => check(&args, rest),
        "env" => env_command(&args, rest),
        "export" => export(&args, rest),
        "report" => report(&args),
        "diff" => diff(rest),
        "serve" => serve(&args),
        "lsp" => lsp(&args),
        "build" => usage(format!("{command}: not available yet in this version")),
        other => usage(format!("unknown command `{other}` (see --help)")),
    }
}

fn main() -> ExitCode {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    match run(&raw) {
        Ok(code) => ExitCode::from(code),
        Err(failure) => {
            eprintln!("shomei: {}", failure.message);
            ExitCode::from(failure.code)
        }
    }
}
