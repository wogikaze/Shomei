#!/usr/bin/env python3
"""Measure Shomei against Leap on the corpora (quality/performance.md of the spec; M2.4, M4.3).

    scripts/bench.py [--runs N] [--what LIST] [--jobs LIST] [--shomei BINARY] [--out FILE] CORPUS...

What is measured (`--what`, a list; the default is all but `host`):

    leap      Leap builds the project from nothing of the project's own, the
              dependencies prepared before (they are Leap's cached sets).
    whole     `shomei check` of the project from nothing of the project's own:
              the host's build, its files, Shomei's elaboration, the kernel.
    self      `shomei check` with the host's files there: what Shomei does
              itself, with the clock that divides its processor time.
    parallel  `self` with each number of threads of `--jobs`: the efficiency.
    host      the time of the official Lean for each declaration, which weights
              the self rate (it is kept, and made again when a source changes).

The projects are checkouts of their own (`scripts/corpus.sh --bench` and
`--leap`), so that no other run's files are taken away.  Each run gives one line
of JSON to FILE (default: target/bench.jsonl) with the wall-clock time, the
processor time, the instructions in user mode, the largest resident set, and the
load of the machine before it and after; the table at the end says medians.  A
wall-clock time is marked `busy` when other work took more than a twentieth of
the machine while it was measured: such a number is not one to quote.  Fewer than
three runs give no ratio to claim.
"""
import argparse
import json
import os
import pathlib
import platform
import shutil
import statistics
import subprocess
import sys
import time

HOME = pathlib.Path.home()
ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPORA = pathlib.Path(os.environ.get("SHOMEI_CORPORA", HOME / ".cache/shomei/corpora"))
LEAP = os.environ.get(
    "SHOMEI_LEAP",
    str(HOME / "wgkz/archive-Shomei/benchmarks/repos/subset-study/dist/leap-4.36-0.10-linux-x86_64/bin/leap"),
)


def machine():
    model = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "?")
    memory = int(next(l for l in open("/proc/meminfo") if l.startswith("MemTotal")).split()[1]) * 1024
    return {"processor": model, "cores": os.cpu_count(), "memoryBytes": memory, "system": platform.platform()}


def busy_seconds():
    """The processor time all processes of the machine have used."""
    fields = [int(x) for x in open("/proc/stat").readline().split()[1:]]
    user, nice, system, _idle, _iowait, irq, softirq, steal = fields[:8]
    return (user + nice + system + irq + softirq + steal) / os.sysconf("SC_CLK_TCK")


def run(command, cwd, env=None, log=None):
    """Run `command`; what it cost, with the processes it started."""
    counts = pathlib.Path(f"/tmp/shomei-bench-{os.getpid()}.perf")
    perf = shutil.which("perf")
    wrapped = [perf, "stat", "-x", ",", "-e", "instructions:u", "-o", str(counts), "--", *command] if perf else command
    before, load = busy_seconds(), os.getloadavg()[0]
    with open(log or os.devnull, "wb") as out:
        started = time.monotonic()
        child = subprocess.Popen(wrapped, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(child.pid, 0)
        wall = time.monotonic() - started
    child.returncode = os.waitstatus_to_exitcode(status)
    cpu = usage.ru_utime + usage.ru_stime
    others = max(0.0, busy_seconds() - before - cpu)
    instructions = None
    if perf and counts.is_file():
        for line in counts.read_text().splitlines():
            fields = line.split(",")
            if len(fields) > 2 and fields[2].startswith("instructions") and fields[0].isdigit():
                instructions = int(fields[0])
        counts.unlink()
    return {
        "exit": child.returncode,
        "wallSeconds": round(wall, 3),
        "cpuSeconds": round(cpu, 3),
        "instructions": instructions,
        "peakRssBytes": usage.ru_maxrss * 1024,
        "loadBefore": load,
        "loadAfter": os.getloadavg()[0],
        "othersCpuSeconds": round(others, 1),
        "busy": others > 0.05 * wall * os.cpu_count(),
    }


def remove(path):
    if path.is_dir() and not path.is_symlink():
        shutil.rmtree(path)
    elif path.exists() or path.is_symlink():
        path.unlink()


def leap_home(scratch):
    """A home directory for Leap that has the user's cached dependencies and nothing it kept of the projects."""
    home = scratch / "leap-home"
    cache = home / ".cache/leap"
    remove(cache)
    cache.mkdir(parents=True)
    own = {"ws-snapshots", "ws-sets", "ws-kernels", "latest-check.json"}
    for entry in (HOME / ".cache/leap").iterdir():
        if entry.name not in own and not entry.name.startswith("."):
            (cache / entry.name).symlink_to(entry)
    for name in (".elan", ".leap"):
        if (HOME / name).exists() and not (home / name).exists():
            (home / name).symlink_to(HOME / name)
    return home


def leap_build(corpus, scratch, jobs):
    project = (CORPORA / f"{corpus}-leap").resolve()
    # The project's own results; the packages it names beside Mathlib are built with it.
    remove(project / ".lake/leap/build")
    remove(project / ".lake/leap/plans")
    env = {**os.environ, "HOME": str(leap_home(scratch))}
    command = [LEAP, "build", "--offline"] + (["-j", str(jobs)] if jobs else [])
    record = run(command, project, env, scratch / f"{corpus}.leap.log")
    status = project / ".lake/leap/build/status.jsonl"
    if status.is_file():
        rows = [json.loads(line) for line in status.read_text().splitlines()]
        record["modules"] = len(rows)
        record["modulesCached"] = sum(1 for row in rows if row.get("cached"))
        record["modulesFailed"] = sum(1 for row in rows if row.get("status") != "built")
    return record


def shomei(binary, corpus, scratch, *options, fresh):
    project = (CORPORA / f"{corpus}-bench").resolve()
    if fresh:
        for made in (".lake/build", ".lake/shomei", ".lake/config"):
            remove(project / made)
    has_mathlib = '"mathlib"' in (project / "lake-manifest.json").read_text()
    command = [binary, "check", "-d", str(project), "--host", "lean", "--axioms", "compiler", "--report", "json", *options]
    if has_mathlib:
        command += ["--pack-roots", "Lean,Mathlib,Std"]
    log = scratch / f"{corpus}.shomei.json"
    record = run(command, project, None, log)
    text = log.read_text(errors="replace")
    start = text.find('{"project"')
    if start >= 0:
        report, _ = json.JSONDecoder().raw_decode(text[start:])
        for key in ("versions", "totals", "selfRate", "fallback", "stages", "elaboratedCost", "ownCost", "peakMemoryBytes"):
            record[key] = report.get(key)
        record["discrepancies"] = report.get("adoptionMismatches")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("corpora", nargs="+")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--what", default="leap,whole,self,parallel")
    parser.add_argument("--jobs", default=f"1,2,4,8,{os.cpu_count()}")
    parser.add_argument("--shomei", default=str(ROOT / "target/release/shomei"))
    parser.add_argument("--out", default=str(ROOT / "target/bench.jsonl"))
    parser.add_argument("--scratch", default=str(ROOT / "target/bench"))
    args = parser.parse_args()
    what = args.what.split(",")
    scratch, out = pathlib.Path(args.scratch), pathlib.Path(args.out)
    scratch.mkdir(parents=True, exist_ok=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    here = machine()
    print(json.dumps(here), file=sys.stderr)
    records = []

    def keep(corpus, kind, jobs, record):
        record = {"corpus": corpus, "what": kind, "jobs": jobs, "machine": here, "at": time.strftime("%FT%T%z"), **record}
        records.append(record)
        with open(out, "a") as sink:
            sink.write(json.dumps(record) + "\n")
        print(
            f"{corpus} {kind} -j{jobs}: exit {record['exit']}, {record['wallSeconds']} s, cpu {record['cpuSeconds']} s, "
            f"{(record['instructions'] or 0) / 1e9:.1f} G instructions{' (busy)' if record['busy'] else ''}",
            file=sys.stderr,
        )

    everything = os.cpu_count()
    for corpus in args.corpora:
        for _ in range(args.runs):
            # The two in turn, so that a change of the machine's load falls on both.
            if "leap" in what:
                keep(corpus, "leap", everything, leap_build(corpus, scratch, everything))
            if "whole" in what:
                keep(corpus, "whole", everything, shomei(args.shomei, corpus, scratch, "-j", str(everything), fresh=True))
            if "self" in what:
                keep(corpus, "self", 1, shomei(args.shomei, corpus, scratch, "-j", "1", "--clock", "--no-reuse-modules", fresh=False))
            if "parallel" in what:
                for jobs in map(int, args.jobs.split(",")):
                    keep(corpus, "parallel", jobs, shomei(args.shomei, corpus, scratch, "-j", str(jobs), "--no-reuse-modules", fresh=False))
        if "host" in what:
            keep(corpus, "host", everything, shomei(args.shomei, corpus, scratch, "-j", str(everything), "--host-times", fresh=False))

    # The table: medians.
    def median(corpus, kind, jobs, field):
        found = [r[field] for r in records if (r["corpus"], r["what"], r["jobs"]) == (corpus, kind, jobs) and r["exit"] in (0, 1, 2) and r.get(field) is not None]
        return statistics.median(found) if found else None

    def show(value, scale=1.0, unit=""):
        return "-" if value is None else f"{value * scale:.1f}{unit}"

    print(f"{'corpus':16} {'what':10} {'jobs':>4} {'wall s':>9} {'cpu s':>9} {'G instr':>9}")
    for corpus, kind, jobs in dict.fromkeys((r["corpus"], r["what"], r["jobs"]) for r in records):
        print(
            f"{corpus:16} {kind:10} {jobs:4} {show(median(corpus, kind, jobs, 'wallSeconds')):>9} "
            f"{show(median(corpus, kind, jobs, 'cpuSeconds')):>9} {show(median(corpus, kind, jobs, 'instructions'), 1e-9):>9}"
        )
    for corpus in args.corpora:
        leap, whole = (median(corpus, kind, everything, "wallSeconds") for kind in ("leap", "whole"))
        if leap and whole:
            print(f"{corpus}: the whole check takes {whole / leap:.2f} of Leap's time (the target is 0.20)")
        one = median(corpus, "parallel", 1, "wallSeconds")
        for jobs in map(int, args.jobs.split(",")):
            many = median(corpus, "parallel", jobs, "wallSeconds")
            if one and many and jobs > 1:
                print(f"{corpus}: {jobs} threads are {one / many:.2f} times as fast as one: {100 * one / many / jobs:.0f} % efficiency (the target is 80 %)")
    if args.runs < 3:
        print("fewer than three runs: no ratio is to be claimed from these")
    if any(r["busy"] for r in records):
        print("other work ran on the machine: the wall-clock times are provisional")


if __name__ == "__main__":
    main()
