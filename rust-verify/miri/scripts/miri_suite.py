#!/usr/bin/env python3
"""Run every test of one cargo test target under Miri, one process per test.

Usage: miri_suite.py LABEL TIMEOUT_S JOBS MIRIFLAGS -- <cargo miri test args selecting ONE target>
Example: miri_suite.py ir-lib 600 2 "-Zmiri-disable-isolation" -- -p numenomics-ir --lib

Writes /content/logs/<LABEL>/<test>.log and /content/logs/<LABEL>/summary.tsv with
columns: test, status (PASS | FAIL | UB | TIMEOUT), wall seconds, exit code.
Env TEST_FILTER / TEST_EXCLUDE: regexes selecting / dropping test names.
"UB" means the log contains Miri's "Undefined Behavior" diagnostic; FAIL is any other
non-zero exit (assertion failure, unsupported operation, ...).
"""
import os, re, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

label, timeout_s, jobs, flags = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
assert sys.argv[5] == "--"
cargo_args = sys.argv[6:]
outdir = f"/content/logs/{label}"
os.makedirs(outdir, exist_ok=True)
env = dict(os.environ, MIRIFLAGS=flags)
base = ["cargo", "miri", "test", *cargo_args]

t0 = time.time()
lst = subprocess.run([*base, "--", "--list", "--format", "terse"], env=env, text=True,
                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
open(f"{outdir}/_list.log", "w").write(f"$ MIRIFLAGS='{flags}' {' '.join(base)} -- --list --format terse\n"
                                       + lst.stdout + lst.stderr + f"\n[build+list {time.time()-t0:.1f}s, exit {lst.returncode}]\n")
if lst.returncode != 0:
    sys.exit(f"list failed, see {outdir}/_list.log")
tests = [l[:-len(": test")] for l in lst.stdout.splitlines() if l.endswith(": test")]
tests = list(dict.fromkeys(tests))  # -Zmiri-many-seeds prints the list once per worker
flt = os.environ.get("TEST_FILTER")
if flt:
    tests = [t for t in tests if re.search(flt, t)]
exc = os.environ.get("TEST_EXCLUDE")
if exc:
    tests = [t for t in tests if not re.search(exc, t)]

def run(name):
    cmd = [*base, "--", "--exact", name, "--nocapture"]
    log = f"{outdir}/{name.replace('::', '__')}.log"
    t = time.time()
    with open(log, "w") as f:
        f.write(f"$ MIRIFLAGS='{flags}' timeout {timeout_s} {' '.join(cmd)}\n"); f.flush()
        p = subprocess.Popen(cmd, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = p.wait(timeout=timeout_s); status = None
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL); p.wait(); rc = 124; status = "TIMEOUT"
        dt = time.time() - t
        f.write(f"\n[wall {dt:.1f}s, exit {rc}]\n")
    body = open(log, errors="replace").read()
    if "Undefined Behavior" in body:
        status = "UB"
    elif status is None:
        # "1 passed; 0 failed" rather than the whole "test result: ok. 1 passed" line:
        # -Zmiri-many-seeds interleaves the workers' output ("test result: okok. 1 passed").
        status = "PASS" if rc == 0 and "1 passed; 0 failed" in body else "FAIL"
    return name, status, dt, rc

with ThreadPoolExecutor(jobs) as ex, open(f"{outdir}/summary.tsv", "w") as s:
    s.write("test\tstatus\twall_s\texit\n")
    for name, status, dt, rc in ex.map(run, tests):
        s.write(f"{name}\t{status}\t{dt:.1f}\t{rc}\n"); s.flush()
print(open(f"{outdir}/summary.tsv").read())
