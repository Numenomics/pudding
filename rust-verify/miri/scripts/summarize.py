#!/usr/bin/env python3
"""Build logs/SUMMARY.md from the raw per-test logs written by miri_suite.py.

Usage: summarize.py LOGS_DIR > LOGS_DIR/SUMMARY.md

The status of every test is recomputed from its log, not copied from summary.tsv, for two
reasons (both are driver bugs of the first runs, fixed in miri_suite.py since):
  * `-Zmiri-many-seeds` interleaves worker output ("test result: okok. 1 passed"), so the
    old PASS check missed some passing seeded runs and wrote FAIL with exit code 0;
  * the first 64-seed run listed each test once per seed and ran it several times, so its
    summary.tsv has duplicate rows. Here the last finished run of each test is kept (its
    log file is the one on disk) and the number of runs is shown.
"""
import csv, os, re, sys
from collections import Counter, defaultdict

root = sys.argv[1]
ORDER = ["PASS", "FAIL", "UB", "TIMEOUT"]


def classify(body, rc, old):
    if "Undefined Behavior" in body:
        return "UB"
    if old == "TIMEOUT":
        return "TIMEOUT"
    return "PASS" if rc == 0 and "1 passed; 0 failed" in body else "FAIL"


def detail(body, status):
    if status == "UB":
        m = re.search(r"error: Undefined Behavior: ([^\n]*)", body)
        return m.group(1)[:150] if m else ""
    if status == "FAIL":
        m = re.search(r"panicked at ([^\n]*):\n([^\n]*)", body)
        if m:
            return f"panic at `{m.group(1)}`: {m.group(2)[:110]}"
        m = re.search(r"error: ([^\n]*)", body)
        return m.group(1)[:150] if m else ""
    return ""


labels = sorted(d for d in os.listdir(root) if os.path.isfile(f"{root}/{d}/summary.tsv"))
print("# Miri results, regenerated from the raw logs by `scripts/summarize.py`\n")
print("| Label | MIRIFLAGS | Tests | PASS | FAIL | UB | TIMEOUT | Sum of wall s |")
print("|---|---|---|---|---|---|---|---|")
tables = []
for label in labels:
    rows = list(csv.DictReader(open(f"{root}/{label}/summary.tsv"), delimiter="\t"))
    runs = Counter(r["test"] for r in rows)
    last = {r["test"]: r for r in rows}
    flags = ""
    first = open(f"{root}/{label}/_list.log", errors="replace").readline()
    m = re.search(r"MIRIFLAGS='([^']*)'", first)
    if m:
        flags = m.group(1)
    out, count, total = [], Counter(), 0.0
    for test, r in sorted(last.items()):
        body = open(f"{root}/{label}/{test.replace('::', '__')}.log", errors="replace").read()
        rc = int(r["exit"])
        status = classify(body, rc, r["status"])
        note = detail(body, status)
        if status != r["status"]:
            note = (note + " " if note else "") + f"(summary.tsv said {r['status']})"
        if runs[test] > 1:
            note = (note + " " if note else "") + f"({runs[test]} runs, all {'/'.join(sorted({x['status'] for x in rows if x['test'] == test}))})"
        count[status] += 1
        total += float(r["wall_s"])
        out.append(f"| `{test}` | {status} | {r['wall_s']} | {rc} | {note} |")
    print(f"| `{label}` | `{flags}` | {len(last)} | " + " | ".join(str(count[s]) for s in ORDER) + f" | {total:.0f} |")
    tables.append((label, flags, out))

for label, flags, out in tables:
    print(f"\n## `{label}`  (`MIRIFLAGS='{flags}'`)\n")
    print("| Test | Status | Wall s | Exit | Note |")
    print("|---|---|---|---|---|")
    print("\n".join(out))
