#!/usr/bin/env bash
set -eu
rm -rf /content/pkg && mkdir -p /content/pkg/{logs,mir,lean}
cd /content/logs
du -sh /content/logs
# Verbatim logs. Control streams carry very long choice tapes: gzip them.
cp -r ./*.log ./*.stdout attempt1 attempt2 attempt3 /content/pkg/logs/ 2>/dev/null || true
for f in *.control.jsonl; do gzip -9c "$f" > "/content/pkg/logs/$f.gz"; done
cp /content/build.sh /content/job.sh /content/bakeoff/scripts/miriref.sh /content/bakeoff/scripts/certjobs.sh /content/pkg/logs/ 2>/dev/null || true
cd /content/bakeoff/mir
sha256sum *.json > /content/pkg/mir/SHA256SUMS
ls -l *.json > /content/pkg/mir/SIZES
for f in *.json; do
  size=$(stat -c %s "$f")
  if (( size <= 2000000 )); then cp "$f" /content/pkg/mir/; elif (( size <= 12000000 )); then gzip -9c "$f" > "/content/pkg/mir/$f.gz"; fi
done
cd /content/bakeoff/lean
sha256sum *.lean *.json > /content/pkg/lean/SHA256SUMS
ls -l > /content/pkg/lean/SIZES
for f in *; do
  size=$(stat -c %s "$f")
  if (( size <= 2000000 )); then cp "$f" /content/pkg/lean/; fi
done
cd /content/lean-miri && git rev-parse HEAD > /content/pkg/logs/lean-miri-commit.txt && git status --short >> /content/pkg/logs/lean-miri-commit.txt
cd /content && tar czf /content/pkg.tgz pkg && ls -la /content/pkg.tgz && du -sh /content/pkg/*
