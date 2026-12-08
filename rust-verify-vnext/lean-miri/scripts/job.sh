#!/usr/bin/env bash
# Start with nohup. Wait from a separate connection with flock on the job lock.
set -u
name=${1:?job name}
shift
exec 8>"/content/logs/$name.lock"
flock -x 8
touch "/content/logs/$name.started"
"$@"
status=$?
printf '%s\n' "$status" > "/content/logs/$name.status"
exit "$status"
