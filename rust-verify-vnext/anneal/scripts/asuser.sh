#!/bin/bash
# usage: asuser.sh <cmd...>  -- runs as user "ann" with the tmpfs cache
exec runuser -u ann -- env HOME=/home/ann XDG_CACHE_HOME=/mnt/ann/ucache PATH=/usr/local/bin:/usr/bin:/bin TMPDIR=/mnt/ann/tmp "$@"
