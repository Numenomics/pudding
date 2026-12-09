#!/bin/bash
# run2.sh <mode:fast|full> <unitdir> <outname> [extra flags]   (as user ann)
mode=$1; u=$2; o=/home/ann/out/$3; shift 3
rm -rf "$o" "$o.receipt.json" "$o.log"
cd "$u"
start=$(date +%s.%N)
if [ "$mode" = fast ]; then
  cargo-anneal anneal verify --request request.json --color never --allow-unsandboxed-elaboration --fast-check "$@" > "$o.log" 2>&1
else
  cargo-anneal anneal verify --request request.json --color never --allow-unsandboxed-elaboration \
    --artifacts "$o" --receipt-out "$o.receipt.json" --verbose "$@" > "$o.log" 2>&1
fi
rc=$?
end=$(date +%s.%N)
echo "EXIT=$rc WALL=$(python3 -c "print(round($end-$start,1))")s" >> "$o.log"
