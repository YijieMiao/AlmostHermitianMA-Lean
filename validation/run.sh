#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
mkdir -p audit/edition
d=audit/edition
lake build --wfail > "$d/build.log" 2>&1
lake test --wfail > "$d/test.log" 2>&1
for t in Back Targets Statements Edges Inventory
do
    lake env lean -j1 -DwarningAsError=true validation/"$t".lean > "$d/$t.log" 2>&1
done
lake env lean -j1 -DwarningAsError=true --run validation/Replay.lean > "$d/finalreplay.log" 2>&1
python3 validation/report.py "$d" "$d"
python3 validation/paths.py "$d/Edges.log" > "$d/paths.txt"
grep '^Checked ' "$d/paths.txt"
