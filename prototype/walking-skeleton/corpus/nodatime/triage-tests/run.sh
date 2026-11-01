#!/bin/bash
# Copies these tests to a harness dir outside the repo and runs them there against the NodaTime source.
# Usage: run.sh [NODA_SRC_DIR]. Nothing of NodaTime's own build is used. Run under `job run` on the shared box.
set -e
here=$(cd "$(dirname "$0")" && pwd)
# Resolve now: the build below runs from the harness dir, not the caller's.
noda_src=""
if [ -n "${1:-}" ]; then noda_src=$(cd "$1" && pwd); fi
harness=$HOME/.cache/lvx/nodatime-ops-triage
mkdir -p "$harness"; rm -rf "$harness/Triage"
cp -r "$here/Triage" "$here/NodaTime.Triage.csproj" "$harness/"
cp "$here/../../specs/NodaTime.Invariants.cs" "$harness/Spec.cs.txt"
cd "$harness"
dotnet test NodaTime.Triage.csproj -p:SpecFile="$harness/Spec.cs.txt" ${noda_src:+-p:NodaSrc="$noda_src"} --logger "console;verbosity=normal"
