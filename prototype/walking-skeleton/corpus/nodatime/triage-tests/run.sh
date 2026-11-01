#!/bin/bash
# Copies these tests to a harness dir outside the repo and runs them there against the NodaTime source.
# Usage: run.sh [NODA_SRC_DIR]. Nothing of NodaTime's own build is used. Run under `job run` on the shared box.
set -e
here=$(cd "$(dirname "$0")" && pwd)
harness=$HOME/.cache/lvx/nodatime-ops-triage
mkdir -p "$harness"; rm -rf "$harness/Triage"
cp -r "$here/Triage" "$here/NodaTime.Triage.csproj" "$harness/"
cp "$here/../../specs/NodaTime.Invariants.cs" "$harness/Spec.cs.txt"
cd "$harness"
dotnet test NodaTime.Triage.csproj -p:SpecFile="$harness/Spec.cs.txt" ${1:+-p:NodaSrc="$1"} --logger "console;verbosity=normal"
