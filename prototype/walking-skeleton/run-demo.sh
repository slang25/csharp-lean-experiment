#!/usr/bin/env bash
# PROTOTYPE: builds the tool and every sample from clean, captures outputs, renders report/report.html.
set -uo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
out=report/data; rm -rf "$out"; mkdir -p "$out"
dotnet build src/LeanVerify.Tool -v q -nologo > "$out/tool-build.txt" 2>&1
for s in Clamp.Passing Clamp.Failing Unsupported; do
  rm -rf samples/$s/obj samples/$s/bin
  start=$(date +%s.%N)
  dotnet build samples/$s -nologo 2>&1 | grep -E "leanverify|error LV" | sort -u \
    | sed -E "s#$PWD/##g; s# \[[^]]*csproj\]##" > "$out/$s.build.txt"
  echo "$(echo "$(date +%s.%N) - $start" | bc)" > "$out/$s.seconds.txt"
  lean=samples/$s/obj/Debug/net10.0/leanverify/lean
  [ -f $lean/Generated.lean ] && cp $lean/Generated.lean "$out/$s.lean" && cp $lean/sourcemap.json "$out/$s.sourcemap.json" && cp $lean/lake.log "$out/$s.lake.log"
done
python3 report/make-report.py
