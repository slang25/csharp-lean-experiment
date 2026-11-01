#!/usr/bin/env bash
# PROTOTYPE: builds the tool and every sample from clean, captures outputs, renders report/report.html.
set -uo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
out=report/data; rm -rf "$out"; mkdir -p "$out"
dotnet build src/LeanVerify.Tool -v q -nologo > "$out/tool-build.txt" 2>&1
for s in Clamp.Passing Clamp.Failing Unsupported Phase2.Proven Phase2.Caught Finance.Proven Finance.Caught; do
  rm -rf samples/$s/obj samples/$s/bin
  start=$(date +%s.%N)
  dotnet build samples/$s -nologo > "$out/$s.log" 2>&1; rc=$?
  grep -E "leanverify|error LV" "$out/$s.log" | sort -u \
    | sed -E "s#$PWD/##g; s# \[[^]]*csproj\]##" > "$out/$s.build.txt"
  # Samples may fail with verification diagnostics, never for any other reason (LV9xxx means the verifier couldn't run).
  if { [ $rc -ne 0 ] && ! grep -qE "error LV[0-8]" "$out/$s.log"; } || grep -q "error LV9" "$out/$s.log"; then
    echo "run-demo: $s did not reach a verification result; see $out/$s.log" >&2
    exit 1
  fi
  rm -f "$out/$s.log"
  echo "$(echo "$(date +%s.%N) - $start" | bc)" > "$out/$s.seconds.txt"
  lean=samples/$s/obj/Debug/net10.0/leanverify/lean
  [ -f $lean/Generated.lean ] && cp $lean/Generated.lean "$out/$s.lean" && cp $lean/sourcemap.json "$out/$s.sourcemap.json" && cp $lean/lake.log "$out/$s.lake.log"
done
# Executability: the generated Lean defs vs the real .NET runtime on the same inputs.
lean=samples/Phase2.Caught/obj/Debug/net10.0/leanverify/lean
{ awk '/^theorem/{exit} {print}' $lean/Generated.lean; cat diffcheck/Eval.lean.in; } > $lean/Eval.lean
(cd $lean && lake env lean Eval.lean 2>/dev/null | grep -E "^Except") > "$out/eval-lean.txt"
dotnet run --project diffcheck 2>/dev/null | grep -v NETSDK > "$out/eval-dotnet.txt"
# Decimal model vs the real .NET runtime: random + edge-case operations, bit-for-bit.
(cd decimal && lake build difftest >/dev/null 2>&1 && (cd gen && dotnet run -c Release -- 500000 2026 2>/dev/null) > cases.txt \
  && .lake/build/bin/difftest cases.txt 3 | sort > "../$out/decimal-difftest.txt"; rm -f cases.txt)
grep -c "^theorem" src/LeanVerify.Tool/lean/LeanVerify/DecimalLemmas.lean > "$out/decimal-theorems.txt"
python3 report/make-report.py
