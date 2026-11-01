#!/usr/bin/env bash
# Regression checks for the tool's soundness fixes. Needs Lean (elan) and a built tool.
# Usage: regressions/check.sh [--no-build]
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
[ "${1:-}" = "--no-build" ] || dotnet build src/LeanVerify.Tool -v q -nologo >/dev/null || { echo "tool build failed"; exit 2; }
tool=src/LeanVerify.Tool/bin/Debug/net10.0/leanverify.dll
refs=$(ls -d "$HOME"/.local/share/dotnetup/dotnet/packs/Microsoft.NETCore.App.Ref/10.*/ref/net10.0 | tail -1)
out=$(mktemp -d "${XDG_CACHE_HOME:-$HOME/.cache}/lv-regressions.XXXXXX"); trap 'rm -rf "$out"' EXIT
hunt=$(dotnet $tool --hunt regressions/cases --refs "$refs" --spec regressions/spec/Invariants.cs --out "$out/hunt" 2>&1)
dotnet $tool --scan regressions/cases --refs "$refs" --out "$out/scan.json" >/dev/null 2>&1
fails=0
ok()  { echo "ok    $1"; }
bad() { echo "FAIL  $1"; fails=$((fails+1)); }
line() { grep -n "public static [^=]* $1(" regressions/cases/Cases.cs | cut -d: -f1; }
# The obligation may be reported on the line after the signature (multi-line bodies).
reported() { local l; l=$(line "$1"); grep -E "Cases\.cs\(($l|$((l+1)))[,)]" <<<"$hunt" | grep -q "$2"; }
alarm()   { reported "$1" "$2" && ok "$1 reports $2" || bad "$1 should report $2"; }
clean()   { reported "$1" "LV0" && bad "$1 should have no alarm" || ok "$1 has no alarm"; }
blocked() { jq -e --arg m "$1" '.methods[] | select(.method | test($m)) | select(.blocker != null)' "$out/scan.json" >/dev/null 2>&1 \
              && ok "$1 is rejected as unsupported" || bad "$1 should be rejected as unsupported"; }
setting() { local r; r=$(dotnet $tool --scan "regressions/config/$1" --refs "$refs" --out "$out/c.json" ${3:-} 2>&1 | grep -E "checked arithmetic|LV9005" | head -1)
            grep -q "$2" <<<"$r" && ok "config/$1 ${3:-}: $2" || bad "config/$1 ${3:-}: wanted '$2', got '$r'"; }

# Argument evaluation order and binding
for m in NamedMathMin NamedDecimalMin NamedCall NamedCtor NamedRecord; do alarm "$m" LV0006; done
clean NamedRecordBindsByName
# Record equality
blocked ReferenceFieldEquality
# Invariants on positional records
alarm MakeBadPos LV0008; alarm WithBadPos LV0008; clean MakeGoodPos
# Documented exceptions
alarm MentionedNotDocumented LV0006; alarm ReallyDocumented LV0010
# Rounding modes
blocked BadRoundingMode
# Narrow Math.Abs
alarm AbsShort LV0006; alarm AbsSbyte LV0006; clean AbsShortGuarded; clean AbsSbyteGuarded
grep -q LV0003 <<<"$hunt" && bad "translator bug (LV0003) reported" || ok "no translator bugs"
clean KeywordField
# Overflow-checking setting
setting override "checked arithmetic off"
setting commented "checked arithmetic off"
setting chain/child "checked arithmetic off"
setting conditional "LV9005"
setting conditional "checked arithmetic ON" "--checked true"
# A verifier that can't run must fail the build
if dotnet build samples/Clamp.Passing -nologo -v q -p:LeanVerifyToolDll=/nonexistent/leanverify.dll >"$out/b.log" 2>&1
then bad "build should fail when the verifier can't run"; else ok "build fails when the verifier can't run"; fi

echo; [ "$fails" = 0 ] && echo "all checks passed" || { echo "$fails check(s) failed"; [ -n "${VERBOSE:-}" ] && echo "$hunt"; exit 1; }
