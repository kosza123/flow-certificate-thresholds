#!/usr/bin/env bash
# Full check of the package: build, source scan, axiom reports, kernel replay, and the
# Challenge/Solution conventions (identical statements, line limits, `module` headers).
#
#   ./scripts/check.sh                          # with Lake (after `lake exe cache get`)
#   MATHLIB_DIR=/path/to/mathlib4 ./scripts/check.sh
#                                               # without Lake: compile each file with `lean`
#                                               # against a Mathlib checkout at the pinned
#                                               # commit that already has its compiled files
set -euo pipefail
cd "$(dirname "$0")/.."
LOG="$(mktemp -d)"
trap 'rm -rf "$LOG"' EXIT

MODULES="RitRoots RitCircuit RitNorm RitBesicovitch RitFree RitDensity RitMain RitReduction RitOrder
RitExamples RitBesicovitchProof RitNormBound RitSLP RitDensityOnly RitOrderNorm RitExamplesDensityOnly
RitPrimeDensity RitSmallConductor RitCharacterProduct RitDensityFromProgressions RitSamplingScale RitResidueClasses RitDyadicSquares RitSamplingProbability RitSamplerDensity RitSamplingCombined RitCRTCharacter"

# 1. sources: `module` header, at most 10,000 lines per file, Challenge within its limits
for f in *.lean; do
  if [ "$(head -n 1 "$f")" != "module" ]; then echo "FAIL: $f does not start with module"; exit 1; fi
  if [ "$(wc -l < "$f")" -gt 10000 ]; then echo "FAIL: $f has more than 10,000 lines"; exit 1; fi
done
if [ "$(wc -l < Challenge.lean)" -gt 1000 ] || [ "$(wc -c < Challenge.lean)" -gt 102400 ]; then
  echo "FAIL: Challenge.lean exceeds 1,000 lines or 100 KiB"; exit 1
fi

# 2. no placeholder, axiom declaration, unsafe code or native_decide outside the Challenge
if grep -n -w -E 'sorry|admit|native_decide|unsafe' Rit*.lean Solution.lean; then
  echo "FAIL: placeholder, unsafe or native_decide in the sources"; exit 1
fi
if grep -n -E '^[[:space:]]*(private |protected |noncomputable )*axiom ' Rit*.lean Solution.lean Challenge.lean; then
  echo "FAIL: axiom declaration in the sources"; exit 1
fi

# 3. the compared statements of Solution.lean are the Challenge statements, byte for byte
python3 - <<'PY'
import pathlib, re, sys
def statements(path):
    text = pathlib.Path(path).read_text(encoding="utf-8")
    body = text[text.index("namespace PalomarRit"):]
    # every theorem: from its `theorem` line up to `:= by`, together with the attributes and
    # `open ... in` lines and the docstring directly before it
    blocks = re.findall(r"((?:open [^\n]* in\n)?/--(?:.|\n)*?-/\ntheorem (?:.|\n)*?:= by)\n", body)
    return blocks
c, s = statements("Challenge.lean"), statements("Solution.lean")
if len(c) != 7 or c != s:
    print("FAIL: Challenge and Solution statements differ"); sys.exit(1)
print(f"statements: {len(c)} theorem statements identical in Challenge.lean and Solution.lean")
PY

# 4. build
if [ -n "${MATHLIB_DIR:-}" ]; then
  LP="$(cd "$MATHLIB_DIR" && lake env printenv LEAN_PATH)"
  BUILD="$LOG/build"; mkdir -p "$BUILD"
  for f in $MODULES Challenge Solution; do
    LEAN_PATH="$LP:$BUILD" lean --root=. -o "$BUILD/$f.olean" "$f.lean" > "$LOG/$f.log" 2>&1 \
      || { cat "$LOG/$f.log"; echo "FAIL: build of $f"; exit 1; }
  done
  run() { LEAN_PATH="$LP:$BUILD" "$@"; }
else
  lake build Rit Challenge Solution 2>&1 | tee "$LOG/build.log" | tail -3
  if grep -qE '^error|: error' "$LOG/build.log"; then echo "FAIL: build"; exit 1; fi
  run() { lake env "$@"; }
fi
echo "build: $(echo $MODULES | wc -w) proof modules, Challenge, Solution"

# 5. axiom reports: every report lists only propext, Classical.choice, Quot.sound
run lean RitAxioms.lean > "$LOG/axioms.log" 2>&1 || { cat "$LOG/axioms.log"; echo "FAIL: RitAxioms"; exit 1; }
REPORTS=$(grep -c "depends on axioms\|does not depend on any axioms" "$LOG/axioms.log" || true)
EXPECTED=$(grep -c '^#print axioms' RitAxioms.lean)
if [ "$REPORTS" != "$EXPECTED" ]; then cat "$LOG/axioms.log"; echo "FAIL: $REPORTS reports, expected $EXPECTED"; exit 1; fi
if grep "depends on axioms" "$LOG/axioms.log" | grep -vE "^'[^']+' depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$"; then
  echo "FAIL: unexpected axiom"; exit 1
fi

# 6. kernel replay of every proof module and of the Solution
N=0
for m in $MODULES Solution; do
  run leanchecker "$m" > "$LOG/checker.log" 2>&1 || { cat "$LOG/checker.log"; echo "FAIL: leanchecker $m"; exit 1; }
  N=$((N+1))
done

echo "OK: sources, statements, build, $REPORTS axiom reports, kernel replay of $N modules"
