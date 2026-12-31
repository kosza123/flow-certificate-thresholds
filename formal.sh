#!/usr/bin/env bash
# Run after "lake exe cache get". Build only local modules, in a fresh directory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
lean --version
for module in Cover20160 Fiber Weight Folding Orbits Root Link Minimum Density Candidates Bytes Reduction M8Lean
do
  echo "Checking $module.lean"
  lean -j1 -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean" | tee -a "$tmp/proofs.log"
done
test "$(grep -c 'depends on axioms' "$tmp/proofs.log")" -eq 32
sed -n 's/^.*depends on axioms: \[\(.*\)\]$/\1/p' "$tmp/proofs.log" | tr ',' '\n' | sed 's/^ *//' | sort -u > "$tmp/used"
printf '%s\n' Classical.choice Quot.sound propext | sort > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/used"
echo 'Verified the formal modules and audited 32 axiom lists.'
