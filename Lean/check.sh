#!/usr/bin/env bash
# Usage after dependencies are installed: lake env bash check.sh [main|wt|all]
set -euo pipefail
cd "$(dirname "$0")"
target="${1:-main}"
case "$target" in main|wt|all) ;; *) echo "choose main, wt or all"; exit 2;; esac
lean --version
base="$PWD"
build="$base/.check"
mkdir -p "$build/SidonAllN5a"
export LEAN_PATH="$build:${LEAN_PATH:-}"
cd lean
check() {
  local name
  for name in "$@"; do
    echo "checking $name.lean"
    lean -j2 -o "$build/$name.olean" "$name.lean"
  done
}
check Energy Short ShortTable Small Translate Limit
if [[ $target != wt ]]; then
  check SidonAllN5a/Defs SidonAllN5a/ElementarySidon SidonAllN5a/ScalarCore
  check SidonAllN5a/PolynomialCertificates SidonAllN5a/RenewalCore SidonAllN5a/Renewal SidonAllN5a/SidonMain
  check AlgebraLarge Decay AllCore Endgame AllN Residual Decay5 Diameter Example
fi
if [[ $target != main ]]; then
  check Basic RealData Parameters Stretch ScaledData Continuous Inverse Bounds
  check EnergyGamma LimitGamma Gamma M256 ClassicalWT FinalCert Applied WTAudit
fi
echo "PASS $target"
