#!/usr/bin/env bash
# Reproduce the exclusion from the full, expanded tree.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
case "${1:-}" in
    '') src=fold.cpp ;;
    --plain) src=check.cpp ;;
    *) echo "Usage: bash verify.sh [--plain]" >&2; exit 2 ;;
esac
for cmd in g++ zstd sha256sum; do command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }; done
tmp=$(mktemp -d)
trap 'rm -f "$tmp/check" "$tmp/error" "$tmp/stats"; rmdir "$tmp"' EXIT
sha256sum --quiet -c CERTIFICATE.sha256
parts=(certificate/m8.zst.part-???)
[[ ${#parts[@]} == 18 ]] || { echo "Expected exactly 18 parts" >&2; exit 1; }
g++ -std=c++17 -O3 -march=native "$src" -o "$tmp/check"
reject(){
    if printf '%b' "$1" | "$tmp/check" 2>"$tmp/error"; then exit 1; fi
    grep -q "^$2" "$tmp/error"
}
reject '' 'truncated proof'
reject '\003\000' 'invalid modulus'
reject '\010\000' 'invalid modulus'
reject '\011\000\011\000' 'invalid modulus'
reject '\001\000' 'truncated proof'
if head -c 2048 /dev/zero | "$tmp/check" 2>"$tmp/error"; then exit 1; fi
grep -q '^nonpositive gap' "$tmp/error"
echo 'Verified checksums and six negative tests. Reading the proof tree.'
cat "${parts[@]}" | zstd -qdc | "$tmp/check" | tee "$tmp/stats"
grep -Fxq 'VERIFIED 8:0 calls 44994648 leaves 39533018 min_gap 1' "$tmp/stats"
