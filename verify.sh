#!/usr/bin/env bash
# Native replay. No mathlib or C++ proof checker is used here.
set -euo pipefail
export LC_ALL=C
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [[ $# != 1 && $# != 2 ]]; then
    echo "Usage: bash verify.sh /path/to/extracted-v1.0 [--serial] or bash verify.sh --test" >&2
    exit 2
fi
root=$1
if [[ $root != --test ]]; then root=$(cd "$root" && pwd); fi
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lean --version
lean -DwarningAsError=true -c "$tmp/replay.c" Replay.lean
leanc -O3 -march=native -o "$tmp/replay" "$tmp/replay.c"
reject() {
    local msg=$1
    shift
    if "$tmp/replay" "$@" > "$tmp/bad" 2>&1; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    grep -Fq "$msg" "$tmp/bad" || { cat "$tmp/bad" >&2; exit 1; }
}
reject 'short opcode at 0' < /dev/null
printf '\003\000' | reject 'bad split 3 at 0'
printf '\010\000' | reject 'bad split 8 at 0'
printf '\011\000\011\000' | reject 'bad split 9 at 2'
printf '\001\000' | reject 'invalid leaf at 0'
head -c 2048 /dev/zero | reject 'invalid leaf at 0'
printf '1 8\n2 5\n' > "$tmp/overlap"
reject 'overlapping or empty cut' "$tmp/overlap" < /dev/null
printf '0 2\n' > "$tmp/fake"
printf '\010\000' | reject 'bad split 8 at 0' "$tmp/fake"
printf '1 2\n' > "$tmp/missed"
printf '\011\000\010\000' | reject 'missed cut at 1' "$tmp/missed"
echo 'Passed 9 rejection tests.'
if [[ $root == --test ]]; then exit 0; fi
manifest="$PWD/CERTIFICATE.sha256"
(cd "$root" && sha256sum --quiet -c "$manifest")
parts=("$root"/certificate/m8.zst.part-???)
[[ ${#parts[@]} == 18 ]] || { echo 'Expected 18 parts' >&2; exit 1; }
expected='d044762b4f14124fe18fc38dc70c9ef3ee7612288071a5c65f6ce685374ee809'
cat "${parts[@]}" | zstd -qdc | sha256sum > "$tmp/digest"
grep -Fxq "$expected  -" "$tmp/digest"
echo "Verified 18 parts and expanded SHA-256 $expected"
case "${2:-}" in
    '') options=(ranges.txt) ;;
    --serial) options=() ;;
    *) exit 2 ;;
esac
cat "${parts[@]}" | zstd -qdc | "$tmp/replay" "${options[@]}" | tee "$tmp/result"
grep -Fxq 'VERIFIED 8:0 calls 44994648 leaves 39533018 min_gap 1 bytes 1304647912' "$tmp/result"

