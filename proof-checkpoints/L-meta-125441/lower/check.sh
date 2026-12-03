#!/usr/bin/env bash
# Rebuild the L-meta-125441 lower bound (10 + #NOT <= size) from this folder.
# Run from a pequalnp-proofs checkout with the pinned Mathlib cache: proof-checkpoints/L-meta-125441/lower/check.sh
# deps/ holds the L-meta-123881 modules it builds on, compiled first in deps/ORDER.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="${PNP_ROOT:-$(cd "$here/../../.." && pwd)}"
out="${OLEAN_DIR:-$here/olean}"
mkdir -p "$out"
cd "$root/lean"
lake env bash -c '
  set -eu
  export LEAN_PATH="$LEAN_PATH:$3"
  for m in $(cat "$1/deps/ORDER"); do lean -j 1 --root="$1/deps" -o "$3/$m.olean" "$1/deps/$m.lean"; done
  for m in Lower125441 Ten125441 Bounds125441; do lean -j 1 --root="$1" -o "$3/$m.olean" "$1/$m.lean"; done
  lean -j 1 "$1/Audit125441.lean"
' bash "$here" unused "$out"
