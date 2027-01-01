#!/bin/bash
# Usage: tests/run.sh path/to/agenc
# good/ must prove, build and exit 0. bad/ must fail with the code on line 1.
export AGENC=$1; cd "$(dirname "$0")"; export T=$(mktemp -d)
one() {
  n=$(basename "$1" .agc)
  if [[ $1 == good/* ]]; then
    "$AGENC" build "$1" -o "$T/$n" -lz >"$T/$n.log" 2>&1 && "$T/$n" >/dev/null && echo "ok   $1" || { echo "FAIL $1"; cat "$T/$n.log"; exit 1; }
  else
    want=$(head -1 "$1" | tr -dc 'A-Z0-9')
    "$AGENC" check "$1" >"$T/$n.log" 2>&1; rc=$?
    if [[ $rc == 1 ]] && grep -q "error $want:" "$T/$n.log"; then echo "ok   $1"; else echo "FAIL $1 (wanted $want, exit $rc)"; cat "$T/$n.log"; exit 1; fi
  fi
}
export -f one
printf '%s\n' good/*.agc bad/*.agc | xargs -P4 -I{} bash -c 'one {}'; rc=$?
want=$("$AGENC" check ../examples/bank_broken.agc 2>&1 | grep -c 'error AG207'); "$AGENC" check ../examples/bank.agc 2>/dev/null && [[ $want -ge 1 ]] && echo 'ok   examples' || { echo 'FAIL examples'; rc=1; }
rm -rf "$T"; exit $rc
