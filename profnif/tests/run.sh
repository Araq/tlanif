#!/bin/sh
# profnif's end-to-end tests: every example must be proved by `profnif` and
# its certificate accepted by `profcheck`; every mutant must be left
# undecided; a tampered certificate must be rejected.
#
#   tests/run.sh          (after ./build.sh)
set -u
cd "$(dirname "$0")/.."
NIMONY=${NIMONY:-../../nimony/bin/nimony}
WORK=${WORK:-${TMPDIR:-/tmp}/profnif-tests}
rm -rf "$WORK"
mkdir -p "$WORK"
fails=0

fail() {
  echo "FAIL: $*"
  fails=$((fails + 1))
}

# compile FILE: prints the module's `.s.nif`, or nothing
compile() {
  nc="$WORK/nc-$(basename "$1" .nim)"
  if "$NIMONY" c --nimcache:"$nc" "$1" > "$nc.log" 2>&1; then
    b=$(ls "$nc"/*.build.nif | head -1)
    echo "${b%.build.nif}.s.nif"
  fi
}

# check proved|undecided FILE
check() {
  snif=$(compile "$2")
  if [ -z "$snif" ]; then
    fail "$2 does not compile"
    return
  fi
  out="$WORK/$(basename "$2" .nim)"
  bin/profnif --out:"$out" "$snif" > "$out.profnif.log" 2>&1
  e=$?
  bin/profcheck "$snif" "$out.cert.nif" > "$out.profcheck.log" 2>&1
  c=$?
  if [ "$1" = proved ]; then
    if [ $e -ne 0 ] || [ $c -ne 0 ]; then
      fail "$2 not proved:"
      cat "$out.profnif.log" "$out.profcheck.log"
    else
      echo "ok   $2: $(tail -1 "$out.profcheck.log")"
    fi
  elif [ $e -eq 0 ] || [ $c -eq 0 ]; then
    fail "$2 (a mutant) was proved"
  else
    echo "ok   $2 undecided: $(grep -m1 Error "$out.profnif.log")"
  fi
}

# mutate NAME SED-SCRIPT: a copy of examples/isort.nim with one bug
mutate() {
  sed "$2" examples/isort.nim > "$WORK/isort_$1.nim"
  if cmp -s examples/isort.nim "$WORK/isort_$1.nim"; then
    fail "mutant $1 did not change the source"
  else
    check undecided "$WORK/isort_$1.nim"
  fi
}

check proved examples/isort.nim
check proved examples/isort_swap.nim

mutate noleranges 's/ leRanges(s, 0, j, j+1, i+1) and$//'
mutate badbound 's/while i < s.len:/while i <= s.len:/'
mutate badensures 's/perm(s, old(s)).} =/perm(s, old(s)) and s.len > 0.} =/'
mutate descending 's/s\[j-1\] > s\[j\]:/s[j-1] < s[j]:/'
mutate brokenswap 's/s\[j-1\] = s\[j\]/s[j-1] = tmp/'

# certificates that must be rejected
snif=$(ls "$WORK"/nc-isort/*.build.nif | head -1)
snif="${snif%.build.nif}.s.nif"
cert="$WORK/isort.cert.nif"
sed 's/(coef 1 /(coef 2 /' "$cert" > "$WORK/tampered.cert.nif"
if bin/profcheck "$snif" "$WORK/tampered.cert.nif" > "$WORK/tampered.log" 2>&1; then
  fail "a tampered certificate was accepted"
else
  echo "ok   tampered certificate: $(grep -m1 rejected "$WORK/tampered.log")"
fi
awk '/^ \(proof :vc\.3$/ {skip = 1} skip && /^ \)$/ {skip = 0; next} !skip' "$cert" > "$WORK/missing.cert.nif"
if bin/profcheck "$snif" "$WORK/missing.cert.nif" > "$WORK/missing.log" 2>&1; then
  fail "a certificate missing a proof was accepted"
else
  echo "ok   missing proof: $(grep -m1 Error "$WORK/missing.log")"
fi

if [ $fails -ne 0 ]; then
  echo "$fails test(s) failed"
  exit 1
fi
echo "all tests passed"
