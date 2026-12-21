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

# translation validation of the destroyer: a clean run, then mutated outputs
tvdump="$WORK/tv-dump"
mkdir -p "$tvdump"
if NIMONY_PASS_DUMP="$tvdump" "$NIMONY" c --nimcache:"$WORK/nc-owners" examples/tv/owners.nim > "$WORK/owners.log" 2>&1; then
  b=$(ls "$WORK"/nc-owners/*.build.nif | head -1)
  tvmain="${b%.build.nif}.s.nif"
  suffix=$(basename "${b%.build.nif}")
  if bin/profcheck --tv "$tvmain" "$tvdump"/*.destroyer.nif > "$WORK/tv.log" 2>&1; then
    echo "ok   destroyer and duplifier validated: $(tail -2 "$WORK/tv.log" | sed "s/^profcheck: //" | paste -sd ";" - | sed "s/;/; /")"
  else
    fail "destroyer validation of examples/tv/owners.nim:"
    cat "$WORK/tv.log"
  fi
  # tvmutant NAME PERL-SUBSTITUTION EXPECTED-MESSAGE
  tvmutant() {
    d="$WORK/tv-$1"
    mkdir -p "$d"
    cp "$tvdump/$suffix.duplifier.nif" "$d/"
    perl -0pe "$2" "$tvdump/$suffix.destroyer.nif" > "$d/$suffix.destroyer.nif"
    if cmp -s "$tvdump/$suffix.destroyer.nif" "$d/$suffix.destroyer.nif"; then
      fail "destroyer mutant $1 did not change the output"
    elif bin/profcheck --tv "$tvmain" "$d/$suffix.destroyer.nif" > "$d/log" 2>&1; then
      fail "destroyer mutant $1 was accepted"
    elif grep -q -- "$3" "$d/log"; then
      echo "ok   destroyer mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: //')"
    else
      fail "destroyer mutant $1 rejected for another reason:"
      cat "$d/log"
    fi
  }
  tvmutant leak 's/\(call =destroy\S* s\.\d+\)//' '`s` is not destroyed before it leaves the routine'
  tvmutant double 's/(\(call =destroy\S* b\.\d+\))/$1$1/' '`b` is destroyed twice'
  tvmutant branch 's/\(call =destroy\S* c\.\d+\)//' '`c` is not destroyed at the end of its scope'
  tvmutant early 's/(\(let\S* :`x\.0 )(.*?)(\(call =destroy\S* s\.\d+\))/$3$1$2/s' '`s` is used after its destroy'
  tvmutant hook 's/\(call =destroy\S* b\.(\d+)\)/(call =destroy.2.sysvq0asl b.$1)/' 'its type.s hook is'
  tvmutant erasure 's/"abc"/"abd"/' 'differs from the input'
  # dupmutant NAME PERL-SUBSTITUTION EXPECTED-MESSAGE: a mutated duplifier output
  dupmutant() {
    d="$WORK/dup-$1"
    mkdir -p "$d"
    cp "$tvdump/$suffix.eraiser.nif" "$tvdump/$suffix.destroyer.nif" "$d/"
    perl -0pe "$2" "$tvdump/$suffix.duplifier.nif" > "$d/$suffix.duplifier.nif"
    if cmp -s "$tvdump/$suffix.duplifier.nif" "$d/$suffix.duplifier.nif"; then
      fail "duplifier mutant $1 did not change the output"
    elif bin/profcheck --tv "$tvmain" "$d/$suffix.destroyer.nif" > "$d/log" 2>&1; then
      fail "duplifier mutant $1 was accepted"
    elif grep -q -- "$3" "$d/log"; then
      echo "ok   duplifier mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: //')"
    else
      fail "duplifier mutant $1 rejected for another reason:"
      cat "$d/log"
    fi
  }
  dupmutant erasure 's/"abc"/"abd"/' 'not the input with hook calls'
  dupmutant early 's/(\(cursor\S* :`tmp\.0 [^\n]*(`x\.\d+)\)\n)(\s*\(call\S* =wasMoved\S*\s*\(haddr\S* \2\S*\)\))/$3\n$1/' 'is read after its `=wasMoved`'
  dupmutant nodup 's/\(call\S* =dup\S* (a\.1)\)/$1/' '`a.1` is moved into `b` but not emptied'
  dupmutant nowasmoved 's/\(call\S* =wasMoved\S*\s*\(haddr a\.0\)\)//' '`a.0` is moved into `b` but not emptied'
  dupmutant swapped 's/(a\.0\S* )`tmp\.0/$1`tmp.X/; s/(b\.0\S* )`tmp\.1/$1`tmp.0/; s/`tmp\.X/`tmp.1/' 'not the input with hook calls'
else
  fail "examples/tv/owners.nim does not compile"
fi

if [ $fails -ne 0 ]; then
  echo "$fails test(s) failed"
  exit 1
fi
echo "all tests passed"
