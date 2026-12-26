#!/bin/sh
# profnif's end-to-end tests: every example must be proved by `profnif` and
# its certificate accepted by `profcheck`; every mutant must be left
# undecided; a tampered certificate must be rejected.
#
#   tests/run.sh          (after ./build.sh)
set -u
cd "$(dirname "$0")/.."
NIMONY=${NIMONY:-../../nimony/bin/nimony}
# its own variable: a WORK exported for tvsuite.sh must not get wiped here
WORK=${TESTWORK:-${TMPDIR:-/tmp}/profnif-tests}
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

# M4, the bridge: isort's contract and loop invariants proven on its Leng
# code, from the same build; a mutant must fail there too
# lengof NAME: the Leng module of `$WORK/nc-NAME`
lengof() {
  b=$(ls "$WORK/nc-$1"/*.build.nif | head -1)
  m=$(basename "${b%.build.nif}")
  echo "$WORK/nc-$1/c/$m/$m.c.nif"
}
lgfile=$(lengof isort)
if bin/profnif "$lgfile" --out:"$WORK/isl" > "$WORK/isl.log" 2>&1 &&
    grep -q "^profnif: leng: .*isort\.1\." "$WORK/isl.log" &&
    bin/profcheck "$lgfile" "$WORK/isl.cert.nif" > "$WORK/islc.log" 2>&1; then
  echo "ok   leng isort: $(grep "obligations proved" "$WORK/isl.log" | sed "s/^profnif: //"), checked"
else
  fail "leng proof of examples/isort.nim:"
  cat "$WORK/isl.log" "$WORK/islc.log"
fi
if bin/profnif "$(lengof isort_brokenswap)" --out:"$WORK/isl-brokenswap" > "$WORK/isl-brokenswap.log" 2>&1; then
  fail "leng mutant brokenswap of isort was proven"
elif grep -q "the loop invariant is preserved" "$WORK/isl-brokenswap.log"; then
  echo "ok   leng isort mutant brokenswap: $(grep -m1 "the loop invariant is preserved" "$WORK/isl-brokenswap.log" | sed 's/.*Error: //')"
else
  fail "leng mutant brokenswap of isort rejected for another reason:"
  cat "$WORK/isl-brokenswap.log"
fi

# translation validation of the destroyer: a clean run, then mutated outputs
tvdump="$WORK/tv-dump"
mkdir -p "$tvdump"
if NIMONY_PASS_DUMP="$tvdump" "$NIMONY" c --nimcache:"$WORK/nc-owners" examples/tv/owners.nim > "$WORK/owners.log" 2>&1; then
  b=$(ls "$WORK"/nc-owners/*.build.nif | head -1)
  tvmain="${b%.build.nif}.s.nif"
  suffix=$(basename "${b%.build.nif}")
  if bin/profcheck --tv "$tvmain" "$tvdump"/*.destroyer.nif > "$WORK/tv.log" 2>&1; then
    echo "ok   destroyer, duplifier, eraiser and cps validated: $(tail -4 "$WORK/tv.log" | sed "s/^profcheck: //" | paste -sd ";" - | sed "s/;/; /g")"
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
  # a loop is deleted only when it does nothing but run hooks that do nothing
  dupmutant hookloop 's/\(loop\@8,1\s*(\((?:[^()]++|(?1))*\))\)/index($1, "=destroy_Aref") >= 0 && !$done++ ? "." : $&/ge' 'has a destructor'
  dupmutant userloop 's/\(loop\@8,1\s*(\((?:[^()]++|(?1))*\))\)/!$done++ ? "." : $&/ge' 'not the input with hook calls'
  dupmutant swapped 's/(a\.0\S* )`tmp\.0/$1`tmp.X/; s/(b\.0\S* )`tmp\.1/$1`tmp.0/; s/`tmp\.X/`tmp.1/' 'not the input with hook calls'
else
  fail "examples/tv/owners.nim does not compile"
fi

# translation validation of the eraiser: a clean run, then mutated outputs
erdump="$WORK/er-dump"
mkdir -p "$erdump"
if NIMONY_PASS_DUMP="$erdump" "$NIMONY" c --nimcache:"$WORK/nc-raises" examples/tv/raises.nim > "$WORK/raises.log" 2>&1; then
  b=$(ls "$WORK"/nc-raises/*.build.nif | head -1)
  ermain="${b%.build.nif}.s.nif"
  ersuffix=$(basename "${b%.build.nif}")
  if bin/profcheck --tv "$ermain" "$erdump"/*.destroyer.nif > "$WORK/er.log" 2>&1; then
    echo "ok   eraiser validated: $(grep "^profcheck: eraiser: " "$WORK/er.log" | sed "s/^profcheck: eraiser: //")"
  else
    fail "eraiser validation of examples/tv/raises.nim:"
    cat "$WORK/er.log"
  fi
  # ermutant NAME PERL-SUBSTITUTION EXPECTED-MESSAGE: a mutated eraiser output
  ermutant() {
    d="$WORK/er-$1"
    mkdir -p "$d"
    cp "$erdump/$ersuffix.lambdalift.nif" "$erdump/$ersuffix.duplifier.nif" \
       "$erdump/$ersuffix.destroyer.nif" "$d/"
    perl -0pe "$2" "$erdump/$ersuffix.eraiser.nif" > "$d/$ersuffix.eraiser.nif"
    if cmp -s "$erdump/$ersuffix.eraiser.nif" "$d/$ersuffix.eraiser.nif"; then
      fail "eraiser mutant $1 did not change the output"
    elif bin/profcheck --tv "$ermain" "$d/$ersuffix.destroyer.nif" > "$d/log" 2>&1; then
      fail "eraiser mutant $1 was accepted"
    elif grep -q -- "$3" "$d/log"; then
      echo "ok   eraiser mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: eraiser: //')"
    else
      fail "eraiser mutant $1 rejected for another reason:"
      cat "$d/log"
    fi
  }
  ermutant nocheck 's/\(ite\S*\s*\(tupat a\.0 0\)\s*\(stmts\s*\(asgn\s*\(tupat result\.1 0\)\s*\(tupat a\.0 0\)\)\s*\(ret result\.1\)\)\.\)//' 'is not followed by its check'
  ermutant wrongcode 's/(\(tupat result\.1 0\)\s*)\(tupat a\.0 0\)/$1Success.0.sysvq0asl/' 'does not leave the routine with its code'
  ermutant noinit 's/\(asgn\S*\s*\(tupat result\.1 0\)Success\.0\.sysvq0asl\)//' 'does not follow `result`.s declaration'
  ermutant noproject 's/\(tupat~2 a\.0 1\)/a.0/' 'not the input with its exceptions lowered'
  ermutant nobind 's/\(asgn e\.0\s*\(tupat `canRaise\.2 0\)\)//' 'is not handed to the `except`'
  ermutant tohandler 's/\(jmp `exlab\.0\)/(jmp `exend.1)/' 'does not go to the `except` that catches it'
  ermutant nofin 's/(\(tupat result\.3 1\)1\S*\))\s*\(always.*?\n(\s*\(ret result\.3\)\))/$1\n$2/s' 'a `finally` body is missing'
  ermutant nosave 's/\(asgn exc\.0\.sysvq0asl\s*\(nil\)\)//' 'the error in flight is not saved'
  ermutant finbody 's/"cleanup"/"cleanuq"/' 'not the input with its exceptions lowered'
  ermutant hoisted 's/(\(ite\n\s*\(lt\S*\n\s*\(i\S* 64\)10\@.*?\)\.\@B\)\n)(\s*\(var\S* :`canRaise\.0.*?)(\n\s*\(asgn\S*\n\s*\(tupat result\.3 1\)\n\s*\(tupat\S* `canRaise\.0 1\))/$2\n$1$3/s' 'does not belong to the statement after it'
else
  fail "examples/tv/raises.nim does not compile"
fi

# translation validation of the cps pass: a clean run, then mutated outputs
cpdump="$WORK/cp-dump"
mkdir -p "$cpdump"
if NIMONY_PASS_DUMP="$cpdump" "$NIMONY" c --nimcache:"$WORK/nc-passive" examples/tv/passive.nim > "$WORK/passive.log" 2>&1; then
  b=$(ls "$WORK"/nc-passive/*.build.nif | head -1)
  cpmain="${b%.build.nif}.s.nif"
  cpsuffix=$(basename "${b%.build.nif}")
  if bin/profcheck --tv "$cpmain" "$cpdump"/*.destroyer.nif > "$WORK/cp.log" 2>&1 &&
      grep -q "^profcheck: cps: .* 6 coroutines" "$WORK/cp.log"; then
    echo "ok   cps validated: $(grep "^profcheck: cps: " "$WORK/cp.log" | sed "s/^profcheck: cps: //")"
  else
    fail "cps validation of examples/tv/passive.nim:"
    cat "$WORK/cp.log"
  fi
  # cpmutant NAME PERL-SUBSTITUTION EXPECTED-MESSAGE: a mutated cps output
  cpmutant() {
    d="$WORK/cp-$1"
    mkdir -p "$d"
    cp "$cpdump/$cpsuffix.lambdalift.nif" "$cpdump/$cpsuffix.eraiser.nif" \
       "$cpdump/$cpsuffix.duplifier.nif" "$cpdump/$cpsuffix.destroyer.nif" "$d/"
    perl -0pe "$2" "$cpdump/$cpsuffix.cps.nif" > "$d/$cpsuffix.cps.nif"
    if cmp -s "$cpdump/$cpsuffix.cps.nif" "$d/$cpsuffix.cps.nif"; then
      fail "cps mutant $1 did not change the output"
    elif bin/profcheck --tv "$cpmain" "$d/$cpsuffix.destroyer.nif" > "$d/log" 2>&1; then
      fail "cps mutant $1 was accepted"
    elif grep -q -- "$3" "$d/log"; then
      echo "ok   cps mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: cps: //')"
    else
      fail "cps mutant $1 rejected for another reason:"
      cat "$d/log"
    fi
  }
  cpmutant tostate 's/\)main`s5\.0\.\)\)/)main`s7.0.))/' 'does not do what the input does'
  cpmutant skiploop 's/\(call main`s1\.0\. `this\.0\)\)\)\)/(call main`s3.0. `this.0))))/' 'does not do what the input does'
  cpmutant cond 's/\(lt(\S*\s*\(i\S* 64\)4\S*\s*\(dot\S*\s*\(deref `this\.0\)a`f\.5\.\)\))/(le$1/' 'does not do what the input does'
  cpmutant slot 's/(\(addr\S*\s*\(dot\S*\s*\(deref `this\.0\))a`f\.5\./$1total`f.3./' 'does not do what the input does'
  cpmutant noparam 's/\(kv n`f\.2\. n\.0\)//' 'is not copied into the frame'
  cpmutant nocaller 's/(\(kv n`f\.2\. n\.0\)\s*)\(kv caller\.0 `caller\.0 1\)/$1/' 'does not keep its result slot and caller'
  cpmutant noexit 's/\(call\S* deallocFrame\.0\.sysvq0asl\s*\(cast\s*\(ptr CoroutineBase\.0\.sysvq0asl\)`this\.0\)\)(\s*\(ret\S* `tmpCaller\.2\))/$1/' 'does not do what the input does'
  cpmutant nodrive 's/\(call\S* complete\.0\.sysvq0asl `contVar\.0\)//' 'is not run to completion'
  cpmutant frame 's/\(sizeof(\S*) main`coro\.0\.\)/(sizeof$1 io`coro.0.)/' 'does not allocate the frame'
  cpmutant delaystate 's/\)waiter`s1\.0\.\)\)/)waiter`s2.0.))/' 'does not do what the input does'
  cpmutant suspendstate 's/\)waiter`s2\.0\.\)\)/)waiter`s1.0.))/' 'does not do what the input does'
  cpmutant nopark 's/(\(kv fn\.0\S*\s*\(nil\S*\)\)\s*\(kv env\.0\S*\s*)\(cast\S*\s*\(ptr\S* CoroutineBase\.0\.sysvq0asl\)`this\.0\)/$1(nil)/' 'does not park'
  cpmutant yieldstate 's/\)upto`s5\.0\.\)\)/)upto`s6.0.))/' 'does not do what the input does'
  cpmutant switchstate 's/\)sumUp`s2\.0\.\)\)/)sumUp`s4.0.))/' 'does not do what the input does'
  cpmutant finished 's/\(call(\S*) iterFinished\.0\.sysvq0asl/(call$1 iterNext.0.sysvq0asl/' 'does not stop when it finished'
  cpmutant next 's/\(call(\S*) iterNext\.0\.sysvq0asl/(call$1 iterFinished.0.sysvq0asl/' 'does not stop when it finished'
  cpmutant cancelled 's/(\(call\S* iterCancelled\.0\.sysvq0asl)\s*\(cast\S*\s*\(ptr\S* CoroutineBase\.0\.sysvq0asl\)`this\.0\)/$1/' 'does not do what the input does'
  cpmutant iterarg 's/(upto`init\.0\.\s*\(dot\S*\s*\(deref `this\.0\))n`f\.12\./$1i`f.10./' 'does not set up its passive iterator'
  cpmutant total 's/(\(deref `this\.0\)total`f\.3\.\))0\)/${1}1)/' 'does not do what the input does'
else
  fail "examples/tv/passive.nim does not compile"
fi

# lgmutant NAME PERL-SUBSTITUTION EXPECTED-MESSAGE [S-SUBSTITUTION]: a mutated
# Leng module, next to the Leng of the modules it calls and below its
# `.s.nif`, which the optional fourth argument mutates instead; the module
# is `$lgfile`, compiled into `$lgnc`
lgmutant() {
  d="$WORK/lg-$1"
  rm -rf "$d"
  mkdir -p "$d/c"
  cp -R "$lgnc/c/$lgsuffix" "$d/c/"
  perl -0pe "$2" "$lgfile" > "$d/c/$lgsuffix/$lgsuffix.c.nif"
  perl -0pe "${4:-}" "$lgnc/$lgsuffix.s.nif" > "$d/$lgsuffix.s.nif"
  if cmp -s "$lgfile" "$d/c/$lgsuffix/$lgsuffix.c.nif" &&
      cmp -s "$lgnc/$lgsuffix.s.nif" "$d/$lgsuffix.s.nif"; then
    fail "leng mutant $1 did not change the module"
  elif bin/profnif "$d/c/$lgsuffix/$lgsuffix.c.nif" --out:"$d/out" > "$d/log" 2>&1; then
    fail "leng mutant $1 was proven"
  elif grep -q -- "$3" "$d/log"; then
    echo "ok   leng mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: //')"
  else
    fail "leng mutant $1 rejected for another reason:"
    cat "$d/log"
  fi
}

# M4: the Leng instances of `seq[int]`'s primitives over the heap
if "$NIMONY" c --nimcache:"$WORK/nc-seqs" examples/leng/seqs.nim > "$WORK/seqs.log" 2>&1; then
  lgnc="$WORK/nc-seqs"
  b=$(ls "$WORK"/nc-seqs/*.build.nif | head -1)
  lgsuffix=$(basename "${b%.build.nif}")
  lgfile="$WORK/nc-seqs/c/$lgsuffix/$lgsuffix.c.nif"
  if bin/profnif "$lgfile" --out:"$WORK/lg" > "$WORK/lg.log" 2>&1 &&
      grep -q "^profnif: leng: 9 routines" "$WORK/lg.log" &&
      bin/profcheck "$lgfile" "$WORK/lg.cert.nif" > "$WORK/lgc.log" 2>&1; then
    echo "ok   leng: $(grep "obligations proved" "$WORK/lg.log" | sed "s/^profnif: //"), checked"
  else
    fail "leng proofs of examples/leng/seqs.nim:"
    cat "$WORK/lg.log" "$WORK/lgc.log"
  fi
  lgmutant lenfield 's/(\(asgn\S* result\.\d+\s*\(dot\S* s\.\d+\S*) len\.0 0\)/$1 data.0 0)/' 'the contract of `len` holds'
  lgmutant uninit 's/\(asgn\S* (result\.\d+)\s*\(dot\S* s\.\d+\S* len\.0 0\)\)//' 'reads a local before it is written'
  lgmutant wrongval 's/(data\.0 0\)i\.\d+\S*\))elem\.(\d+)/${1}i.2/' 'the contract of `\[\]=` holds'
  lgmutant wrongidx 's/(data\.0 0\))i\.(\d+)(\S*\)elem\.)/${1}elem.3$3/' 'the element written is within its array'
  lgmutant wrongaddr 's/(\(haddr\S*\s*\(deref s\.\d+\)\)\)data\.0 0\))i\.\d+/${1}0/' 'the contract of `\[\]` holds'
  # `add` that writes the element but not the length leaves a valid seq
  # equal to the old one: allowed only after reporting out of memory
  lgmutant noinc 's/(\(deref\S* `desugar\.0\))1\)/${1}0)/' 'the contract of `add` holds'
  # a failure that is not reported: a seq may keep what it had, or come out
  # empty, only after the out-of-memory handler ran
  lgmutant silentadd 's/(:add\.0\.I\w+\..*?)\(call\S* oomHandler\.0\.sysvq0asl[^)]*\)/$1/s' 'the contract of `add` holds'
  lgmutant silentat 's/(:\\40\.0\.Icox7x61\..*?)\(call\S* oomHandler\.0\.sysvq0asl[^)]*\)/$1/s' 'the contract of `@` holds'
  lgmutant overinc 's/(\(deref\S* `desugar\.0\))1\)/${1}2)/' 'the seq.s length is at most the number of its elements'
  lgmutant nodata 's/\(asgn\S*\s*\(dot\S*\s*\(deref\S* s\.\d+\S*\)data\.0 0\)p`h\.\d+\S*\)//' 'owns the memory it writes'
  lgmutant fullcap 's/\(lt (`x\.\d+)~B/(lt (add (i 64) $1 8)/' 'the write is within the block'
  lgmutant elemidx 's/(data\.0 0\))L\.0(\S*\)elem\.)/${1}elem.2$2/' 'the element written is within its array'
  lgmutant appendval 's/(data\.0 0\)L\.0\S*\))elem\.2/${1}L.0/' 'the contract of `add` holds'
  lgmutant nodealloc 's/(:=destroy\..*?)\(call\S* dealloc\.1\.sysvq0asl\s*\(conv\S*\s*\(ptr\S*\s*\(void\)\)\s*\(conv\s*\(ptr\S*\s*\(void\)\)\s*\(dot s\.\d+\S* data\.0 0\)\)\)\)/$1/s' 'frees all the memory it owns'
  # `@` fills its buffer in a loop: a wrong value, a read past the array, one
  # element too many, a stride the invariant does not cover
  lgmutant constval 's/\(at\@2 a\.\d+.*?0\@[^)]*\)\)\)\)\)/7/s' 'the contract of `@` holds'
  lgmutant shifted 's/(\(at\@2 a\.\d+.*?\(i 64\))0\@/${1}1\@/s' 'the index is within the array'
  lgmutant bound 's/(\(lt (i\.\d+)~2.*?\(i 64\))2\@(.*?\(lt \2~2.*?\(i 64\))2\@/${1}3\@${3}3\@/s' 'the index is within the array'
  lgmutant stride 's/(\(at\@2 a\.\d+.*?i\.\d+\@4 )1\)\)\)/${1}2)))/s' 'counting up by one'
  # the user's routines, under no contract: what they give another module,
  # what they free
  lgmutant ownedarg 's/(:fill\..*?\(call\S* write\.2\.syn1lfpjv stdout\.0\.syn1lfpjv[^\s)]*) `x\.\d+[^\s)]*/$1 (dot a.1 data.0 0)/s' 'given only scalars, constants and globals'
  lgmutant userleak 's/(:fill\..*?)dealloc\.1\.sysvq0asl/${1}allocatedSize.0.sysvq0asl/s' 'frees all the memory it owns'
else
  fail "examples/leng/seqs.nim does not compile"
fi

# M4: the user's routines, whole: the hooks nimony inlines into them, and the
# helpers they reach through their contracts
if "$NIMONY" c --nimcache:"$WORK/nc-hooks" examples/leng/hooks.nim > "$WORK/hooks.log" 2>&1; then
  lgnc="$WORK/nc-hooks"
  b=$(ls "$lgnc"/*.build.nif | head -1)
  lgsuffix=$(basename "${b%.build.nif}")
  lgfile="$lgnc/c/$lgsuffix/$lgsuffix.c.nif"
  if bin/profnif "$lgfile" --out:"$WORK/hk" > "$WORK/hk.log" 2>&1 &&
      grep -q "^profnif: leng: 9 routines" "$WORK/hk.log" &&
      bin/profcheck "$lgfile" "$WORK/hk.cert.nif" > "$WORK/hkc.log" 2>&1; then
    echo "ok   leng hooks: $(grep "obligations proved" "$WORK/hk.log" | sed "s/^profnif: //"), checked"
  else
    fail "leng proofs of examples/leng/hooks.nim:"
    cat "$WORK/hk.log" "$WORK/hkc.log"
  fi
  # `setLen` without its capacity check writes past the block; `resize`
  # claiming success when `realloc` failed breaks the summary its callers use
  lgmutant setlencap 's/(:grown\..*?)\(lt[^\s)]* `x`h\.\d+[^\s)]* newSize`h\.\d+[^\s)]*\)/${1}(false)/s' 'the write is within the block'
  lgmutant silentresize 's/(:resize\..*?)\(call\S* oomHandler\.0\.sysvq0asl[^)]*\)/$1/s' 'the contract of `resize` holds'
  lgmutant resizelie 's/(:resize\..*?oomHandler.*?\(asgn\S* result\.\d+\s*\()false/${1}true/s' 'the contract of `resize` holds'
else
  fail "examples/leng/hooks.nim does not compile"
fi

# M4: user routines that take or return seqs, borrowed, `var`, `sink`
if "$NIMONY" c --nimcache:"$WORK/nc-params" examples/leng/params.nim > "$WORK/params.log" 2>&1; then
  lgnc="$WORK/nc-params"
  b=$(ls "$lgnc"/*.build.nif | head -1)
  lgsuffix=$(basename "${b%.build.nif}")
  lgfile="$lgnc/c/$lgsuffix/$lgsuffix.c.nif"
  if bin/profnif "$lgfile" --out:"$WORK/pm" > "$WORK/pm.log" 2>&1 &&
      grep -q "^profnif: leng: 10 routines" "$WORK/pm.log" &&
      bin/profcheck "$lgfile" "$WORK/pm.cert.nif" > "$WORK/pmc.log" 2>&1; then
    echo "ok   leng params: $(grep "obligations proved" "$WORK/pm.log" | sed "s/^profnif: //"), checked"
  else
    fail "leng proofs of examples/leng/params.nim:"
    cat "$WORK/pm.log" "$WORK/pmc.log"
  fi
  # a `sink` seq that is not freed; a read past the borrowed one; a borrowed
  # seq freed, because the declaration says it is not `sink`
  lgmutant sinkleak 's/(:consume\..*?)dealloc\.1\.sysvq0asl/${1}allocatedSize.0.sysvq0asl/s' 'frees all the memory it owns'
  lgmutant borrowidx 's/(:first\..*?\(haddr a\.\d+\))0/${1}1/s' 'the element read is within its array'
  lgmutant notsink '' 'a seq without a buffer is empty' 's/(:consume\..*?)\(sink (seq\.0\.\S+?)\)/$1$2/s'
else
  fail "examples/leng/params.nim does not compile"
fi

# M4: `=copy` over a seq with elements: loops that overwrite them in place
if "$NIMONY" c --nimcache:"$WORK/nc-copies" examples/leng/copies.nim > "$WORK/copies.log" 2>&1; then
  lgnc="$WORK/nc-copies"
  b=$(ls "$lgnc"/*.build.nif | head -1)
  lgsuffix=$(basename "${b%.build.nif}")
  lgfile="$lgnc/c/$lgsuffix/$lgsuffix.c.nif"
  if bin/profnif "$lgfile" --out:"$WORK/cp" > "$WORK/cp.log" 2>&1 &&
      grep -q "^profnif: leng: 8 routines" "$WORK/cp.log" &&
      bin/profcheck "$lgfile" "$WORK/cp.cert.nif" > "$WORK/cpc.log" 2>&1; then
    echo "ok   leng copies: $(grep "obligations proved" "$WORK/cp.log" | sed "s/^profnif: //"), checked"
  else
    fail "leng proofs of examples/leng/copies.nim:"
    cat "$WORK/cp.log" "$WORK/cpc.log"
  fi
  # overwriting up to the longer length; keeping the block `realloc` freed;
  # filling from the free memory being filled instead of from the source
  lgmutant overmax 's/call min\.3\.sysvq0asl/call max.3.sysvq0asl/g' 'the element written is within its array'
  lgmutant staledata 's/\(asgn\S*\s*\(dot\S*\s*\(deref\S* dest\.\d+\)data\.0 0\)p\.0[^\s)]*\)//' 'fills the free memory after'
  lgmutant rawread 's/\(dot src\.(\d+)\S* data\.0 0\)(i\.\d+\@6\)\)\)\))/(dot (deref dest.$1) data.0 0)$2/' 'reads memory before it is written'
else
  fail "examples/leng/copies.nim does not compile"
fi

# M4, the bridge: user contracts and loop invariants proven on Leng
if "$NIMONY" c --nimcache:"$WORK/nc-contracts" examples/leng/contracts.nim > "$WORK/contracts.log" 2>&1; then
  lgnc="$WORK/nc-contracts"
  lgfile=$(lengof contracts)
  lgsuffix=$(basename "$lgfile" .c.nif)
  if bin/profnif "$lgfile" --out:"$WORK/ct" > "$WORK/ct.log" 2>&1 &&
      grep -q "^profnif: leng: .*twice\`body.*zeroAll.*count" "$WORK/ct.log" &&
      bin/profcheck "$lgfile" "$WORK/ct.cert.nif" > "$WORK/ctc.log" 2>&1; then
    echo "ok   leng contracts: $(grep "obligations proved" "$WORK/ct.log" | sed "s/^profnif: //"), checked"
  else
    fail "leng proofs of examples/leng/contracts.nim:"
    cat "$WORK/ct.log" "$WORK/ctc.log"
  fi
  # miscompiles, as Leng mutants: nimony checks simple invariants itself, so
  # a source with a wrong one does not compile. `zeroAll` writing past the
  # element, `count` stepping its counter by two
  lgmutant ctpast 's/(\\5B\\5D=\.8\.\w+`body\.0\. s\.\d+ )(i\.\d+)\S*/$1(add (i 64) $2 1)/' 'the element written is within its array'
  lgmutant ctskip 's/(\(asgn\S* (c\.\d+)\S*\s*\(add\s*\(i\S* 64\)\2\S*) 1\)/$1 2)/' 'the loop invariant is preserved'
else
  fail "examples/leng/contracts.nim does not compile"
fi

# ctmutant NAME SED-SCRIPT EXPECTED-MESSAGE: a copy of
# examples/leng/contracts.nim with one bug, rejected on Leng
ctmutant() {
  d="$WORK/ct-$1"
  mkdir -p "$d"
  sed "$2" examples/leng/contracts.nim > "$d/contracts.nim"
  if cmp -s examples/leng/contracts.nim "$d/contracts.nim"; then
    fail "contracts mutant $1 did not change the source"
  elif ! "$NIMONY" c --nimcache:"$WORK/nc-ct-$1" "$d/contracts.nim" > "$d/compile.log" 2>&1; then
    fail "contracts mutant $1 does not compile"
  elif bin/profnif "$(lengof ct-$1)" --out:"$d/out" > "$d/log" 2>&1; then
    fail "contracts mutant $1 was proven"
  elif grep -q -- "$3" "$d/log"; then
    echo "ok   contracts mutant $1: $(grep -m1 -- "$3" "$d/log" | sed 's/.*Error: //')"
  else
    fail "contracts mutant $1 rejected for another reason:"
    cat "$d/log"
  fi
}
ctmutant wrongfirst 's/  result = s\[0\]/  result = s[s.len - 1]/' 'the postcondition of `first'
ctmutant wrongset 's/  s\[0\] = v/  s[0] = v + 1/' 'the postcondition of `setFirst'
ctmutant overtwice 's/  result = x + x/  result = x + x + 1/' 'the postcondition of `twice'
# the invariant no longer names `s`, which the loop writes
ctmutant nolen 's/ and s.len == old(s).len.}$/.}/' 'a loop changes no memory but that of the seqs its invariant names'

if [ $fails -ne 0 ]; then
  echo "$fails test(s) failed"
  exit 1
fi
echo "all tests passed"
