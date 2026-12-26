#!/bin/sh
# Validates the destroyer on every given program: each is compiled with
# NIMONY_PASS_DUMP and `profcheck --tv` checks what the destroyer did.
#
#   tests/tvsuite.sh ../../nimony/tests/nimony/arc/*.nim
#
# WORK keeps a directory per program (dumps only for failures, or for all
# with KEEP=1), JOBS sets the parallelism.
set -u
cd "$(dirname "$0")/.."
NIMONY=${NIMONY:-../../nimony/bin/nimony}
WORK=${WORK:-${TMPDIR:-/tmp}/profnif-tvsuite}
JOBS=${JOBS:-8}
PROFCHECK="$PWD/bin/profcheck"
KEEP=${KEEP:-}
export NIMONY WORK PROFCHECK KEEP
mkdir -p "$WORK"
[ $# -gt 0 ] || { echo "usage: tests/tvsuite.sh FILE.nim..."; exit 2; }
# the first program fills the shared stdlib cache, so the stdlib's runs of
# the destroyer are dumped and validated with it
sh tests/tvone.sh "$1"
shift
for f in "$@"; do echo "$f"; done | xargs -P "$JOBS" -n 1 sh tests/tvone.sh
ok=0; bad=0; nocompile=0; nodump=0
for r in "$WORK"/*/result; do
  case "$(cat "$r")" in
    ok*) ok=$((ok + 1)) ;;
    errors*) bad=$((bad + 1)); cat "$(dirname "$r")/tv.log" | grep Error ;;
    nocompile) nocompile=$((nocompile + 1)) ;;
    nodump) nodump=$((nodump + 1)) ;;
  esac
done
echo "tvsuite: $ok validated, $bad with errors, $nocompile did not compile, $nodump without dumps"
[ $bad -eq 0 ]
