#!/bin/sh
# Re-validates the programs tvsuite.sh found errors in, after a change to
# the validator: tests/tvrecheck.sh [WORK]
cd "$(dirname "$0")/.."
WORK=${1:-${WORK:-${TMPDIR:-/tmp}/profnif-tvsuite}}
for d in "$WORK"/*/; do
  if [ -d "$d/dump" ] && [ "$(cat "$d/result")" != nocompile ]; then
    b=$(ls "$d"/nc/*.build.nif | head -1)
    paths=""
    for v in "$WORK"/stdcache/*/bin/*/; do paths="$paths --path:$v"; done
    if bin/profcheck --tv $paths "${b%.build.nif}.s.nif" "$d"/dump/*.destroyer.nif > "$d/tv.log" 2>&1; then
      echo "ok $(tail -1 "$d/tv.log")" > "$d/result"
      echo "fixed: $(basename "$d")"
    else
      echo "== $(basename "$d")"
      grep Error "$d/tv.log" | sed 's|.*/dump/|dump/|' | cut -c1-200 | head -8
    fi
  fi
done
