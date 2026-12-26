#!/bin/sh
# Helper of tvsuite.sh: compiles one program with NIMONY_PASS_DUMP and
# validates the destroyer's runs on it. Writes $WORK/<name>/result.
set -u
f="$1"
name=$(echo "$f" | sed 's|^\.*/*||; s|[/.]|_|g')
d="$WORK/$name"
rm -rf "$d"
mkdir -p "$d/dump"
if ! NIMONY_PASS_DUMP="$d/dump" "$NIMONY" c --stdcache:"$WORK/stdcache" \
    --nimcache:"$d/nc" "$f" > "$d/compile.log" 2>&1; then
  echo "nocompile" > "$d/result"
  exit 0
fi
b=$(ls "$d"/nc/*.build.nif 2>/dev/null | head -1)
if [ -z "$b" ] || ! ls "$d"/dump/*.destroyer.nif > /dev/null 2>&1; then
  echo "nodump" > "$d/result"
  exit 0
fi
# plugins are built with stdlib-cache variants of their own: their types
# live there
paths=""
for v in "$WORK"/stdcache/*/bin/*/; do paths="$paths --path:$v"; done
if "$PROFCHECK" --tv $paths "${b%.build.nif}.s.nif" "$d"/dump/*.destroyer.nif > "$d/tv.log" 2>&1; then
  echo "ok $(tail -1 "$d/tv.log")" > "$d/result"
else
  echo "errors $f" > "$d/result"
fi
# the dumps are large; keep them only when something failed
if [ -z "${KEEP:-}" ]; then
  case "$(cat "$d/result")" in
    ok*) rm -rf "$d/dump" "$d/nc" ;;
  esac
fi
