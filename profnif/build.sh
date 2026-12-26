#!/bin/sh
# Builds bin/profnif and bin/profcheck with nimony.
set -e
cd "$(dirname "$0")"
NIMONY=${NIMONY:-../../nimony/bin/nimony}
mkdir -p bin
# nimony's incremental build does not see `staticRead` files: rebuild from
# scratch when the logic files embedded that way change
sum=$(cat src/*.nif | cksum)
if [ "$(cat nimcache/.nifsum 2>/dev/null)" != "$sum" ]; then
  rm -rf nimcache
  mkdir -p nimcache
  echo "$sum" > nimcache/.nifsum
fi
for t in profnif profcheck; do
  if [ -f src/$t.nim ]; then
    $NIMONY c -d:release src/$t.nim
    cp "$(find nimcache -name $t -type f -perm -u+x | head -1)" bin/$t
  fi
done
