#!/bin/sh
# Builds bin/profnif and bin/profcheck with nimony.
set -e
cd "$(dirname "$0")"
NIMONY=${NIMONY:-../../nimony/bin/nimony}
mkdir -p bin
for t in profnif profcheck; do
  if [ -f src/$t.nim ]; then
    $NIMONY c -d:release src/$t.nim
    cp "$(find nimcache -name $t -type f -perm -u+x | head -1)" bin/$t
  fi
done
