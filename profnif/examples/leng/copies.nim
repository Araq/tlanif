# `=copy` of a `seq[int]` over one that has elements already: `copyImpl`
# (inlined) overwrites the elements both have in place, fills the rest into
# free capacity, growing the block with `realloc` if needed, and drops the
# old elements beyond the new length by writing only the length. `profnif`
# checks both routines whole, under no contract: `overwrite2` for every
# pair of seqs.
import std/syncio

proc overwrite(n: int) =
  var a = @[n, n, n]
  var b = @[n]
  `=copy`(b, a)
  echo a.len, " ", b.len

proc overwrite2(a: seq[int]; b: var seq[int]) {.noinline.} =
  `=copy`(b, a)

overwrite(4)
var x = @[1, 2]
var y = @[3]
overwrite2(x, y)
echo y.len
