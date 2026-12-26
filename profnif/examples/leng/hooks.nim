# The hooks nimony inlines into their callers have no Leng instance of
# their own, so `profnif` checks them inside these routines, whole and under
# no contract: `newSeq`, `setLen`, `shrink` and `=dup`. The helpers they
# reach (`resize`, `recalcCap`, `memSizeInBytes`) are used through their
# summaries in `src/seqspec.nif` and proven against them in the same run.
import std/syncio

proc sized(n: int) =
  if n >= 0 and n <= 1000:
    var a = newSeq[int](n)
    echo a.len

proc grown(n: int) =
  var a: seq[int] = @[]
  a.add n
  if n >= 0 and n <= 1000:
    a.setLen n
  echo a.len

proc cut(n: int) =
  var a = @[n, n, n]
  if n >= 0 and n <= 3:
    a.shrink n
  echo a.len

proc copied(n: int) =
  var a = @[n, n]
  var b = a
  b.add n
  echo a.len, " ", b.len

sized(3)
grown(2)
cut(1)
copied(5)
