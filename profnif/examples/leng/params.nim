# User routines that take or return seqs, checked whole by `profnif` under no
# contract: memory safe, no leaks. `first` borrows its seq and gives it back
# as it was, `push` changes the caller's, `make` hands a new one to its caller
# and `consume` owns its `sink` parameter and must free it. Whether a
# parameter is `sink` comes from the module's `.s.nif`: Leng passes both kinds
# the same way. `.noinline` keeps them routines of their own.
import std/syncio

proc first(a: seq[int]): int {.noinline.} =
  if a.len > 0: result = a[0]
  else: result = 0

proc push(a: var seq[int]; n: int) {.noinline.} =
  a.add n

proc make(n: int): seq[int] {.noinline.} =
  result = @[n, n + 1]

proc consume(a: sink seq[int]) {.noinline.} =
  echo a.len

proc use(n: int) =
  var a = make(n)
  push(a, n)
  echo first(a)
  consume(a)

use(3)
