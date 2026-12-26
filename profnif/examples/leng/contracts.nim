# User contracts proven on Leng: `profnif` takes each routine's
# `requires`/`ensures` and loop invariants from the `.s.nif` and proves
# them on the routine's Leng code, a seq as its abstract value. nimony
# splits a routine with a `requires` into a checking wrapper and its body;
# both are proven. `.noinline` keeps the routines out of their callers.
import std/[leanspec, syncio]
{.feature: "externalProofs".}

proc first(s: seq[int]): int {.noinline, requires: s.len > 0, ensures: result == s[0].} =
  result = s[0]

proc setFirst(s: var seq[int]; v: int) {.noinline, requires: s.len > 0,
    ensures: s.len == old(s).len and s[0] == v.} =
  s[0] = v

proc twice(x: int): int {.noinline, requires: x < 1000 and x > -1000,
    ensures: result == x + x.} =
  result = x + x

proc zeroAll(s: var seq[int]) {.noinline, ensures: s.len == old(s).len.} =
  var i = 0
  while i < s.len:
    {.invariant: 0 <= i and s.len == old(s).len.}
    s[i] = 0
    inc i

proc count(s: seq[int]): int {.noinline, ensures: result == s.len.} =
  var i = 0
  var c = 0
  while i < s.len:
    {.invariant: 0 <= i and i <= s.len and c == i.}
    inc c
    inc i
  result = c

var a = @[3, 1, 2]
setFirst(a, 7)
zeroAll(a)
echo first(a), " ", twice(4), " ", count(a)
