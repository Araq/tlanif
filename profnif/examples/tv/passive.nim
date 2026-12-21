# Exercises the cps pass: `.passive` procs that call each other in a loop,
# in the branches of an `if` and a `case`, keep locals across suspensions,
# return early, and get driven from normal code.
import std/syncio

proc io(x: int): int {.passive.} =
  result = x * 2

proc pick(k: int): int {.passive.} =
  case k
  of 0: result = io(7)
  of 1: return 100
  else: result = io(k)

proc main(n: int) {.passive.} =
  var total = 0
  var i = 0
  while i < n:
    let a = io(i)
    if a > 4:
      total = total + pick(i mod 3)
    else:
      total = total + a
    inc i
  echo total

main(5)
