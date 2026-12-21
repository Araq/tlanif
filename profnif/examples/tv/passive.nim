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

# `delay()` and `suspend()`: one coroutine parks, the program resumes it;
# a bare `suspend()` only hands the next state to the trampoline.
var parked: Continuation

proc waiter(x: int) {.passive.} =
  let c = delay()
  parked = c
  suspend()
  echo "resumed ", x
  suspend()
  echo "and on"

proc drive(c: Continuation) =
  var c = c
  while not stopping(c): c = advance(c)

# a passive iterator, looped over from a coroutine and from normal code
iterator upto(n: int): int {.passive.} =
  var i = 0
  while i < n:
    yield i
    inc i

proc sumUp(n: int): int {.passive.} =
  result = 0
  for x in upto(n):
    result = result + io(x)

proc printUp(n: int) =
  for x in upto(n):
    if x == 2: break
    echo "up ", x

echo sumUp(4)
printUp(5)

drive(delay waiter(3))
drive(parked)

{.feature: "assumeSync".}  # a test program: the global is shared freely
