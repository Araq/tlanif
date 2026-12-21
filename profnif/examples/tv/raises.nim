# Exercises the eraiser: raising calls, `try`/`except`/`finally`, a
# `return` that leaves a `try` with a `finally`, a raise in flight while a
# `finally` runs.
import std/syncio

proc mayFail(x: int): int {.raises.} =
  if x < 0: raise ValueError
  result = x * 2

proc twice(x: int): int {.raises.} =
  let a = mayFail(x)
  result = a + mayFail(a)

proc handler(x: int): int =
  try:
    result = mayFail(x)
  except ErrorCode as e:
    result = if e == ValueError: -1 else: -2
  finally:
    echo "done"

proc early(x: int): int {.raises.} =
  try:
    if x > 10: return 1
    result = mayFail(x)
  finally:
    echo "cleanup"

try:
  echo twice(3), " ", handler(-1), " ", early(4), " ", early(-4)
except:
  echo "err"
