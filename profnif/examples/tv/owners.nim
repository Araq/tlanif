## Owned locals in every control-flow shape the destroyer handles. Used by
## `tests/run.sh` to validate the destroyer with `profcheck --tv`.

import std/syncio

type
  Node = ref object
    name: string
    kids: seq[Node]
  Pair = object
    a: seq[int]
    b: string
  Shape = enum
    Circle, Square, Line

proc f(n: int): int =
  var s: seq[int] = @[]
  var t = "abc"
  if n > 3:
    s.add n
    return s.len
  for i in 0 ..< n:
    var u = t & "x"
    s.add u.len
  result = s.len

proc g(a: sink seq[int]): int =
  var b = a
  result = b.len

proc h(a: seq[int]): int =
  var b = a       # `a` is borrowed: this needs a `=dup`
  b.add 1
  result = b.len + a.len

proc loops(n: int): int =
  result = 0
  var i = 0
  while i < n:
    var p = Pair(a: @[i], b: $i)
    if p.a.len > 5:
      break
    if i mod 2 == 0:
      inc i
      continue
    result += p.b.len
    inc i
  block outer:
    for j in 0 ..< n:
      var q = "q" & $j
      if q.len > 3: break outer
      result += q.len

proc shapes(s: Shape): string =
  var tmp = "shape"
  case s
  of Circle:
    var c = tmp & "c"
    result = c
  of Square:
    result = tmp
  of Line:
    var l = @[1, 2, 3]
    result = $l.len

proc mayFail(x: int): string {.raises.} =
  var guard = "g"
  if x < 0:
    raise ErrorCode.RangeError
  result = guard & $x

proc catcher(x: int): string =
  var keep = "keep"
  try:
    var inner = mayFail(x)
    result = inner & keep
  except:
    result = keep

proc tree(): int =
  var root = Node(name: "root")
  root.kids.add Node(name: "kid")
  var counter = 0
  let visit = proc (n: Node) {.closure.} =
    counter += n.name.len
  visit(root)
  result = counter + root.kids.len

echo f(5), g(@[1, 2]), h(@[3]), loops(10), shapes(Line), catcher(3), catcher(-1), tree()
