# The Leng instances of `seq[int]`'s primitives, proven against the seq spec
# by `profnif` on the `.c.nif` file: `len`, `[]`, `[]=` and `add` through the
# global, `=destroy` through the local of `work`, `@` in `fill`. `work` and
# `fill` themselves are checked whole, under no contract: memory safe, no
# leaks, with the hooks nimony inlines into them and `echo` as opaque calls.
import std/syncio

var s: seq[int] = @[]
s.add 4
s.add 5
s[0] = 7
echo s[0] + s[1], " ", s.len

proc work(n: int) =
  var a: seq[int] = @[]
  a.add n
  var b = move a
  b[0] = n + 1
  echo b[0], " ", b.len, " ", a.len

work(3)

proc fill(n: int) =
  let a = @[n, n + 1, n + 2]
  echo a.len

fill(4)
