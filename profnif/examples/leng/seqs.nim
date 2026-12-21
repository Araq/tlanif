# `seq[int]`'s `len`, `[]` and `[]=` as Leng instances, proven against the
# seq spec by `profnif` on the `.c.nif` file.
import std/syncio

var s: seq[int] = @[]
s.add 4
s.add 5
s[0] = 7
echo s[0] + s[1], " ", s.len
