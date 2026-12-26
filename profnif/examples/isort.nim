## Insertion sort, proven correct: the result is sorted and a permutation of
## the input.
##
##   tests/run.sh   (on the Shoggoth IR, M1, and on Leng, M4)

import std/leanspec
{.feature: "externalProofs".}

proc isort*(s: var seq[int]) {.ensures: sortedRange(s, 0, s.len) and perm(s, old(s)).} =
  var i = 1
  while i < s.len:
    {.invariant: 1 <= i and sortedRange(s, 0, i) and perm(s, old(s)).}
    # `s[i]` sinks to its place by swaps: `s[0 ..< j]` and `s[j .. i]` are
    # sorted, and everything left of `j` is `<=` everything right of it.
    var j = i
    while j > 0 and s[j-1] > s[j]:
      {.invariant: 0 <= j and j <= i and i < s.len and sortedRange(s, 0, j) and
                   sortedRange(s, j, i+1) and leRanges(s, 0, j, j+1, i+1) and
                   perm(s, old(s)).}
      let tmp = s[j-1]
      s[j-1] = s[j]
      s[j] = tmp
      dec j
    inc i

# a caller, so that the Leng code keeps `isort`: `profnif` proves the
# contract there too (tests/run.sh)
var a = @[3, 1, 2]
isort(a)
