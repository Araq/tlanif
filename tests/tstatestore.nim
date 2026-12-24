## The store of the parallel explorer against a table: positions, contents and
## duplicates, over several blocks and several sizes of the index.
import std/[tables, random]
import "../src" / statestore

proc run(width, distinctKeys, rounds: int) =
  var store = initStateStore(width)
  var seen = initTable[string, int]()
  var rng = initRand(width)
  for _ in 0 ..< rounds:
    var n = rng.rand(distinctKeys - 1)
    var key = newString(width)
    for k in 0 ..< width:
      key[k] = char(n and 0xff)
      n = n shr 8
    let isNew = key notin seen
    doAssert store.addIfNew(key) == isNew
    if isNew: seen[key] = store.len - 1
  doAssert store.len == seen.len
  for key, i in seen: doAssert store[i] == key

run(4, 50_000, 200_000)
run(144, 40_000, 90_000)
run(3, 5, 100)
echo "state store ok"
