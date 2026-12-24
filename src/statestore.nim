## The visited set of the parallel explorer: exact, without fingerprints.
##
## All keys of a run have the same width, so they lie side by side in blocks and
## a state is known by its position. The index holds nothing but positions; the
## blocks never move, so growing copies the index only.

import std/hashes

const
  BlockBits = 14
  PerBlock = 1 shl BlockBits

type
  StateStore* = object
    width: int
    len*: int
    blocks: seq[string]
    slots: seq[int32]      ## position + 1, 0 is empty; the length is a power of 2

proc initStateStore*(width: int): StateStore =
  StateStore(width: width, len: 0, blocks: @[], slots: newSeq[int32](1024))

template at(s: StateStore; i: int): untyped =
  toOpenArray(s.blocks[i shr BlockBits], (i and (PerBlock - 1)) * s.width,
              (i and (PerBlock - 1)) * s.width + s.width - 1)

proc same(s: StateStore; i: int; key: string): bool =
  let start = (i and (PerBlock - 1)) * s.width
  for k in 0 ..< s.width:
    if s.blocks[i shr BlockBits][start + k] != key[k]: return false
  result = true

proc grow(s: var StateStore) =
  s.slots = newSeq[int32](s.slots.len * 2)
  let mask = s.slots.len - 1
  for i in 0 ..< s.len:
    var h = hash(s.at(i)) and mask
    while s.slots[h] != 0: h = (h + 1) and mask
    s.slots[h] = int32(i + 1)

proc addIfNew*(s: var StateStore; key: string): bool =
  ## Whether `key` was not in the store; it then got the position `s.len - 1`.
  assert key.len == s.width
  if s.len * 4 >= s.slots.len * 3: grow s
  let mask = s.slots.len - 1
  var h = hash(toOpenArray(key, 0, key.high)) and mask
  while s.slots[h] != 0:
    if same(s, int(s.slots[h]) - 1, key): return false
    h = (h + 1) and mask
  if s.len == int(high(int32)) - 1: raise newException(ValueError, "too many states")
  if s.len shr BlockBits == s.blocks.len: s.blocks.add newString(PerBlock * s.width)
  let start = (s.len and (PerBlock - 1)) * s.width
  for k in 0 ..< s.width: s.blocks[s.len shr BlockBits][start + k] = key[k]
  inc s.len
  s.slots[h] = int32(s.len)
  result = true

proc `[]`*(s: StateStore; i: int): string =
  let start = (i and (PerBlock - 1)) * s.width
  s.blocks[i shr BlockBits][start ..< start + s.width]
