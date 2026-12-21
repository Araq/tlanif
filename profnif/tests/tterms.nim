import std/[syncio, tables]
import ../src/terms

var s = Store()
let j = s.mkVar("j.1", SInt)
let a = s.mkAdd(s.mkSub(j, s.mkInt(1)), s.mkInt(1))
echo a == j
let le = s.mkLt(s.mkSub(j, s.mkInt(1)), j)
echo s.toNif(le)
let x = s.mkVar("x.1", SInt)
echo s.toNif(s.mkLe(s.mkAdd(x, s.mkMul(s.mkInt(3), j)), s.mkInt(7)))
let q = s.mkQuant(TForall, @[("a.0", SInt)], @[], s.mkLe(s.mkBound("a.0", SInt), x))
var m = initTable[string, Term]()
m["a.0"] = j
echo s.toNif(q), " ", s.toNif(s.subst(s.nodes[q].args[0], m))
