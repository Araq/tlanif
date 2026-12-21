import std/[syncio, compilation]
import ../src/[terms, logicio]

var s = Store()
var th = Theory()
s.loadPrelude(th, PreludeText)
for a in th.axioms: echo a.name, ": ", s.toNif(a.f)
