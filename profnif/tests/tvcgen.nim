import std/[syncio, cmdline]
import ../src/[terms, vcgen, vcfile]

var g = initGen(paramStr(1), @[], @[paramStr(2)])
g.generate()
echo g.vcs.len, " obligations"
g.writeVcFile(paramStr(3), paramStr(1))
