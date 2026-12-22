#
#           profnif — the proof engine's command line
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## `profnif [options] module.s.nif`
##
## Writes `module.vc.nif` (the obligations), `module.cert.nif` (proofs, for
## `profcheck`) and `module.verdict.nif`. Exits with 1 when an obligation is
## left without a proof.

import std / [syncio, cmdline, strutils]
import terms, vcgen, vcfile, engine, lengvc

proc usage() {.noreturn.} =
  quit """usage: profnif [--path:DIR]* [--srcdir:DIR]* [--out:BASE] module.s.nif
  --path:DIR    another directory with `.s.nif` files (the stdlib cache is
                found through the module's build file)
  --srcdir:DIR  the directory nimony ran in: source paths, for messages,
                are relative to it (default: .)
  --out:BASE    output prefix (default: the input without `.s.nif`)"""

proc main() =
  var input = ""
  var outBase = ""
  var paths: seq[string] = @[]
  var srcDirs: seq[string] = @[]
  var traceVc = ""
  for i in 1 .. paramCount():
    let a = paramStr(i)
    if a.startsWith("--path:"): paths.add a.substr(7)
    elif a.startsWith("--srcdir:"): srcDirs.add a.substr(9)
    elif a.startsWith("--out:"): outBase = a.substr(6)
    elif a.startsWith("--trace:"): traceVc = a.substr(8)
    elif a.startsWith("-"): usage()
    else: input = a
  if input.len == 0: usage()
  if srcDirs.len == 0: srcDirs.add ""
  if outBase.len == 0:
    outBase = if input.endsWith(".s.nif") or input.endsWith(".c.nif"): input.substr(0, input.len - 7)
              else: input
  var g: Gen
  if input.endsWith(".c.nif"):
    # Leng: per instance, over the heap
    var checked: seq[string] = @[]
    g = generateLeng(input, checked)
    echo "profnif: leng: ", checked.len, " routines with a contract: ", checked.join(", ")
  else:
    g = initGen(input, paths, srcDirs)
    g.generate()
  if g.s.overflow: quit "Error: profnif: constant arithmetic overflowed while generating the obligations"
  g.writeVcFile(outBase & ".vc.nif", input)
  var e = initEngine(g.th)
  var cert = "(.nif27)\n(cert (about " & nifStr(input) & ")\n"
  var verdicts = "(.nif27)\n(verdicts (about " & nifStr(input) & ")\n"
  var report = ""
  var proved = 0
  for v in g.vcs:
    if traceVc.len > 0 and v.name != traceVc: continue
    e.trace = traceVc.len > 0
    var proof = ""
    if e.proveVc(g.s, v, proof):
      cert.add proof
      verdicts.add " (proved " & v.name & ")\n"
      inc proved
    else:
      verdicts.add " (undecided " & v.name & " " & nifStr(e.gaveUp) & ")\n"
      report.add v.where & " Error: cannot prove " & v.desc & " (" & e.gaveUp & ")\n"
  cert.add ")\n"
  verdicts.add ")\n"
  try:
    writeFile outBase & ".cert.nif", cert
    writeFile outBase & ".verdict.nif", verdicts
  except:
    quit "Error: profnif: cannot write the output files"
  stdout.write report
  echo "profnif: ", proved, "/", g.vcs.len, " obligations proved"
  if proved < g.vcs.len: quit 1

main()
