#
#           profnif — the proof checker's command line
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## `profcheck [options] module.s.nif [module.cert.nif]`
##
## Computes the obligations of the module itself and checks every proof in
## the certificate against them. Trusts nothing the engine wrote except as a
## claim to be checked. Writes `module.verdict.nif` and exits with 1 unless
## every obligation has a proof that checks.

import std / [syncio, cmdline, strutils, tables]
import terms, ir, vcgen, vcfile, kernel

proc usage() {.noreturn.} =
  quit """usage: profcheck [--path:DIR]* [--srcdir:DIR]* module.s.nif [module.cert.nif]"""

proc main() =
  var files: seq[string] = @[]
  var paths: seq[string] = @[]
  var srcDirs: seq[string] = @[]
  for i in 1 .. paramCount():
    let a = paramStr(i)
    if a.startsWith("--path:"): paths.add a.substr(7)
    elif a.startsWith("--srcdir:"): srcDirs.add a.substr(9)
    elif a.startsWith("-"): usage()
    else: files.add a
  if files.len == 0 or files.len > 2: usage()
  if srcDirs.len == 0: srcDirs.add ""
  let input = files[0]
  let base = if input.endsWith(".s.nif"): input.substr(0, input.len - 7) else: input
  let certFile = if files.len == 2: files[1] else: base & ".cert.nif"
  var g = initGen(input, paths, srcDirs)
  g.generate()
  var buf = parseFromFile(certFile, 1000, g.p.pool, g.p.tags)
  let root = beginRead(buf)
  if not root.isTag("cert"): quit "Error: profcheck: not a certificate: " & certFile
  var proofs = initTable[string, Cursor]()
  for p in kids(root):
    if p.isTag("proof"):
      let name = kid(p, 0)
      if name.kind == SymbolDef: proofs[g.p.pool.symString(name.symId)] = p
  var k = initKernel(g.th)
  var verdicts = "(.nif27)\n(verdicts (about " & nifStr(input) & ")\n"
  var report = ""
  var proved = 0
  for v in g.vcs:
    if not proofs.hasKey(v.name):
      verdicts.add " (undecided " & v.name & " \"no proof\")\n"
      report.add v.where & " Error: no proof of " & v.desc & "\n"
    elif k.checkProof(g.s, v, proofs.getOrDefault(v.name)):
      verdicts.add " (proved " & v.name & ")\n"
      inc proved
    else:
      verdicts.add " (rejected " & v.name & " " & nifStr(k.err) & ")\n"
      report.add v.where & " Error: proof of " & v.desc & " rejected: " & k.err & "\n"
  verdicts.add ")\n"
  try: writeFile base & ".verdict.nif", verdicts
  except: quit "Error: profcheck: cannot write " & base & ".verdict.nif"
  stdout.write report
  echo "profcheck: ", proved, "/", g.vcs.len, " obligations proved (", k.steps, " steps checked)"
  if proved < g.vcs.len: quit 1

main()
