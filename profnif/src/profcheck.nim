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
import std / os
import terms, ir, vcgen, vcfile, kernel, tvdestroy, tvdup, tveraiser, tvcps, lengvc

proc usage() {.noreturn.} =
  quit """usage: profcheck [--path:DIR]* [--srcdir:DIR]* module.s.nif [module.cert.nif]
       profcheck --tv [--path:DIR]* main.s.nif DUMP/m.destroyer.nif...
  --tv  validates runs of the destroyer: each `m.destroyer.nif` against the
        `m.duplifier.nif` next to it, of the duplifier, against
        `m.eraiser.nif`, and of the eraiser, against `m.lambdalift.nif`,
        as NIMONY_PASS_DUMP=DUMP writes them"""

proc validate(paths, files: seq[string]) =
  var t = Tv(p: openProgram(files[0], paths))
  var mods: seq[(Cursor, Cursor)] = @[]
  for i in 1 ..< files.len:
    let outFile = files[i]
    if not outFile.endsWith(".destroyer.nif"): usage()
    let inFile = outFile.substr(0, outFile.len - len(".destroyer.nif") - 1) & ".duplifier.nif"
    mods.add t.loadPair(inFile, outFile)
  for i in 0 ..< mods.len:
    t.checkModule(mods[i], files[i+1])
  for s in t.ty.missing:
    t.errors.add "Error: destroyer: cannot find the declaration of type `" &
                 t.p.symName(s) & "`; pass the directory of its module with --path"
  var d = TvDup(p: openProgram(files[0], paths))
  var dupModules = 0
  for i in 1 ..< files.len:
    let base = files[i].substr(0, files[i].len - len(".destroyer.nif") - 1)
    if fileExists(base & ".eraiser.nif") and fileExists(base & ".duplifier.nif"):
      d.checkModule(base & ".eraiser.nif", base & ".duplifier.nif")
      inc dupModules
  var r = TvRaise(p: openProgram(files[0], paths))
  var raiseModules = 0
  for i in 1 ..< files.len:
    let base = files[i].substr(0, files[i].len - len(".destroyer.nif") - 1)
    if fileExists(base & ".lambdalift.nif") and fileExists(base & ".eraiser.nif"):
      r.preload(base & ".lambdalift.nif")
  for i in 1 ..< files.len:
    let base = files[i].substr(0, files[i].len - len(".destroyer.nif") - 1)
    if fileExists(base & ".lambdalift.nif") and fileExists(base & ".eraiser.nif"):
      r.checkModule(base & ".lambdalift.nif", base & ".eraiser.nif")
      inc raiseModules
  var c = TvCps(p: openProgram(files[0], paths))
  var cpsModules = 0
  for i in 1 ..< files.len:
    let base = files[i].substr(0, files[i].len - len(".destroyer.nif") - 1)
    if fileExists(base & ".cps.nif"): c.preload(base & ".destroyer.nif")
  for i in 1 ..< files.len:
    let base = files[i].substr(0, files[i].len - len(".destroyer.nif") - 1)
    if fileExists(base & ".cps.nif"):
      c.checkModule(base & ".destroyer.nif", base & ".cps.nif")
      inc cpsModules
  for e in t.errors: echo e
  for e in d.errors: echo e
  for e in r.errors: echo e
  for e in c.errors: echo e
  echo "profcheck: destroyer: ", files.len - 1, " modules, ", t.routines, " routines, ",
       t.destroys, " destroys checked, ", t.errors.len, " errors"
  echo "profcheck: duplifier: ", dupModules, " modules, ", d.temps, " temps and ",
       d.hooks, " hook calls undone, ", d.moves, " moves checked, ",
       d.loopsDropped, " loops of trivial hooks dropped, ", d.errors.len, " errors"
  echo "profcheck: eraiser: ", raiseModules, " modules, ", r.routines, " routines (",
       r.lowered, " lowered before), ",
       r.checks, " checks, ", r.raises, " ways out, ", r.tries, " tries and ",
       r.fins, " finally copies checked, ", r.errors.len, " errors"
  echo "profcheck: cps: ", cpsModules, " modules, ", c.coroutines, " coroutines (",
       c.events, " events) and ", c.passiveCalls, " passive calls from normal code checked, ", c.errors.len, " errors"
  if t.errors.len + d.errors.len + r.errors.len + c.errors.len > 0: quit 1

proc main() =
  var files: seq[string] = @[]
  var paths: seq[string] = @[]
  var srcDirs: seq[string] = @[]
  var tv = false
  for i in 1 .. paramCount():
    let a = paramStr(i)
    if a == "--tv": tv = true
    elif a.startsWith("--path:"): paths.add a.substr(7)
    elif a.startsWith("--srcdir:"): srcDirs.add a.substr(9)
    elif a.startsWith("-"): usage()
    else: files.add a
  if tv:
    if files.len < 2: usage()
    validate(paths, files)
    return
  if files.len == 0 or files.len > 2: usage()
  if srcDirs.len == 0: srcDirs.add ""
  let input = files[0]
  let base = if input.endsWith(".s.nif"): input.substr(0, input.len - 7)
             elif input.endsWith(".c.nif"): input.substr(0, input.len - 7)
             else: input
  let certFile = if files.len == 2: files[1] else: base & ".cert.nif"
  var g: Gen
  if input.endsWith(".c.nif"):
    var checked: seq[string] = @[]
    g = generateLeng(input, checked)
  else:
    g = initGen(input, paths, srcDirs)
    g.generate()
  if g.s.overflow: quit "Error: profcheck: constant arithmetic overflowed while generating the obligations"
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
  if g.s.overflow:
    # a term built while checking may have wrapped: no verdict can be trusted
    report.add "Error: constant arithmetic overflowed while checking\n"
    proved = 0
  verdicts.add ")\n"
  try: writeFile base & ".verdict.nif", verdicts
  except: quit "Error: profcheck: cannot write " & base & ".verdict.nif"
  stdout.write report
  echo "profcheck: ", proved, "/", g.vcs.len, " obligations proved (", k.steps, " steps checked)"
  if proved < g.vcs.len: quit 1

main()
