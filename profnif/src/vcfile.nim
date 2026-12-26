#
#           profnif — writing obligation files
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## `.vc.nif`: the obligations, for debugging, for export and as the
## differential test between the engine's and the checker's generator.

import std / [syncio, strutils]
import terms, vcgen

proc nifStr*(s: string): string =
  result = "\""
  for ch in s:
    if ch in {'"', '\\', '(', ')', '[', ']', '{', '}', '#'} or ord(ch) < 32 or ord(ch) >= 127:
      result.add '\\'
      result.add toHex(ord(ch), 2)
    else:
      result.add ch
  result.add "\""

proc vcToNif*(s: Store; v: Vc): string =
  result = " (vc :" & v.name & " " & v.kind & " " & nifStr(v.where) & " " & nifStr(v.desc) &
           " " & nifStr(v.routine) & "\n  (vars"
  for (name, so) in v.vars:
    result.add " (binder :" & name & " " & sortToNif(so) & ")"
  result.add ")\n"
  for h in v.hyps: result.add "  (hyp " & s.toNif(h) & ")\n"
  result.add "  (goal " & s.toNif(v.goal) & "))\n"

proc writeVcFile*(g: Gen; file, about: string) =
  var r = "(.nif27)\n(vcs (about " & nifStr(about) & ")\n"
  for v in g.vcs: r.add vcToNif(g.s, v)
  r.add ")\n"
  try: writeFile file, r
  except: quit "Error: profnif: cannot write " & file
