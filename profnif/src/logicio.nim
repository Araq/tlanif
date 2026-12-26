#
#           profnif — reading the logic dialect
#        (c) Copyright 2026 Andreas Rumpf
#
#    See the file "license.txt", included in this distribution.
#

## Parses terms of the logic dialect (see `profnif.md`, "Terms and formulas")
## and the prelude: function declarations, aliases and axioms. Part of the
## trusted base.

import std / [tables, syncio, strutils, assertions, compilation]
import terms, ir

const
  PreludeText* = staticRead("prelude.nif")

type
  Axiom* = object
    name*: string
    f*: Term

  Theory* = object
    axioms*: seq[Axiom]
    aliases*: Table[string, string]   ## Lean name of a spec function -> profnif name

  Scope* = object
    bound*: Table[string, Sort]
    vars*: Table[string, Sort]

proc symText*(c: Cursor): string =
  ## The spelling of a symbol, without the module suffix logic files never use.
  result = c.pool.symString(c.symId)

proc parseSort*(c: Cursor): Sort =
  case tag(c)
  of "zint", "i", "u", "bv": result = SInt
  of "bool": result = SBool
  of "seqof": result = SSeq
  else: fatal "unknown sort " & tag(c) & " " & infoStr(c)

proc builtinSig(f: string): FnSig =
  case f
  of "slen": FnSig(args: @[SSeq], res: SInt)
  of "sat": FnSig(args: @[SSeq, SInt], res: SInt)
  of "supd": FnSig(args: @[SSeq, SInt, SInt], res: SSeq)
  of "perm": FnSig(args: @[SSeq, SSeq], res: SBool)
  else: FnSig(res: SBool)

proc parseTerm*(s: var Store; c: Cursor; sc: Scope): Term

proc parseArgs(s: var Store; c: Cursor; sc: Scope; skipSort: bool): seq[Term] =
  result = @[]
  var k = kids(c)
  for i in 0 ..< k.len:
    if skipSort and i == 0: continue
    result.add s.parseTerm(k[i], sc)

proc parseTerm*(s: var Store; c: Cursor; sc: Scope): Term =
  case c.kind
  of IntLit:
    result = s.mkInt(c.intVal)
  of Symbol, SymbolDef:
    let name = symText(c)
    if sc.bound.hasKey(name):
      result = s.mkBound(name, sc.bound.getOrDefault(name))
    elif sc.vars.hasKey(name):
      result = s.mkVar(name, sc.vars.getOrDefault(name))
    else:
      fatal "unknown variable " & name & " " & infoStr(c)
  of TagLit:
    let t = tag(c)
    case t
    of "true": result = s.mkTrue()
    of "false": result = s.mkFalse()
    of "not": result = s.mkNot(s.parseTerm(kid(c, 0), sc))
    of "and": result = s.mkAnd(s.parseArgs(c, sc, false))
    of "or": result = s.mkOr(s.parseArgs(c, sc, false))
    of "implies":
      let a = s.parseArgs(c, sc, false)
      result = s.mkImplies(a[0], a[1])
    of "iff":
      let a = s.parseArgs(c, sc, false)
      result = s.mkIff(a[0], a[1])
    of "eq", "le", "lt", "add", "sub", "mul":
      let a = s.parseArgs(c, sc, true)
      if a.len != 2: fatal "malformed " & t & " " & infoStr(c)
      case t
      of "eq": result = s.mkEq(a[0], a[1])
      of "le": result = s.mkLe(a[0], a[1])
      of "lt": result = s.mkLt(a[0], a[1])
      of "add": result = s.mkAdd(a[0], a[1])
      of "sub": result = s.mkSub(a[0], a[1])
      else: result = s.mkMul(a[0], a[1])
    of "neg":
      let a = s.parseArgs(c, sc, true)
      result = s.mkNeg(a[0])
    of "slen", "sat", "supd", "perm":
      let a = s.parseArgs(c, sc, false)
      let sig = builtinSig(t)
      if a.len != sig.args.len: fatal "wrong number of arguments for " & t & " " & infoStr(c)
      result = s.mkApp(t, a, sig.res)
    of "app":
      let k = kids(c)
      if k.len == 0 or not k[0].isSym: fatal "malformed app " & infoStr(c)
      let f = symText(k[0])
      if not s.fns.hasKey(f): fatal "undeclared function " & f & " " & infoStr(c)
      var a: seq[Term] = @[]
      for i in 1 ..< k.len: a.add s.parseTerm(k[i], sc)
      result = s.mkApp(f, a, s.fns.getOrDefault(f).res)
    of "forall", "exists":
      var inner = sc
      var binders: seq[(string, Sort)] = @[]
      var trigs: seq[Cursor] = @[]
      var body = default(Cursor)
      for k in kids(c):
        if k.isTag("binder"):
          let b = kids(k)
          let name = symText(b[0])
          let so = parseSort(b[1])
          binders.add (name, so)
          inner.bound[name] = so
        elif k.isTag("trigger"):
          trigs.add k
        else:
          body = k
      var triggers: seq[seq[Term]] = @[]
      for tr in trigs:
        var pats: seq[Term] = @[]
        for p in kids(tr): pats.add s.parseTerm(p, inner)
        triggers.add pats
      result = s.mkQuant(if t == "forall": TForall else: TExists, binders, triggers,
                         s.parseTerm(body, inner))
    else:
      fatal "unknown tag in a formula: " & t & " " & infoStr(c)
  else:
    fatal "unexpected token in a formula " & infoStr(c)

proc loadPrelude*(s: var Store; th: var Theory; text: string) =
  var buf = parseFromBuffer(text, "prelude")
  var root = beginRead(buf)
  if not root.isTag("prelude"): fatal "not a prelude"
  let empty = Scope()
  for d in kids(root):
    case tag(d)
    of "decl":
      let k = kids(d)
      var sig = FnSig(res: parseSort(k[2]))
      for p in kids(k[1]): sig.args.add parseSort(p)
      s.fns[symText(k[0])] = sig
    of "alias":
      let k = kids(d)
      th.aliases[k[0].strVal] = (if k[1].isSym: symText(k[1]) else: k[1].strVal)
    of "axiom":
      let k = kids(d)
      th.axioms.add Axiom(name: symText(k[0]), f: s.parseTerm(k[1], empty))
    else:
      fatal "unknown prelude entry " & tag(d)
