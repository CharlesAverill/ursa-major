#!/usr/bin/env python3
"""Put a fault switch at each place of the board wrapper's definition
(ursa/theories-oc/UrsaWrapper.v), in the OCaml text that is extracted from it.

usage: inject.py ursa_koika.ml OUT.ml     and prints the list of the faults

The text of the definitions fsmE .. outsA is changed so that the environment variable
URSA_MUTANT=SITE.VARIANT makes one operator, constant or action wrong.  Without
it the program is as before.  A fault is in a definition, so it is in all its uses, as a
slip of the pen would be.  Only for mutants.py: nothing that is installed has this."""
import json, re, sys

HEAD = r'''
(* faults (ursa/tests/mutants/inject.py) *)
let mutant = match Stdlib.Sys.getenv_opt "URSA_MUTANT" with
  | Some s -> Stdlib.Scanf.sscanf s "%d.%d" (fun a b -> (a, b)) | None -> (-1, 0)
let at n v = (n, v) = mutant
let m_and n a b = if at n 0 then orE a b else if at n 1 then a else if at n 2 then b else andE a b
let m_or n a b = if at n 0 then andE a b else if at n 1 then a else if at n 2 then b else orE a b
let m_not n a = if at n 0 then a else notE a
let m_fsm n f = if at n 0 then fsmE (Z.add f (Zpos XH)) else fsmE f
let m_st_ n f = if at n 0 then st_ (Z.add f (Zpos XH)) else st_ f
let m_statE n v = if at n 0 then statE (Z.add v (Zpos XH)) else statE v
let m_mux n (c, a, b) = if at n 0 then KEmux (c, b, a) else if at n 1 then a else if at n 2 then b else KEmux (c, a, b)
let m_if n (c, a, b) = if at n 0 then KAif (c, b, a) else if at n 1 then a else if at n 2 then b else KAif (c, a, b)
let m_set n r e = if at n 0 then KAskip else set1 r e
let m_wr n r e = if at n 0 then KAskip else wr1 r e
let m_taken n r i = if at n 0 then KAskip else taken r i
let m_cst n w v = if at n 0 then cst w (Z.modulo (Z.add v (Zpos XH)) (two_power_nat w)) else cst w v
let m_bin n (o, a, b) =
  let o' = match o with KPlus -> KMinus | KMinus -> KPlus | KLsl -> KLsr | KLsr -> KLsl | KEq -> KNe | KNe -> KEq | KGt s -> KGe s | o -> o in
  KEbinop ((if at n 0 then o' else o), a, b)
'''
KINDS = {  # token: (function, variants)
    r"\bandE\b": ("m_and", ["and becomes or", "and: second operand dropped", "and: first operand dropped"]),
    r"\borE\b": ("m_or", ["or becomes and", "or: second operand dropped", "or: first operand dropped"]),
    r"\bnotE\b": ("m_not", ["not dropped"]),
    r"\bfsmE\b": ("m_fsm", ["test for another state"]),
    r"\bst_\b": ("m_st_", ["goes to another state"]),
    r"\bstatE\b": ("m_statE", ["test for another status"]),
    r"\bKEmux\b": ("m_mux", ["branches swapped", "always the first value", "always the second value"]),
    r"\bKAif\b": ("m_if", ["branches swapped", "always the first action", "always the second action"]),
    r"\bset1\b": ("m_set", ["register not written"]),
    r"\bwr1\b": ("m_wr", ["register not written"]),
    r"\btaken\b": ("m_taken", ["valid signal not lowered"]),
    r"\bcst\b": ("m_cst", ["constant off by one"]),
    r"\bKEbinop\b": ("m_bin", ["another operator"]),
}
# definitions of the wrapper, in the order of the text; helpers used by all circuits are not touched
FIRST, LAST = "wrE", "outsA"

def main(src, out):
    text = open(src).read()
    defs = [(m.start(), m.group(2)) for m in re.finditer(r"^let (rec )?([A-Za-z0-9_']+)", text, re.M)]
    names = [n for _, n in defs]
    a, b = names.index(FIRST), names.index(LAST)
    parts, last, sites = [text[:defs[a][0]]], None, []
    skip = {"st_", "set1", "on", "off", "taken"}
    for i in range(a, b + 1):
        start, name = defs[i]
        body = text[start:defs[i + 1][0]]
        if name in skip:
            parts.append(body); continue
        head = re.match(r"let (rec )?[^=]*=", body).end()
        def one(m):
            for pat, (fn, variants) in KINDS.items():
                if re.fullmatch(pat, m.group(0)):
                    sites.append((name, variants)); return "(%s %d)" % (fn, len(sites) - 1)
        parts.append(body[:head] + re.sub("|".join(KINDS), one, body[head:]))
    # the switch after the last helper that it uses, before the first change
    new = parts[0] + "".join(parts[1:]) + text[defs[b + 1][0]:]
    # helpers are defined among the definitions: put each m_ function after what it uses
    fns = [f for f in re.split(r"(?m)^(?=let )", HEAD) if f.startswith("let ")]
    after = {"st_": ["m_st_"], "taken": ["m_taken"], "set1": ["m_set"], "statE": ["m_statE"]}
    late = {f: h for h, fs in after.items() for f in fs}
    early = "".join(f for f in fns if f.split()[1] not in late)
    new = new.replace("let wrE", early + "\nlet wrE", 1)
    for f in fns:
        n = f.split()[1]
        if n in late:
            m = re.search(r"(?m)^let %s\b.*?(?=^\(\*\*|^let )" % re.escape(late[n]), new, re.S)
            new = new[:m.end()] + f + "\n" + new[m.end():]
    open(out, "w").write(new)
    print(json.dumps([{"id": "%d.%d" % (s, v), "definition": n, "fault": d}
                      for s, (n, vs) in enumerate(sites) for v, d in enumerate(vs)], indent=0))

main(*sys.argv[1:])
