#!/usr/bin/env python3
"""
fmx-lean-v2 Functional Extractor (prototype):
Mechanically parses pure-Fermix (--profile=verify, @no_recursion) source code
and extracts an executable, formally verifiable Lean 4 model (UInt32 / Array UInt32).

Supports `--sync <target.lean>` to update the extracted block between
`-- BEGIN EXTRACTED` and `-- END EXTRACTED`, or `--check <target.lean>`
to fail CI if the Lean 4 model drifts from the `.fmx` implementation.
"""

import argparse
import re
import sys
from pathlib import Path

BEGIN_MARKER = "-- BEGIN EXTRACTED (bridge/fmx_to_lean.py --sync)"
END_MARKER = "-- END EXTRACTED (bridge/fmx_to_lean.py --sync)"


def strip_comments(src: str) -> str:
    return re.sub(r"//[^\n]*", "", src)


def parse_enums(src: str):
    enums = []
    for m in re.finditer(r"pub\s+enum\s+(\w+)\s*\{([^}]*)\}", src, re.DOTALL):
        name = m.group(1)
        variants = [v.strip() for v in m.group(2).split(",") if v.strip()]
        enums.append((name, variants))
    return enums


def parse_structs(src: str):
    structs = []
    for m in re.finditer(r"pub\s+frozen\s+struct\s+(\w+)\s*\{([^}]*)\}", src, re.DOTALL):
        name = m.group(1)
        fields = []
        for line in m.group(2).split(","):
            line = line.strip()
            if not line:
                continue
            fname, ftype = [x.strip() for x in line.split(":", 1)]
            fields.append((fname, ftype))
        structs.append((name, fields))
    return structs


def fmx_type_to_lean(t: str) -> str:
    t = t.strip()
    mapping = {
        "u32": "UInt32",
        "u64": "UInt64",
        "u8": "UInt8",
        "[u32]": "Array UInt32",
        "[u8]": "Array UInt8",
    }
    return mapping.get(t, t)


def parse_functions(src: str):
    fns = []
    pattern = re.compile(
        r"(?:@no_recursion\s+)?"
        r'export\s+"C"\s+fn\s+(\w+)\s*\(([^)]*)\)\s*->\s*(\w+)'
        r"(?:\s+where\s+[^{]*)?\s*\{",
        re.DOTALL,
    )
    for m in pattern.finditer(src):
        name = m.group(1)
        params_raw = m.group(2)
        ret_type = m.group(3)
        params = []
        for p in params_raw.split(","):
            p = p.strip()
            if not p:
                continue
            pname, ptype = [x.strip() for x in p.split(":", 1)]
            params.append((pname, ptype))
        i = m.end()
        depth = 1
        start = i
        while i < len(src) and depth > 0:
            if src[i] == "{":
                depth += 1
            elif src[i] == "}":
                depth -= 1
            i += 1
        body = src[start : i - 1].strip()
        fns.append((name, params, ret_type, body))
    return fns


def fmx_expr_to_lean(expr: str) -> str:
    e = expr.strip()
    e = re.sub(r"(\w+)\.len\s+as\s+u32", r"(UInt32.ofNat \1.size)", e)
    e = re.sub(r"(\w+)\[([^\]]+)\]", r"(\1.getD (\2).toNat 0)", e)
    e = re.sub(r"(?<!&)&(?!&)", "&&&", e)

    def repl_call(m):
        fn_name = m.group(1)
        args = [a.strip() for a in m.group(2).split(",") if a.strip()]
        if not args:
            return fn_name
        return f"({fn_name} " + " ".join(f"({a})" if " " in a else a for a in args) + ")"

    e = re.sub(r"\b(cap_\w+)\(([^()]*)\)", repl_call, e)
    return e


def split_top_stmts(body: str):
    stmts = []
    cur = []
    depth = 0
    for ch in body:
        if ch == "{":
            depth += 1
            cur.append(ch)
        elif ch == "}":
            depth -= 1
            cur.append(ch)
            if depth == 0:
                s = "".join(cur).strip()
                if s:
                    stmts.append(s)
                cur = []
        elif ch == ";" and depth == 0:
            s = "".join(cur).strip()
            if s:
                stmts.append(s)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        stmts.append(tail)
    return stmts


def translate_block_to_lean(stmts, indent: int = 2) -> str:
    pad = " " * indent
    if not stmts:
        raise ValueError("unexpected empty statement block in extractor")
    stmt = stmts[0]
    rest = stmts[1:]

    m = re.match(r"^return\s+(.+)$", stmt, re.DOTALL)
    if m:
        return pad + fmx_expr_to_lean(m.group(1))

    m = re.match(r"^var\s+(\w+)\s*:\s*(\w+)\s*=\s*@zeroed\(\)$", stmt)
    if m:
        vname, vtype = m.group(1), m.group(2)
        return (
            f"{pad}let {vname} : {fmx_type_to_lean(vtype)} := default\n"
            + translate_block_to_lean(rest, indent)
        )

    m = re.match(r"^(?:var|let)\s+(\w+)\s*:\s*([^=]+?)\s*=\s*(.+)$", stmt, re.DOTALL)
    if m:
        vname, vtype, rhs = m.group(1), m.group(2).strip(), m.group(3).strip()
        if rest:
            cm = re.match(
                r"^if\s+!@checked_(mul|add)\.\[u32\]\(\s*([^,]+?)\s*,\s*([^,]+?)\s*,\s*inout\s+"
                + re.escape(vname)
                + r"\s*\)\s*\{(.*)\}$",
                rest[0],
                re.DOTALL,
            )
            if cm:
                op, a, b, fail_body = cm.group(1), cm.group(2), cm.group(3), cm.group(4)
                helper = "checkedMulU32" if op == "mul" else "checkedAddU32"
                fail_code = translate_block_to_lean(split_top_stmts(fail_body), indent + 4)
                ok_code = translate_block_to_lean(rest[1:], indent + 4)
                return (
                    f"{pad}match {helper} ({fmx_expr_to_lean(a)}) ({fmx_expr_to_lean(b)}) with\n"
                    f"{pad}| none =>\n{fail_code}\n"
                    f"{pad}| some {vname} =>\n{ok_code}"
                )
        return (
            f"{pad}let {vname} : {fmx_type_to_lean(vtype)} := {fmx_expr_to_lean(rhs)}\n"
            + translate_block_to_lean(rest, indent)
        )

    m = re.match(r"^(\w+)\.(\w+)\s*=\s*(.+)$", stmt, re.DOTALL)
    if m:
        vname, field, rhs = m.group(1), m.group(2), m.group(3).strip()
        return (
            f"{pad}let {vname} := {{ {vname} with {field} := {fmx_expr_to_lean(rhs)} }}\n"
            + translate_block_to_lean(rest, indent)
        )

    m = re.match(r"^if\s+([^{]+?)\s*\{(.*)\}$", stmt, re.DOTALL)
    if m:
        cond, tbody = m.group(1).strip(), m.group(2).strip()
        t_code = translate_block_to_lean(split_top_stmts(tbody), indent + 2)
        e_code = translate_block_to_lean(rest, indent + 2)
        return f"{pad}if {fmx_expr_to_lean(cond)} then\n{t_code}\n{pad}else\n{e_code}"

    m = re.match(r"^match\s+([^{]+?)\s*\{(.*)\}$", stmt, re.DOTALL)
    if m:
        scrut, arms_raw = m.group(1).strip(), m.group(2).strip()
        lines = [f"{pad}match {fmx_expr_to_lean(scrut)} with"]
        arms = []
        pos = 0
        n = len(arms_raw)
        while pos < n:
            while pos < n and arms_raw[pos].isspace():
                pos += 1
            if pos >= n:
                break
            arrow = arms_raw.find("=>", pos)
            if arrow < 0:
                raise ValueError(
                    f"Malformed or unconsumed match arm in extractor: {arms_raw[pos:].strip()!r}"
                )
            pat = arms_raw[pos:arrow].strip()
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", pat):
                raise ValueError(f"Unsupported match arm pattern in extractor: {pat!r}")
            pos = arrow + 2
            while pos < n and arms_raw[pos].isspace():
                pos += 1
            if pos >= n or arms_raw[pos] != "{":
                raise ValueError(f"Match arm {pat!r} must have a braced body in extractor")
            body_start = pos + 1
            pos = body_start
            close_idx = -1
            while pos < n:
                ch = arms_raw[pos]
                if ch == "{":
                    raise ValueError(
                        f"Nested brace in match arm {pat!r} body is unsupported in extractor"
                    )
                if ch == "}":
                    close_idx = pos
                    break
                pos += 1
            if close_idx < 0:
                raise ValueError(f"Unmatched '{{' in match arm {pat!r} body in extractor")
            abody = arms_raw[body_start:close_idx].strip()
            arms.append((pat, abody))
            pos = close_idx + 1
            while pos < n and arms_raw[pos].isspace():
                pos += 1
            if pos < n and arms_raw[pos] == ",":
                pos += 1
        if not arms:
            raise ValueError(f"Empty match block in extractor: {stmt}")
        for pat, abody in arms:
            a_stmts = split_top_stmts(abody)
            acode = (
                translate_block_to_lean(rest, indent + 4)
                if not a_stmts
                else translate_block_to_lean(a_stmts, indent + 4)
            )
            lines.append(f"{pad}| {pat} =>\n{acode}")
        return "\n".join(lines)

    raise ValueError(f"Unsupported Fermix statement in extractor: {stmt}")


def generate_extracted_block(fmx_path: Path) -> str:
    src = strip_comments(fmx_path.read_text(encoding="utf-8"))
    enums = parse_enums(src)
    structs = parse_structs(src)
    fns = parse_functions(src)

    out = [
        "def checkedMulU32 (a b : UInt32) : Option UInt32 :=",
        "  let p : Nat := a.toNat * b.toNat",
        "  if p < UInt32.size then some (UInt32.ofNat p) else none",
        "",
        "def checkedAddU32 (a b : UInt32) : Option UInt32 :=",
        "  let s : Nat := a.toNat + b.toNat",
        "  if s < UInt32.size then some (UInt32.ofNat s) else none",
        "",
    ]

    for ename, variants in enums:
        out.append(f"inductive {ename} where")
        for v in variants:
            out.append(f"  | {v}")
        out.append("  deriving DecidableEq, Repr, BEq")
        out.append("")
        out.append(f"instance : Inhabited {ename} := ⟨{ename}.{variants[0]}⟩")
        out.append("")
        out.append(f"def {ename}.toNat : {ename} → Nat")
        for idx, v in enumerate(variants):
            out.append(f"  | .{v} => {idx}")
        out.append("")

    for sname, fields in structs:
        out.append(f"structure {sname} where")
        for fname, ftype in fields:
            out.append(f"  {fname} : {fmx_type_to_lean(ftype)}")
        out.append("  deriving DecidableEq, Repr, BEq")
        out.append("")
        defaults = ", ".join(f"{fname} := default" for fname, _ in fields)
        out.append(f"instance : Inhabited {sname} := ⟨{{ {defaults} }}⟩")
        out.append("")

    for fname, params, ret_type, body in fns:
        sig_params = " ".join(f"({p} : {fmx_type_to_lean(t)})" for p, t in params)
        lean_body = translate_block_to_lean(split_top_stmts(body), indent=2)
        out.append(f"def {fname} {sig_params} : {fmx_type_to_lean(ret_type)} :=")
        out.append(lean_body)
        out.append("")

    return "\n".join(out).rstrip() + "\n"


def main() -> int:
    ap = argparse.ArgumentParser(description="Extract or check Lean 4 model from pure-Fermix source.")
    ap.add_argument("fmx_source", type=Path)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sync", type=Path, help="Update extracted block in target Lean file")
    mode.add_argument("--check", type=Path, help="Verify target Lean file matches extracted block")
    args = ap.parse_args()

    extracted = generate_extracted_block(args.fmx_source)
    target = args.sync or args.check
    text = target.read_text(encoding="utf-8")

    b_idx = text.find(BEGIN_MARKER)
    e_idx = text.find(END_MARKER)
    if b_idx < 0 or e_idx < 0 or e_idx <= b_idx:
        print(f"ERROR: missing `{BEGIN_MARKER}` / `{END_MARKER}` markers in {target}", file=sys.stderr)
        return 2

    current = text[b_idx + len(BEGIN_MARKER) : e_idx].strip() + "\n"
    if args.check:
        if current != extracted:
            print(f"ERROR: {target} extracted block drifted from {args.fmx_source}!", file=sys.stderr)
            return 1
        print(f"[PASS] {target} extracted block is 1:1 synced with {args.fmx_source}")
        return 0

    new_text = (
        text[: b_idx + len(BEGIN_MARKER)]
        + "\n\n"
        + extracted
        + "\n"
        + text[e_idx:]
    )
    target.write_text(new_text, encoding="utf-8")
    print(f"[SYNC] updated extracted block in {target} from {args.fmx_source}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
