#!/usr/bin/env python3
"""S15-18: drop `Funext` where `Univalence` is also bound, which gives it.

A mechanical change (docs/process/entry/mechanical-change.md). The batch
that finishes S15-18 deletes this script; git history keeps it.

A batch runs, after `make`: `about before.json` on its directories,
`rewrite`, `funext-only before.json` piped to `give`, then the build,
fixing what it reports, then `about after.json` and `compare`.

  rewrite [--dry-run] DIR_OR_FILE...
      Remove the Funext binder from every section `Context` whose section
      (nested sections included) names `Univalence` in code, deleting a
      `Context` left empty, and from the binders of every declaration that
      also binds `Univalence`. Prints, per file, the binders removed and the
      declarations to watch: those of an edited section that bind no
      `Univalence` and whose proof uses `refine`, which can leave a missing
      `Funext` as a goal ("2 goals are focused") instead of failing.

  about OUT.json DIR_OR_FILE...
      Run `About` on every named declaration of the files, against the
      current `_build`, and store the output per declaration.

  funext-only BEFORE.json DIR_OR_FILE...
      List, as FILE:NAME, the declarations of the files that took `Funext`
      but not `Univalence` before: each needs its own `` `{Funext} `` once
      its section's is gone (a build finds them one per file per run).

  give FILE:NAME...
      Give each named declaration its own `` `{Funext} ``, after its
      name, unless its header already binds one.

  compare BEFORE.json AFTER.json
      Sort declarations into identical, differing only by the dropped
      Funext binder, and others to read by eye; list those that name
      `Univalence` after but not before, and those that still take both.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

FUNEXT_BINDER = re.compile(r"`?\{\s*(?:\w+\s*:\s*)?Funext\s*\}")


def binder_span(text, a, b):
    """The span to delete for the binder text[a:b], with its spacing.

    A binder that opens its line takes the spaces after it (and the whole
    line, if nothing else is on it); any other takes the spaces before it.
    """
    ls = text.rfind("\n", 0, a) + 1
    if text[ls:a].strip() == "":
        while b < len(text) and text[b] in " \t":
            b += 1
        if b == len(text) or text[b] == "\n":
            return ls, min(b + 1, len(text))
        return a, b
    while a > ls and text[a - 1] in " \t":
        a -= 1
    return a, b
DECL_KW = (
    "Lemma|Theorem|Corollary|Proposition|Fact|Remark|Example|Definition|"
    "Fixpoint|CoFixpoint|Instance|Let|Program Definition|Program Fixpoint|"
    "Program Instance|Record|Structure|Class|Inductive|CoInductive|Equations"
)
DECL_RE = re.compile(
    r"^\s*(?:#\[[^\]]*\]\s*)*(?:(?:Local|Global|Polymorphic|Monomorphic|"
    r"Program)\s+)*(" + DECL_KW + r")\b\s*([A-Za-z_][\w']*)?"
)
CONTEXT_RE = re.compile(r"^\s*(?:#\[[^\]]*\]\s*)*Context\b")
SECTION_RE = re.compile(r"^\s*Section\s+([\w']+)\s*\.\s*$")
MODULE_RE = re.compile(r"^\s*Module\s+(?!Import\b|Export\b|Type\b)([\w']+)\s*\.\s*$")
END_RE = re.compile(r"^\s*End\s+([\w']+)\s*\.\s*$")


def code_mask(text):
    """A copy of text with comments and strings blanked (newlines kept)."""
    out = list(text)
    i, depth, n = 0, 0, len(text)
    in_str = False
    while i < n:
        if in_str:
            if text[i] == '"':
                if i + 1 < n and text[i + 1] == '"':
                    out[i] = out[i + 1] = " "
                    i += 2
                    continue
                in_str = False
            if out[i] != "\n":
                out[i] = " "
            i += 1
        elif text.startswith("(*", i):
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth:
            if out[i] != "\n":
                out[i] = " "
            i += 1
        elif text[i] == '"':
            in_str = True
            out[i] = " "
            i += 1
        else:
            i += 1
    return "".join(out)


def sentences(code):
    """(start, end) spans of the sentences of masked code; end is after '.'."""
    spans, start, i, n = [], 0, 0, len(code)
    while i < n:
        if code[i] == "." and (i + 1 == n or code[i + 1].isspace()) and (
            i == 0 or code[i - 1] != "."
        ):
            spans.append((start, i + 1))
            start = i + 1
        i += 1
    return spans


def binder_end(code, s, e):
    """End of a declaration's binders: the first ':' or ':=' at depth 0."""
    depth = 0
    m = DECL_RE.match(code[s:e])
    i = s + (m.end() if m else 0)
    while i < e:
        c = code[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            depth -= 1
        elif c == ":" and depth == 0:
            return i
        elif c == "|" and depth == 0:
            return i
        i += 1
    return e


def analyse(text):
    code = code_mask(text)
    spans = sentences(code)
    # Section and module structure.
    stack = []  # (kind, name, start_index_in_spans)
    sections = []  # (first, last) sentence indices of each section
    prefix = []
    names = []  # (qualified suffix, kind, sentence index)
    for k, (s, e) in enumerate(spans):
        sent = code[s:e]
        m = SECTION_RE.match(sent)
        if m:
            stack.append(("S", m.group(1), k))
            continue
        m = MODULE_RE.match(sent)
        if m:
            stack.append(("M", m.group(1), k))
            prefix.append(m.group(1))
            continue
        m = END_RE.match(sent)
        if m and stack and stack[-1][1] == m.group(1):
            kind, _, k0 = stack.pop()
            if kind == "S":
                sections.append((k0, k))
            else:
                prefix.pop()
            continue
        m = DECL_RE.match(sent)
        if m and m.group(2):
            names.append((".".join(prefix + [m.group(2)]), m.group(1), k))
    return code, spans, sections, names


def binds_ua(code, s, e):
    return re.search(r"\bUnivalence\b", code[s:binder_end(code, s, e)])


def rewrite_text(text):
    code, spans, sections, names = analyse(text)
    ua_sections = [
        (a, b) for (a, b) in sections
        if any(re.search(r"\bUnivalence\b", code[spans[k][0]:spans[k][1]])
               for k in range(a, b))
    ]
    in_ua = set()
    for a, b in ua_sections:
        in_ua.update(range(a, b + 1))
    edits = []  # (start, end, replacement)
    removed = []
    for k, (s, e) in enumerate(spans):
        sent = code[s:e]
        if CONTEXT_RE.match(sent) and k in in_ua:
            ms = list(FUNEXT_BINDER.finditer(sent))
            if not ms:
                continue
            rest = FUNEXT_BINDER.sub("", sent)
            if re.fullmatch(r"\s*(?:#\[[^\]]*\]\s*)*Context\s*\.", rest):
                # Delete the whole sentence, and its line if left blank.
                ls = text.rfind("\n", 0, s + len(sent) - len(sent.lstrip())) + 1
                le = text.find("\n", e)
                le = len(text) if le < 0 else le + 1
                if text[ls:s].strip() == "" and text[e:le].strip() == "":
                    # Keep one blank line where the Context sat between two.
                    nx = text.find("\n", le)
                    if (ls >= 2 and text[ls - 2] == "\n" and nx >= 0
                            and text[le:nx].strip() == ""):
                        le = nx + 1
                    edits.append((ls, le, ""))
                else:
                    edits.append((s + len(sent) - len(sent.lstrip()), e, ""))
            else:
                for m in ms:
                    a, b = binder_span(text, s + m.start(), s + m.end())
                    edits.append((a, b, ""))
            removed.append(("Context", line_of(text, s), len(ms)))
        elif DECL_RE.match(sent) and binds_ua(code, s, e):
            be = binder_end(code, s, e)
            for m in FUNEXT_BINDER.finditer(code, s, be):
                a, b = binder_span(text, m.start(), m.end())
                edits.append((a, b, ""))
                name = DECL_RE.match(sent).group(2) or "(anonymous)"
                removed.append((name, line_of(text, s), 1))
    # Declarations to watch: in an edited section, no Univalence, refine.
    edited_sections = [
        (a, b) for (a, b) in ua_sections
        if any(spans[a][0] <= x[0] < spans[b][1] for x in edits)
    ]
    watch = []
    for qual, kw, k in names:
        if not any(a <= k <= b for a, b in edited_sections):
            continue
        s, e = spans[k]
        if binds_ua(code, s, e) or any(
                a <= k <= b and any(
                    CONTEXT_RE.match(code[spans[j][0]:spans[j][1]])
                    and re.search(r"\bUnivalence\b",
                                  code[spans[j][0]:spans[j][1]])
                    for j in range(a, k))
                for a, b in edited_sections):
            continue
        # The proof: sentences up to the next declaration or section end.
        nxt = [kk for (_, _, kk) in names if kk > k]
        stop = min(nxt + [b for a, b in edited_sections if a <= k <= b])
        body = code[s:spans[stop - 1][1]] if stop > k else code[s:e]
        if re.search(r"\brefine\b", body):
            watch.append((qual, line_of(text, s)))
    for a, b, r in sorted(edits, reverse=True):
        text = text[:a] + r + text[b:]
    return text, removed, watch


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def files_of(args):
    out = []
    for a in args:
        if os.path.isdir(a):
            for d, _, fs in os.walk(a):
                out += [os.path.join(d, f) for f in fs if f.endswith(".v")]
        else:
            out.append(a)
    return sorted(out)


def cmd_rewrite(args):
    dry = "--dry-run" in args
    args = [a for a in args if a != "--dry-run"]
    nfiles = nbind = 0
    for f in files_of(args):
        with open(f) as h:
            text = h.read()
        new, removed, watch = rewrite_text(text)
        if new == text:
            continue
        nfiles += 1
        nbind += sum(r[2] for r in removed)
        print(f"{f}: " + ", ".join(f"{r[0]}@{r[1]}" for r in removed))
        for q, ln in watch:
            print(f"  watch (refine, no Univalence): {q}@{ln}")
        if not dry:
            with open(f, "w") as h:
                h.write(new)
    print(f"{nfiles} files, {nbind} Funext binders removed")


def module_of(f):
    rel = os.path.relpath(os.path.abspath(f), os.path.join(ROOT, "theories"))
    return "Quince." + rel[:-2].replace(os.sep, ".")


def cmd_about(args):
    out, files = args[0], files_of(args[1:])
    lines, keys = [], []
    for f in files:
        with open(f) as h:
            _, _, _, names = analyse(h.read())
        mod = module_of(f)
        lines.append(f"Require {mod}.")
        for qual, _, _ in names:
            key = f"{mod}.{qual}"
            if key in keys:
                continue
            keys.append(key)
            lines.append(f"Locate MARK__{len(keys) - 1}.")
            lines.append(f"About {key}.")
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "AboutDump.v")
        with open(src, "w") as h:
            h.write("\n".join(lines) + "\n")
        cmd = ["timeout", "300", "opam", "exec", f"--switch={ROOT}", "--",
               "rocq", "compile", "-R",
               os.path.join(ROOT, "_build/default/theories"), "Quince",
               "-noinit", "-indices-matter", src]
        res = subprocess.run(cmd, capture_output=True, text=True, cwd=d)
    if res.returncode != 0:
        sys.exit("about: rocq compile failed:\n" + res.stderr[-2000:])
    parts = re.split(r"No object of basename MARK__(\d+)\n", res.stdout)
    table = {}
    for i in range(1, len(parts), 2):
        body = parts[i + 1]
        body = body.split("\nExpands to")[0].split("\nDeclared in")[0]
        table[keys[int(parts[i])]] = body.strip()
    with open(out, "w") as h:
        json.dump(table, h, indent=0, sort_keys=True)
    print(f"{len(table)} declarations of {len(files)} files")


def cmd_funext_only(args):
    with open(args[0]) as h:
        before = json.load(h)
    for f in files_of(args[1:]):
        mod = module_of(f) + "."
        for k, v in sorted(before.items()):
            sig = v.split("\n\n")[0]
            if (k.startswith(mod) and re.search(r"\bFunext\b", sig)
                    and "Univalence" not in sig):
                print(f"{f}:{k[len(mod):].split('.')[-1]}")


def cmd_give(args):
    for a in args:
        f, name = a.rsplit(":", 1)
        with open(f) as h:
            text = h.read()
        code = code_mask(text)
        for s, e in sentences(code):
            m = DECL_RE.match(code[s:e])
            if m and m.group(2) == name:
                if FUNEXT_BINDER.search(code, s, binder_end(code, s, e)):
                    print(f"{a}: binds Funext already")
                else:
                    at = s + m.end(2)
                    text = text[:at] + " `{Funext}" + text[at:]
                break
        else:
            print(f"{a}: not found")
            continue
        with open(f, "w") as h:
            h.write(text)


def normalise(body, drop_funext):
    body = re.sub(r"@\{[^}]*\}", "", body)
    if drop_funext:
        m = re.search(r"\{(\w+) : (?:[\w.]*\.)?Funext\}\s*", body)
        if m:
            body = body[:m.start()] + body[m.end():]
        body = re.sub(r"(?:[\w.]*\.)?Funext ->\s*", "", body)
    # Binder names shift when one is dropped, and an unused binder prints
    # as "_": compare the statement with names erased, without the
    # Arguments line (order and implicit status are a pass, owner
    # 2026-11-20).
    body = re.sub(r"\nArguments [^\n]*(?:\n  [^\n]*)*", "", body)
    body = re.sub(r"\{[\w']+ : ", "{_ : ", body)
    return re.sub(r"\s+", " ", body).replace(" ,", ",").strip()


def tokens(body, drop_funext):
    """The statement's tokens as a multiset: equal when only order differs."""
    return sorted(normalise(body, drop_funext).replace(",", " ").split())


def cmd_compare(args):
    with open(args[0]) as h:
        before = json.load(h)
    with open(args[1]) as h:
        after = json.load(h)
    same, dropped, other, gained, both, missing = [], [], [], [], [], []
    reordered, twice = [], []
    for k in sorted(before):
        if k not in after:
            missing.append(k)
            continue
        b, a = (re.sub(r"\n(?:(?:Declared in\s+)?library [^\n]*"
                       r"|\s*Quince\.[\w.']+(?=\n|$))", "",
                       x.split("\nDeclared in")[0]
                       .split("\nExpands to")[0]).strip()
                for x in (before[k], after[k]))
        if b == a:
            same.append(k)
        elif normalise(b, True) == normalise(a, False):
            dropped.append(k)
        elif tokens(a, False) in (tokens(b, False), tokens(b, True)):
            reordered.append(k)
        else:
            other.append(k)
        sig_b = b.split("\n\n")[0]
        sig_a = a.split("\n\n")[0]
        if "Univalence" in sig_a and "Univalence" not in sig_b:
            gained.append(k)
        if "Univalence" in sig_a and re.search(r"\bFunext\b", sig_a):
            both.append(k)
        if (len(re.findall(r"\bFunext\}", sig_a))
                > len(re.findall(r"\bFunext\}", sig_b))):
            twice.append(k)
    print(f"identical {len(same)}, only the Funext binder {len(dropped)}, "
          f"only binder order (a pass) {len(reordered)}, "
          f"other {len(other)}, missing after {len(missing)}")
    for title, xs in (("other (read by eye)", other),
                      ("Univalence after, not before", gained),
                      ("Funext and Univalence after", both),
                      ("more Funext binders after", twice),
                      ("missing after", missing)):
        if xs:
            print(f"{title}:")
            for x in xs:
                print("  " + x)


if __name__ == "__main__":
    cmd, rest = sys.argv[1], sys.argv[2:]
    {"rewrite": cmd_rewrite, "about": cmd_about,
     "funext-only": cmd_funext_only, "give": cmd_give,
     "compare": cmd_compare}[cmd](rest)
