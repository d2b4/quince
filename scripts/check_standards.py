#!/usr/bin/env python3
"""Mechanical checks for docs/standards/.

Each check names the standard it enforces. A failure is printed to
stderr as "standards: ..." and makes the exit status 1; a warning is
printed but does not fail. With no failure the last line, on stdout,
counts the files checked. Standard library only.

Usage: check_standards.py [ROOT]   (ROOT defaults to the repository)

Until 2026-10-20 this was scripts/check_standards.sh with a gawk pass;
the rules and the text of every message are unchanged, and so is the
order of the output. scripts/test_check_standards.py runs it on the
fixtures in scripts/tests/standards/, one per rule.
"""

import glob
import os
import re
import subprocess
import sys

MAX_LINES = 250
# Files allowed to declare axioms (standards: proofs.md, "Axioms"): none
# since 2026-11-18, when Reals/Axioms and Reals/Completeness, the reals'
# ten axioms, became re-exports of the Dedekind cuts (Reals/Dedekind).
AXIOM_FILES = []
# License names a file header may declare (standards: licensing.md).
LICENSE_ALLOWED = r"MIT|CC BY-SA 4\.0|UniMath license|BSD 2-clause|Apache-2\.0"
# No file imports from Rocq's standard library (standards:
# imports-and-layers.md; the allow-list of ring and field modules went
# 2026-11-18, when no file used it).

# Layer rule (standards: imports-and-layers.md): every layer may import
# HoTT, Hierarchy and its own directory; LAYER_IMPORTS lists the other
# Quince directories each one may import. Experiments is not checked
# here; StatsBook is, since 2026-11-20 (owner). A layer that may import Analysis may also import
# Numbers/Linarith, and no other file of Numbers (since 2026-10-18).
LAYER_IMPORTS = {
    "Hierarchy": "", "Reals": "Combinatorics Numbers", "Combinatorics": "", "OrderTheory": "", "Categories": "Combinatorics",
    "Numbers": "Combinatorics",
    "Analysis": "Combinatorics Reals Algebra LinearAlgebra",
    "Algebra": "Combinatorics Numbers OrderTheory Categories",
    "NumberTheory": "Combinatorics Numbers Algebra",
    "LinearAlgebra": "Combinatorics Reals Algebra",
    "Topology": "Combinatorics Reals Analysis Algebra LinearAlgebra Categories",
    "Measure": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology",
    "Probability": "Combinatorics Reals Analysis Topology Measure",
    "Statistics": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Optimization Complex Fourier",
    "Optimization": "Reals Analysis Algebra LinearAlgebra Topology Measure Probability",
    "MDP": "Combinatorics Reals Analysis LinearAlgebra Topology Measure Probability Optimization",
    "Learning": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Optimization",
    "Tensor": "Combinatorics Reals Analysis Algebra LinearAlgebra",
    "DeepLearning": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Optimization Learning Tensor",
    "TypeTheory": "Combinatorics OrderTheory Categories",
    "Complex": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology",
    "Functional": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Tensor Complex",
    "Differential": "Combinatorics Reals Analysis Algebra LinearAlgebra Categories Topology Measure Tensor Functional",
    "Fourier": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Complex Functional",
    "PDE": "Combinatorics Reals Analysis Algebra LinearAlgebra Topology Measure Probability Complex Functional Differential Fourier",
    "Synthetic": "Combinatorics Numbers Algebra Categories",
    "SyntheticHomotopy": "Combinatorics Numbers Algebra Categories",
    "AnalyticCombinatorics": "Combinatorics Numbers Algebra NumberTheory Reals Analysis LinearAlgebra Topology Measure Probability Complex Statistics",
    "Complexity": "Combinatorics Numbers Reals Analysis Algebra Topology Categories TypeTheory",
    "Logic": "Combinatorics OrderTheory Categories TypeTheory",
    "StatsBook": "Combinatorics Reals Analysis",
}

# Kernel line (standards: kernel.md): the top-level directories, or root
# modules, of Coq-HoTT that a Quince file may import.
KERNEL_MODULES = (
    "Basics|Types|Tactics|Axioms|Metatheory|Truncations|HIT|Colimits|Limits|Diagrams|"
    "Modalities|Cubical|Universes|Equiv|Pointed|Homotopy|Spectra|Spaces|Utf8|Utf8Minimal|"
    "HFiber|EquivGroupoids|ExcludedMiddle|Extensions|Factorization|Functorish|Idempotents|"
    "Projective"
)
# Modules under a kernel directory that are re-proved all the same
# (kernel.md: the split of Homotopy, owner decision of 2026-10-22), as
# paths below HoTT/; a module's subdirectory goes with it.
REPROVE_MODULES = (
    "Homotopy/(HomotopyGroup|ClassifyingSpace|EMSpace|Hopf|PiSpheres|WhiteheadsPrinciple|Bouquet)"
)
DEPS_FILE = "_build/default/theories/.Quince.theory.d"
# Kernel modules outside the closed core (kernel.md, owner decision of
# 2026-10-23), written by scripts/kernel_core.py: module, lines, Quince's
# use. A Quince file may import a listed module only while it is marked
# "imported"; a module so marked that no file imports is stale.
OUTSIDE_CORE = "scripts/kernel_outside_core.txt"

# Concept-map rows and Sources cells (docs/concept-map.md, preamble).
MAX_MAP_ROW = 500
# The states a node may be in (docs/concept-map.md, preamble).
MAP_STATES = {"present", "partial", "defect", "absent"}

# The source ledger (docs/sources/ledger.md): its index, the files it
# lists, and the notices a ported file's License line names.
LEDGER_INDEX = "docs/sources/ledger.md"

# One name, one statement (standards: naming.md).
DECL_KW = (
    "Lemma|Theorem|Definition|Fixpoint|CoFixpoint|Corollary|Proposition|Fact|Remark|"
    "Example|Instance|Class|Record|Structure|Inductive|CoInductive|Variant|Ltac|Axiom|"
    "Parameter"
)
DUP_ALLOWED = "scripts/duplicate_names.txt"

# One structure, one definition (standards: hierarchy.md).
STRUCT_ALLOWED = "scripts/duplicate_structures.txt"
STRUCT_RE = re.compile(
    r"(?:^|(?<=\.)\s)\s*(?:#\[[^\]]*\]\s*)*(?:(?:Global|Polymorphic|Monomorphic|Cumulative"
    r"|NonCumulative|Local)\s+)*(?:Class|Record|Structure)\s+(?P<name>[A-Za-z_][\w']*)", re.M)
IDENT_RE = re.compile(r"[A-Za-z_][\w']*")

# The carrier is an explicit parameter (standards: hierarchy.md).
PACKED_ALLOWED = "scripts/packed_carriers.txt"
SORT_RE = re.compile(r"(?:Type|Set|HSet|hSet|Type0|Type1)(?:@\{[^}]*\})?")
RELATION_RE = re.compile(r"<~>|<->|<>|<=|>=|≤|≥|≪|⊑|<|>|=")

# What grep's [[:space:]] matches in a UTF-8 locale.
SPACE = "[ \t\n\r\x0b\x0c  -  -    　]"

DECL_PRE = SPACE + r"*(#\[[^\]]*\]" + SPACE + r"*)*((Global|Polymorphic|Monomorphic|Program)" + SPACE + "+)*"
DECL_RE = re.compile(
    r"^" + DECL_PRE + "(" + DECL_KW + ")" + SPACE + r"+(?P<name>[A-Za-z_][A-Za-z0-9_']*)")
LOCAL_ATTR_RE = re.compile(r"^" + SPACE + r"*#\[[^\]]*local")

DEFINED_RE = re.compile(r"\bDefined\.")
DEFINED_COMMENT_RE = re.compile(r"Defined\." + SPACE + r"*\(\*")
ADMITTED_RE = re.compile(r"^ *Admitted\.")
PRE_QUINCE_RE = re.compile(r"theory_hott|stats_book/|y20[0-9][0-9]/m[0-9]")
# An assumption declared without proof, with any attribute or prefix
# (`Monomorphic Axiom`, `#[local] Parameter`), on comment-stripped text
# (review of 2026-11-18).
AXIOM_RE = re.compile(
    r"^[ \t]*(#\[[^\]]*\][ \t]*)?"
    r"((Local|Global|Monomorphic|Polymorphic|Cumulative|NonCumulative|Private)\s+)*"
    r"(Axioms?|Parameters?|Conjectures?)\s", re.M)
TRAILING_RE = re.compile(SPACE + r"+$")
LICENSE_RE = re.compile(r"^ *License: (" + LICENSE_ALLOWED + ")")
APACHE_RE = re.compile(r"^ *License: Apache-2\.0")
NOTICE_RE = re.compile(r"docs/sources/licenses/[A-Za-z0-9._-]+")
CHANGES_RE = re.compile(r"^ *Changes:")
CC_RE = re.compile(r"License: CC BY-SA 4.0")
# A Stdlib import in either form, its words on one line or several
# (review of 2026-11-18), on comment-stripped text.
STDLIB_RE = re.compile(
    r"^\s*(From\s+(Stdlib|Coq|Corelib)\s+Require\b"
    r"|Require\s+((Import|Export)\s+)?(Stdlib|Coq|Corelib)\.)", re.M)
SENTENCE_END_RE = re.compile(r"\.(\s|$)")
# A line that starts an import command, up to its first module name
# (standards: imports-and-layers.md, "One module per import line").
IMPORT_RE = re.compile(r"^\s*(?:From\s+\S+\s+)?(?:Require\s+(?:Import|Export)|Require"
                       r"|(?:(?:Local|Global)\s+)?(?:Import|Export))(?=\s|$)")
# A global instance (standards: hierarchy.md, "Instances are exported").
GLOBAL_INSTANCE_RE = re.compile(r"^\s*(?:#\[[^\]]*\bglobal\b[^\]]*\]\s*|Global\s+)"
                                r"(?:Program\s+)?(?:Existing\s+)?Instances?\b")
HUNK_RE = re.compile(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@")


def strip_comments(text):
    """The text with every (* ... *) comment, nested ones included,
    removed, and strings left alone."""
    out, depth, i, n, in_string = [], 0, 0, len(text), False
    while i < n:
        c = text[i]
        if depth == 0 and c == '"':
            in_string = not in_string
        if not in_string and text.startswith("(*", i):
            depth, i = depth + 1, i + 2
            continue
        if depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
            continue
        if depth == 0:
            out.append(c)
        i += 1
    return "".join(out)


def split_top(text, sep):
    """text split at each sep outside parentheses and braces."""
    parts, depth, cur = [], 0, ""
    for c in text:
        depth += (c in "({[") - (c in ")}]")
        if c == sep and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += c
    return parts + [cur]


def structure_fields(text):
    """(kind, name, params, fields) for each Class, Record or Structure
    of text, comments stripped, with a braced field list; each field is
    (name, type), the type keeping its leading :, :> or ::."""
    text = strip_comments(text)
    found = []
    for m in STRUCT_RE.finditer(text):
        assign = text.find(":=", m.end())
        stop = text.find(".", m.end())
        while stop >= 0 and stop + 1 < len(text) and not text[stop + 1].isspace():
            stop = text.find(".", stop + 1)
        if assign < 0 or (0 <= stop < assign):
            continue
        params = text[m.end():assign]
        rest = text[assign + 2:]
        k = re.match(r"\s*(?:[A-Za-z_][\w']*\s*)?\{", rest)
        if not k:
            continue
        depth, j = 0, k.end() - 1
        for j in range(k.end() - 1, len(rest)):
            depth += (rest[j] == "{") - (rest[j] == "}")
            if depth == 0:
                break
        fields = []
        for fld in split_top(rest[k.end():j], ";"):
            fm = re.match(r"\s*([A-Za-z_][\w']*)\s*(.*)$", fld, re.S)
            if fm:
                fields.append((fm.group(1), fm.group(2).strip()))
        kind = m.group(0).split()[-2]
        found.append((kind, m.group("name"), params, fields))
    return found


def top_level(s):
    """s with everything inside parentheses, braces and brackets removed."""
    out, depth = [], 0
    for c in s:
        if c in ")}]":
            depth -= 1
        elif depth == 0:
            out.append(c)
        if c in "({[":
            depth += 1
    return "".join(out)


def is_law(ftype):
    """Whether a field type states a law: its conclusion, after any
    binders and premises, relates two terms by =, <>, an order or an
    equivalence at the top level. Instance fields (::) are classes."""
    if ftype.startswith("::"):
        return False
    t = top_level(re.sub(r"^(:>|:)", "", ftype))
    t = t.split(",")[-1].split("->")[-1]
    return bool(RELATION_RE.search(t))


def packed_carriers(text):
    """(name, why) for each structure of text that packs a carrier where
    a parameter would do: a Class with a field that is a type, or a
    Record or Structure with such a field and a law among its other
    fields, which belongs in a property class over the carrier."""
    found = []
    for kind, name, _, fields in structure_fields(text):
        sorts = [f for f, t in fields
                 if SORT_RE.fullmatch(re.sub(r"^(::|:>|:)", "", t).strip())]
        if not sorts:
            continue
        if kind == "Class":
            found.append((name, f"the class has the type field {sorts[0]}"))
            continue
        laws = [f for f, t in fields if f not in sorts and is_law(t)]
        if laws:
            found.append((name, f"beside the type field {sorts[0]} it states the law {laws[0]}"))
    return found


def structure_keys(text):
    """(name, key) for each Class, Record or Structure of text with a
    braced list of two or more fields. The key is the parameters and the
    sorted field types, each with the parameter and field names replaced
    by their positions and its whitespace collapsed."""
    found = []
    for _, name, params, fields in structure_fields(text):
        if len(fields) < 2:
            continue
        names = {}
        for b in re.findall(r"[({]\s*([^:(){}]+?)\s*:", params):
            for x in b.split():
                names.setdefault(x, f"P{len(names)}")
        for i, (f, _) in enumerate(fields):
            names.setdefault(f, f"F{i}")

        def norm(s):
            s = IDENT_RE.sub(lambda w: names.get(w.group(0), w.group(0)), s)
            return " ".join(re.sub(r"^(::|:>|:)", ":", s.strip()).split())
        key = (norm(params), tuple(sorted(norm(t) for _, t in fields)))
        found.append((name, key))
    return found


class Checker:
    def __init__(self, root):
        self.root = root
        self.status = 0

    def report(self, msg):
        print("standards: " + msg, file=sys.stderr, flush=True)
        self.status = 1

    def warn(self, msg):
        print("standards: warning: " + msg, file=sys.stderr, flush=True)

    def path(self, rel):
        return os.path.join(self.root, rel)

    def read_lines(self, rel):
        """The file's lines without their newlines, and its newline count."""
        with open(self.path(rel), encoding="utf-8", errors="surrogateescape", newline="") as h:
            text = h.read()
        lines = text.split("\n")
        if text.endswith("\n") or text == "":
            lines.pop()
        return lines, text.count("\n")

    def vfiles(self):
        found = []
        for d, _, names in os.walk(self.path("theories")):
            for n in names:
                if n.endswith(".v"):
                    found.append(os.path.relpath(os.path.join(d, n), self.root))
        return sorted(found)

    # Per-file checks, in the order their findings are printed.
    def check_file(self, f, lines, count):
        # Line 1 opens a (** ... *) docstring (standards: file-layout.md).
        if not (lines and lines[0].startswith("(**")):
            self.report(f"{f} does not start with a (** ... *) docstring")
        # File size guideline, a warning only (standards: file-layout.md).
        if count > MAX_LINES:
            self.warn(f"{f} has {count} lines (guideline {MAX_LINES}; split by subject, never compress)")
        # Every Defined. says why it stays transparent, in a comment on
        # its line (standards: proofs.md, since 2026-10-20).
        for i, line in enumerate(lines, 1):
            if DEFINED_RE.search(line) and not DEFINED_COMMENT_RE.search(line):
                self.report(f"{f}:{i} ends a proof in Defined. with no comment saying why it stays transparent (use Qed., or add (* computes: ... *) or (* data: ... *))")
        # No Admitted on main; a deliberate stub carries the marker (standards: proofs.md).
        if any(ADMITTED_RE.search(l) for l in lines) and not any("TODO: stuck" in l for l in lines):
            self.report(f"{f} uses Admitted without a 'TODO: stuck' marker")
        # No pre-Quince locations in headers or imports (stale provenance).
        if any(PRE_QUINCE_RE.search(l) for l in lines):
            self.report(f"{f} names a pre-Quince location")
        code = strip_comments("\n".join(lines))
        # No Stdlib import, in either form.
        for m in STDLIB_RE.finditer(code):
            end = SENTENCE_END_RE.search(code, m.start(1))
            sentence = code[m.start(1):end.start() + 1 if end else len(code)]
            self.report(f"{f} imports from Rocq's standard library: {' '.join(sentence.split())}")
        # Axioms only in allow-listed files.
        if AXIOM_RE.search(code) and f not in AXIOM_FILES:
            self.report(f"{f} declares an Axiom, Parameter or Conjecture but is not in the axiom allow-list")
        # No trailing whitespace.
        if any(TRAILING_RE.search(l) for l in lines):
            self.report(f"{f} has trailing whitespace")
        # The header runs to the first line with "*)", that line included;
        # a file with no "*)" has no header.
        end = next((i for i, l in enumerate(lines) if "*)" in l), None)
        header = lines[:end + 1] if end is not None else []
        # License line in the header, from the allow-list (standards: licensing.md).
        if not any(LICENSE_RE.search(l) for l in header):
            self.report(f"{f} header has no 'License:' line naming one of: {LICENSE_ALLOWED}")
        # Apache-2.0 files name an existing notice and say what changed (standards: licensing.md).
        if any(APACHE_RE.search(l) for l in header):
            notice = next((m.group(0) for l in header for m in [NOTICE_RE.search(l)] if m), "")
            if notice.endswith("."):
                notice = notice[:-1]
            if not (notice and os.path.isfile(self.path(notice))):
                self.report(f"{f} is Apache-2.0 but its header names no existing notice in docs/sources/licenses/")
            if not any(CHANGES_RE.search(l) for l in header):
                self.report(f"{f} is Apache-2.0 but its header has no 'Changes:' line")
        # The header names its layer, the file's theories/ subdirectory,
        # and the project files it depends on (standards: file-layout.md,
        # item 3, since 2026-10-21). A file directly under theories/ has
        # no subdirectory, and any Layer: line does.
        if lines and lines[0].startswith("(**") and header:
            m = re.match(r"^theories/([A-Za-z]+)/", f)
            layer = re.escape(m.group(1)) + r"\b" if m else r"\S"
            if not any(re.match(r"^\s*(\(\*\*\s*)?Layer: " + layer, l) for l in header):
                want = f"Layer: {m.group(1)}" if m else "Layer:"
                self.report(f"{f} header has no '{want}' line naming its layer")
        # Share-alike directories: every file carries that directory's license.
        if f.startswith("theories/StatsBook/") and not any(CC_RE.search(l) for l in header):
            self.report(f"{f} is in theories/StatsBook (CC BY-SA 4.0) but its header says otherwise")

    def layer_findings(self, f, lines):
        m = re.match(r"^theories/([A-Za-z]+)/", f)
        own = m.group(1) if m else f
        if own not in LAYER_IMPORTS:
            return
        allowed = " " + LAYER_IMPORTS[own] + " "
        for line in lines:
            if not line.startswith("From Quince."):
                continue
            m = re.match(r"^From Quince\.([A-Za-z]+)", line)
            d = m.group(1) if m else line
            if (d == "Numbers" and own != "Numbers"
                    and (own == "Analysis" or " Analysis " in allowed)
                    and " Numbers " not in allowed):
                mods = re.sub(r"^From Quince\.Numbers Require (Import |Export )?", "", line, count=1)
                mods = re.sub(r"\.$", "", mods)
                if mods != "Linarith":
                    self.report(f"{f} (layer {own}) imports Quince.Numbers modules other than Linarith")
                continue
            if d != own and d != "Hierarchy" and " " + d + " " not in allowed:
                self.report(f"{f} (layer {own}) imports from Quince.{d}")

    def check_kernel(self, vfiles):
        # The imports are read as dune resolved them, from the dependency
        # file of the theory: each HoTT dependency, a .vo under
        # user-contrib/HoTT/, is classified by its top-level directory
        # there or, for a module at the root, its own name, unless it is
        # one of REPROVE_MODULES or below one. Only that path suffix is
        # matched. The dependency file is internal to dune, so a
        # missing or empty file, or a source under theories/ with no entry,
        # is a failure rather than a silent pass; `make verify` builds
        # before it checks.
        deps = self.path(DEPS_FILE)
        if not (os.path.isfile(deps) and os.path.getsize(deps) > 0):
            self.report(f"kernel-line check: {DEPS_FILE} is missing or empty (run dune build first)")
            return
        kernel = re.compile("^(" + KERNEL_MODULES + ")$")
        moved = re.compile("^(" + REPROVE_MODULES + ")(/|$)")
        outside = {}
        if os.path.isfile(self.path(OUTSIDE_CORE)):
            for row in self.read_lines(OUTSIDE_CORE)[0]:
                cols = row.split("\t")
                if not row.startswith("#") and len(cols) >= 3:
                    outside[cols[0]] = cols[2]
        else:
            self.report(f"kernel-line check: {OUTSIDE_CORE} is missing (run scripts/kernel_core.py --write)")
        seen, above, used = set(), {}, set()
        with open(deps, encoding="utf-8", errors="surrogateescape") as h:
            for line in h:
                fields = line.split()
                if not fields or not fields[0].endswith(".vo"):
                    continue
                src = fields[0][:-3]
                seen.add(src)
                for dep in fields[1:]:
                    if not re.search(r"/user-contrib/HoTT/.*\.vo$", dep):
                        continue
                    mod = re.sub(r"\.vo$", "", re.sub(r".*/user-contrib/HoTT/", "", dep))
                    top = re.sub(r"/.*", "", mod)
                    m = moved.search(mod)
                    if mod in outside:
                        used.add(mod)
                    if mod in outside and outside[mod] != "imported":
                        above.setdefault(src, []).append("HoTT." + mod.replace("/", ".") + " (outside the closed core)")
                    elif m:
                        above.setdefault(src, []).append("HoTT." + m.group(1).replace("/", "."))
                    elif not kernel.search(top):
                        above.setdefault(src, []).append("HoTT." + top)
        if not seen:
            self.report(f"kernel-line check: {DEPS_FILE} has no dependency entries (run dune build first)")
            return
        for rel in sorted({v[len("theories/"):-2] for v in vfiles} - seen):
            self.report(f"kernel-line check: theories/{rel}.v has no entry in {DEPS_FILE} (run dune build first)")
        for src in sorted(above):
            mods = "".join(m + " " for m in sorted(set(above[src])))
            self.report(f"theories/{src}.v imports above the kernel line: {mods}")
        for mod in sorted(m for m, use in outside.items() if use == "imported" and m not in used):
            self.report(f"{OUTSIDE_CORE} marks {mod} imported, but no file imports it (mark it - or loaded)")

    def check_map_rows(self):
        # Concept-map rows stay short enough to compare with their
        # neighbours, and Sources cells name sources and files, not
        # declarations or proofs (docs/concept-map.md, preamble). A row or
        # Sources cell over MAX_MAP_ROW characters fails, in the map and in
        # its section files under docs/concept-map/ (since 2026-10-21).
        out = subprocess.run(["git", "ls-files", "docs/concept-map/*.md"], cwd=self.root,
                             capture_output=True, text=True, check=True).stdout
        for md in ["docs/concept-map.md"] + out.split():
            self.check_map_file(md)

    def check_map_file(self, md):
        # The map holds current state only (docs/concept-map.md, preamble):
        # a line starting "Last revised" fails, as does "was fixed" or
        # "Closed on" under "Known defects" or "Open foundation gaps", since
        # what changed belongs in commit messages (owner, 2026-10-31).
        lines, _ = self.read_lines(md)
        section = ""
        state_col = None
        for nr, row in enumerate(lines, 1):
            if row.startswith("## "):
                section = row
            if row.startswith("Last revised"):
                self.report(f"{md}:{nr} a \"Last revised\" line keeps the map's history, which git log holds")
            if (("Known defects" in section or "Open foundation gaps" in section)
                    and ("was fixed" in row or "Closed on" in row)):
                self.report(f"{md}:{nr} says what was fixed or closed; delete the entry instead, and let the commit message record it")
            if not row.startswith("|"):
                state_col = None
            if not row.startswith("| ") or row.startswith("| -"):
                continue
            if len(row) > MAX_MAP_ROW:
                self.report(f"{md}:{nr} row has {len(row)} characters (limit {MAX_MAP_ROW})")
            # The cells, splitting on | outside backticks.
            cells, cell, bt = [], "", False
            for c in row:
                if c == "`":
                    bt = not bt
                if c == "|" and not bt:
                    cells.append(cell.strip(" "))
                    cell = ""
                else:
                    cell += c
            cells = cells[1:]
            # A table whose header has a State cell holds one of the
            # four states in that column, and nothing else, since
            # selection reads it (review of 2026-11-18).
            if state_col is None and "State" in cells:
                state_col = cells.index("State")
            elif state_col is not None and state_col < len(cells) and cells[state_col] not in MAP_STATES:
                self.report(f"{md}:{nr} State cell is \"{cells[state_col][:60]}\", not one of {', '.join(sorted(MAP_STATES))}; files go in the Sources cell")
            last = cells[-1] if cells else ""
            if len(last) > MAX_MAP_ROW:
                self.report(f"{md}:{nr} Sources cell has {len(last)} characters (limit {MAX_MAP_ROW})")

    def check_tables(self):
        # Every row of a Markdown table has its header's cell count. GitHub
        # splits a row at every unescaped |, even inside a code span, so a
        # pipe in a cell is written \| (docs/concept-map.md, 2026-10-19 defect).
        out = subprocess.run(["git", "ls-files", "docs/*.md"], cwd=self.root,
                             capture_output=True, text=True, check=True).stdout
        for md in out.split():
            lines, _ = self.read_lines(md)
            cols = -1
            for nr, line in enumerate(lines, 1):
                if line.startswith("|"):
                    n = line.replace("\\|", "").count("|")
                    if cols < 0:
                        cols = n
                    elif n != cols:
                        self.report(f"{md}:{nr} table row has {n} unescaped pipes, header has {cols} (write a pipe in a cell as \\|)")
                else:
                    cols = -1

    def check_duplicates(self, files):
        # One name, one statement (standards: naming.md, since 2026-10-20):
        # a declaration name defined in two files fails unless
        # DUP_ALLOWED lists it, and a listed name no longer in two files
        # fails too. Local and #[local] declarations are not checked.
        where = {}
        for f, lines in files:
            for line in lines:
                m = DECL_RE.search(line)
                if m and not LOCAL_ATTR_RE.search(line):
                    where.setdefault(m.group("name"), set()).add(f)
        dups = {n: sorted(fs) for n, fs in where.items() if len(fs) > 1}
        allowed_lines, _ = self.read_lines(DUP_ALLOWED)
        allowed = sorted(l.split()[0] for l in allowed_lines
                         if not l.startswith("#") and l.split())
        for name in sorted(dups):
            if name not in allowed:
                self.report(f"{name} is declared in more than one file: {' '.join(dups[name])} (prove it once, or list it in {DUP_ALLOWED} with why the copies differ)")
        for name in allowed:
            if name not in dups:
                self.report(f"{DUP_ALLOWED} lists {name}, which is no longer declared in two files")

    def check_structures(self, files):
        # One structure, one definition (standards: hierarchy.md, since
        # 2026-10-21): two Class, Record or Structure declarations with a
        # braced field list of two or more fields fail when their
        # parameters and field types coincide, up to the names of the
        # parameters and fields, unless STRUCT_ALLOWED lists each of
        # them as file:Name; a listed one no longer in such a group fails
        # too. A single-field class is an operation class, whose name is
        # its meaning, and is not compared.
        groups = {}
        for f, lines in files:
            for name, key in structure_keys("\n".join(lines)):
                groups.setdefault(key, []).append(f"{f}:{name}")
        dups = sorted(sorted(v) for v in groups.values() if len(v) > 1)
        allowed_lines, _ = self.read_lines(STRUCT_ALLOWED)
        allowed = sorted(l.split()[0] for l in allowed_lines
                         if not l.startswith("#") and l.split())
        for group in dups:
            missing = [d for d in group if d not in allowed]
            if missing:
                self.report(f"structures with the same fields: {' '.join(group)} (define it once, or list each in {STRUCT_ALLOWED} with why they differ)")
        listed = {d for group in dups for d in group}
        for d in allowed:
            if d not in listed:
                self.report(f"{STRUCT_ALLOWED} lists {d}, which no longer has the fields of another structure")

    def check_packed(self, files):
        # The carrier is an explicit parameter (standards: hierarchy.md,
        # since 2026-10-21): a Class never has a field that is a type,
        # and a Record or Structure that has one states its laws through
        # a property class over that type, as a structure record does,
        # unless PACKED_ALLOWED lists it as file:Name with why; a listed
        # one that no longer packs fails too.
        found = {}
        for f, lines in files:
            for name, why in packed_carriers("\n".join(lines)):
                found[f"{f}:{name}"] = why
        allowed_lines, _ = self.read_lines(PACKED_ALLOWED)
        allowed = sorted(l.split()[0] for l in allowed_lines
                         if not l.startswith("#") and l.split())
        for d in sorted(found):
            if d not in allowed:
                self.report(f"{d} packs its carrier: {found[d]} (take the carrier as a parameter, put the laws in a property class over it, or list it in {PACKED_ALLOWED} with why)")
        for d in allowed:
            if d not in found:
                self.report(f"{PACKED_ALLOWED} lists {d}, which no longer packs a carrier")

    def check_ledger(self, files):
        # The ledger's tables are generated from the headers (owner,
        # 2026-11-20, evening: "The source ledger generated from the
        # headers", option (b)): every file under theories/ has a
        # Provenance line of the form scripts/ledger.py gives, and every
        # ledger file's table is the one scripts/ledger.py generates from
        # them. A ported file's License paragraph names the notice of its
        # source, docs/sources/licenses/<source>.*, the longest notice
        # name that begins the source's name; an original file's says MIT
        # and names no notice. The index lists the ledger files that
        # exist. A tree with no ledger, as the test fixtures' base is, is
        # not checked.
        out = subprocess.run(["git", "ls-files", "docs/sources/ledger/*.md"], cwd=self.root,
                             capture_output=True, text=True, check=True).stdout
        if not out.split() and not os.path.isfile(self.path(LEDGER_INDEX)):
            return
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import ledger
        listed, _ = ledger.index_owners(self.root)
        for stem in sorted(listed):
            if f"docs/sources/ledger/{stem}.md" not in out.split():
                self.report(f"{LEDGER_INDEX} lists ledger/{stem}.md, which does not exist")
        for md in out.split():
            if os.path.splitext(os.path.basename(md))[0] not in listed:
                self.report(f"{md} is not listed in {LEDGER_INDEX}")
        provs, texts, errors = ledger.generate(self.root, files)
        for e in errors:
            self.report(e)
        for md, text in texts.items():
            with open(self.path(md), encoding="utf-8") as fh:
                if fh.read() != text:
                    self.report(f"{md} is not the table the headers give; run python3 scripts/ledger.py --write")
        notices = sorted(os.path.splitext(os.path.basename(n))[0]
                         for n in glob.glob(self.path("docs/sources/licenses/*")))
        headers = {}
        for f, lines in files:
            head = []
            for line in lines:
                head.append(line)
                if "*)" in line:
                    break
            text = "\n".join(head)
            i = text.find("License:")
            headers[f] = " ".join(text[i:].split()) if i >= 0 else ""
        for f, ms in sorted(provs.items()):
            lic = headers[f]
            for m in ms:
                if m.group("orig"):
                    if not lic.startswith("License: MIT") or "docs/sources/licenses/" in lic:
                        self.report(f"{f} is original, but its License line does not say MIT without a notice")
                    continue
                names = [n for n in notices if m.group("src").startswith(n)]
                if not names:
                    self.report(f"{f} names source {m.group('src')}, and no notice in docs/sources/licenses/ begins its name")
                elif f"docs/sources/licenses/{max(names, key=len)}." not in lic:
                    self.report(f"{f}'s License line does not name docs/sources/licenses/{max(names, key=len)}")

    def git(self, *args):
        p = subprocess.run(["git", *args], cwd=self.root, stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL)
        return p.stdout.decode("utf-8", "surrogateescape") if p.returncode == 0 else None

    def added_lines(self):
        """{file: set of line numbers} a batch adds to theories/*.v.

        The batch starts from the branch's upstream (origin/main), or
        from HEAD where there is none; untracked files count whole. With
        no commit at all nothing is reported, so a bare tree passes.
        """
        base = None
        for ref in ("@{upstream}", "HEAD"):
            out = self.git("rev-parse", "--verify", "-q", ref + "^{commit}")
            if out:
                base = out.strip()
                break
        if base is None:
            return {}
        added = {}
        diff = self.git("diff", "-U0", "--no-color", "--no-ext-diff", base, "--", "theories/*.v") or ""
        f = None
        for line in diff.split("\n"):
            if line.startswith("+++ "):
                f = line[6:] if line.startswith("+++ b/") else None
            elif line.startswith("@@") and f:
                m = HUNK_RE.match(line)
                start, n = int(m.group(1)), int(m.group(2) or 1)
                added.setdefault(f, set()).update(range(start, start + n))
        for f in (self.git("ls-files", "--others", "--exclude-standard", "--", "theories/*.v") or "").split():
            lines, _ = self.read_lines(f)
            added[f] = set(range(1, len(lines) + 1))
        return added

    def check_added(self):
        """Instance and import conventions on the lines a batch adds
        (standards: hierarchy.md, "Instances are exported";
        imports-and-layers.md, "One module per import line"; owner,
        2026-11-20). Existing lines pass until a batch rewrites them."""
        for f, nums in sorted(self.added_lines().items()):
            if not os.path.isfile(self.path(f)):
                continue
            lines, _ = self.read_lines(f)
            text = "\n".join(lines)
            offsets = [0]
            for l in lines:
                offsets.append(offsets[-1] + len(l) + 1)
            for i in sorted(nums):
                if i > len(lines):
                    continue
                line = lines[i - 1]
                m = IMPORT_RE.match(line)
                if m:
                    end = SENTENCE_END_RE.search(text, offsets[i - 1] + m.end())
                    names = strip_comments(text[offsets[i - 1] + m.end():end.start() if end else len(text)]).split()
                    if len(names) > 1:
                        self.report(f"{f}:{i} imports {len(names)} modules in one command; write one module per line")
                if GLOBAL_INSTANCE_RE.match(line):
                    prev = lines[i - 2] if i > 1 else ""
                    if "(*" not in line and "*)" not in prev:
                        self.report(f"{f}:{i} declares a global instance with no comment on its line or the line before saying why inference is the intended interface (or make it #[export])")

    def run(self):
        vfiles = self.vfiles()
        files = []
        for f in vfiles:
            lines, count = self.read_lines(f)
            files.append((f, lines))
            self.check_file(f, lines, count)
        # Share-alike directories carry their own LICENSE file (standards: licensing.md).
        if not os.path.isfile(self.path("theories/StatsBook/LICENSE")):
            self.report("theories/StatsBook/LICENSE is missing")
        # Every upstream license notice referenced from headers exists.
        for n in ["UniMath", "Coq-HoTT", "StatProofBook", "CC-BY-SA-4.0", "FormalML"]:
            if not glob.glob(self.path(f"docs/sources/licenses/{glob.escape(n)}.*")):
                self.report(f"docs/sources/licenses/{n}.* is missing")
        # Layer rule: nothing imports Quince.Experiments (standards:
        # imports-and-layers.md); the importers are listed on stdout.
        importers = [f for f, lines in files
                     if any(l.startswith("From Quince.Experiments") for l in lines)]
        for f in importers:
            print(f, flush=True)
        if importers:
            self.report("a file imports from Quince.Experiments; Experiments is a leaf layer")
        for f, lines in files:
            self.layer_findings(f, lines)
        self.check_kernel(vfiles)
        self.check_map_rows()
        self.check_tables()
        self.check_duplicates(files)
        self.check_structures(files)
        self.check_packed(files)
        self.check_ledger(files)
        self.check_added()
        if self.status == 0:
            print(f"standards: {len(vfiles)} files checked, no violations", flush=True)
        return self.status


if __name__ == "__main__":
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    sys.exit(Checker(os.path.abspath(root)).run())
