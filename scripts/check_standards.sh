#!/usr/bin/env bash
# Mechanical checks for docs/standards/. Each rule names the standard it
# enforces. Exit non-zero on the first category of failure found.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

MAX_LINES=250
# Files allowed to declare axioms (standards: proofs.md, "Axioms").
AXIOM_FILES=(
    theories/Reals/Axioms.v
    theories/Reals/Completeness.v
    theories/Analysis/Exp.v
    theories/Analysis/Ln.v
)
# License names a file header may declare (standards: licensing.md).
LICENSE_ALLOWED='MIT|CC BY-SA 4\.0|UniMath license|BSD 2-clause|Apache-2\.0'
# Stdlib modules that may be imported under -noinit (standards: imports-and-layers.md).
STDLIB_ALLOWED='Setoid|Morphisms|Ring_theory|Field_theory|Ring|Field|InitialRing'

status=0
report() { echo "standards: $*" >&2; status=1; }
# A warning is printed but does not fail the check.
warn() { echo "standards: warning: $*" >&2; }

mapfile -t VFILES < <(find theories -name '*.v' | sort)

for f in "${VFILES[@]}"; do
    # Top-level docstring on line 1 (standards: file-layout.md).
    head -1 "$f" | grep -q '^(\*\*' || report "$f does not start with a (** ... *) docstring"

    # File size guideline, a warning only (standards: file-layout.md).
    lines=$(wc -l < "$f")
    [ "$lines" -le "$MAX_LINES" ] || warn "$f has $lines lines (guideline $MAX_LINES; split by subject, never compress)"

    # Every Defined. says why it stays transparent, in a comment on its
    # line (standards: proofs.md, since 2026-10-20).
    while IFS= read -r hit; do
        report "$f:${hit%%:*} ends a proof in Defined. with no comment saying why it stays transparent (use Qed., or add (* computes: ... *) or (* data: ... *))"
    done < <(grep -nE '\bDefined\.' "$f" | grep -vE 'Defined\.[[:space:]]*\(\*')

    # No Admitted on main; a deliberate stub must carry the marker (standards: proofs.md).
    if grep -q '^ *Admitted\.' "$f" && ! grep -q 'TODO: stuck' "$f"; then
        report "$f uses Admitted without a 'TODO: stuck' marker"
    fi

    # No pre-Quince locations in headers or imports (stale provenance).
    grep -qE 'theory_hott|stats_book/|y20[0-9][0-9]/m[0-9]' "$f" && report "$f names a pre-Quince location"

    # Stdlib imports restricted to tactic-support modules.
    while IFS= read -r line; do
        mods=$(sed -E 's/^From Stdlib Require (Import|Export) //; s/\.$//' <<<"$line")
        for m in $mods; do
            grep -qE "^($STDLIB_ALLOWED)$" <<<"$m" || report "$f imports Stdlib module $m (not in allow-list)"
        done
    done < <(grep -E '^From Stdlib Require' "$f" || true)

    # Axioms only in allow-listed files.
    if grep -qE '^ *Axiom ' "$f"; then
        allowed=0
        for a in "${AXIOM_FILES[@]}"; do [ "$a" = "$f" ] && allowed=1; done
        [ "$allowed" = 1 ] || report "$f declares an Axiom but is not in the axiom allow-list"
    fi

    # No trailing whitespace.
    grep -nE '[[:space:]]+$' "$f" >/dev/null && report "$f has trailing whitespace"

    # License line in the header, from the allow-list (standards: licensing.md).
    hdr_end=$(grep -n -m1 '\*)' "$f" | cut -d: -f1)
    if ! head -n "$hdr_end" "$f" | grep -qE "^ *License: ($LICENSE_ALLOWED)"; then
        report "$f header has no 'License:' line naming one of: $LICENSE_ALLOWED"
    fi

    # Apache-2.0 files name an existing notice and say what changed (standards: licensing.md).
    if head -n "$hdr_end" "$f" | grep -qE '^ *License: Apache-2\.0'; then
        notice=$(head -n "$hdr_end" "$f" | grep -oE 'docs/sources/licenses/[A-Za-z0-9._-]+' | head -n 1 || true)
        notice=${notice%.}
        { [ -n "$notice" ] && [ -f "$notice" ]; } ||
            report "$f is Apache-2.0 but its header names no existing notice in docs/sources/licenses/"
        head -n "$hdr_end" "$f" | grep -qE '^ *Changes:' ||
            report "$f is Apache-2.0 but its header has no 'Changes:' line"
    fi

    # Share-alike directories: every file carries that directory's license.
    case "$f" in
        theories/StatsBook/*)
            head -n "$hdr_end" "$f" | grep -q 'License: CC BY-SA 4.0' ||
                report "$f is in theories/StatsBook (CC BY-SA 4.0) but its header says otherwise"
            ;;
    esac
done

# Share-alike directories carry their own LICENSE file (standards: licensing.md).
[ -f theories/StatsBook/LICENSE ] || report "theories/StatsBook/LICENSE is missing"

# Every upstream license notice referenced from headers exists.
for n in UniMath Coq-HoTT StatProofBook CC-BY-SA-4.0 FormalML; do
    ls docs/sources/licenses/"$n".* >/dev/null 2>&1 || report "docs/sources/licenses/$n.* is missing"
done

# Layer rule: nothing imports Quince.Experiments (standards: imports-and-layers.md).
if grep -lE '^From Quince\.Experiments' "${VFILES[@]}" 2>/dev/null; then
    report "a file imports from Quince.Experiments; Experiments is a leaf layer"
fi

# Layer rule: every layer may import HoTT, Hierarchy and its own directory;
# LAYER_IMPORTS lists the other Quince directories each one may import.
# StatsBook and Experiments are not checked here.
declare -A LAYER_IMPORTS=(
    [Hierarchy]="" [Reals]="" [Combinatorics]="" [OrderTheory]="" [Categories]=""
    [Numbers]="Combinatorics"
    [Analysis]="Combinatorics Reals Algebra LinearAlgebra"
    [Algebra]="Combinatorics Numbers"
    [NumberTheory]="Combinatorics Numbers Algebra"
    [LinearAlgebra]="Combinatorics Reals Algebra"
    [Topology]="Combinatorics Reals Analysis Algebra LinearAlgebra Categories"
    [Measure]="Combinatorics Reals Analysis Algebra LinearAlgebra Topology"
    [Probability]="Combinatorics Reals Analysis Topology Measure"
    [Statistics]="Combinatorics Reals Analysis Algebra LinearAlgebra Probability"
    [Optimization]="Reals Analysis Algebra LinearAlgebra Topology Measure Probability"
    [MDP]="Combinatorics Reals Analysis LinearAlgebra Topology Measure Probability Optimization"
    [Tensor]="Combinatorics Reals Analysis Algebra LinearAlgebra"
)
# A layer that may import Analysis may also import Numbers/Linarith, and
# no other file of Numbers (imports-and-layers.md, since 2026-10-18).
for f in "${VFILES[@]}"; do
    own=$(sed -E 's|^theories/([A-Za-z]+)/.*|\1|' <<<"$f")
    [ -n "${LAYER_IMPORTS[$own]+set}" ] || continue
    while IFS= read -r line; do
        dir=$(sed -E 's/^From Quince\.([A-Za-z]+).*/\1/' <<<"$line")
        if [ "$dir" = Numbers ] && [ "$own" != Numbers ] &&
            { [ "$own" = Analysis ] || [[ " ${LAYER_IMPORTS[$own]} " == *" Analysis "* ]]; } &&
            ! [[ " ${LAYER_IMPORTS[$own]} " == *" Numbers "* ]]; then
            mods=$(sed -E 's/^From Quince\.Numbers Require (Import |Export )?//; s/\.$//' <<<"$line")
            [ "$mods" = Linarith ] ||
                report "$f (layer $own) imports Quince.Numbers modules other than Linarith"
            continue
        fi
        [ "$dir" = "$own" ] || [ "$dir" = Hierarchy ] ||
            [[ " ${LAYER_IMPORTS[$own]} " == *" $dir "* ]] ||
            report "$f (layer $own) imports from Quince.$dir"
    done < <(grep -E '^From Quince\.' "$f" || true)
done

# Kernel line (standards: kernel.md): a Quince file imports only kernel
# modules of Coq-HoTT. The imports are read as dune resolved them, from
# the dependency file of the theory: each HoTT dependency, a .vo under
# user-contrib/HoTT/, is classified by its top-level directory there or,
# for a module at the root, its own name. Only that path suffix is
# matched. The dependency file is internal to dune, so a missing or
# empty file, or a source under theories/ with no entry, is a failure
# rather than a silent pass; `make verify` builds before it checks. An
# import from a re-prove directory is a failure since 2026-10-17, when
# the last such importer (Reals/Construction/) was retired. (Until
# 2026-10-20 the script resolved each import itself with find, which
# took most of its running time.)
KERNEL_MODULES='Basics|Types|Tactics|Axioms|Metatheory|Truncations|HIT|Colimits|Limits|Diagrams|Modalities|Cubical|Universes|Equiv|Pointed|Homotopy|Spectra|Spaces|Utf8|Utf8Minimal|HFiber|EquivGroupoids|ExcludedMiddle|Extensions|Factorization|Functorish|Idempotents|Projective'
DEPS_FILE=_build/default/theories/.Quince.theory.d
if [ ! -s "$DEPS_FILE" ]; then
    report "kernel-line check: $DEPS_FILE is missing or empty (run dune build first)"
else
    kernel_out=$(awk -v kernel="^($KERNEL_MODULES)\$" '
        $1 ~ /\.vo$/ {
            src = $1; sub(/\.vo$/, "", src); print "SEEN " src
            for (i = 2; i <= NF; i++) {
                if ($i !~ /\/user-contrib\/HoTT\/.*\.vo$/) continue
                top = $i; sub(/.*\/user-contrib\/HoTT\//, "", top)
                sub(/\/.*/, "", top); sub(/\.vo$/, "", top)
                if (top !~ kernel) above[src] = above[src] " HoTT." top
            }
        }
        END { for (s in above) print "ABOVE " s above[s] }' "$DEPS_FILE")
    if ! grep -q '^SEEN ' <<<"$kernel_out"; then
        report "kernel-line check: $DEPS_FILE has no dependency entries (run dune build first)"
    else
        while IFS= read -r rel; do
            [ -n "$rel" ] || continue
            report "kernel-line check: theories/$rel.v has no entry in $DEPS_FILE (run dune build first)"
        done < <(comm -23 <(printf '%s\n' "${VFILES[@]}" | sed 's#^theories/##; s#\.v$##' | sort) \
                          <(grep '^SEEN ' <<<"$kernel_out" | cut -d' ' -f2 | sort))
        while IFS= read -r line; do
            [ -n "$line" ] || continue
            set -- $line
            src=$2; shift 2
            report "theories/$src.v imports above the kernel line: $(printf '%s\n' "$@" | sort -u | tr '\n' ' ')"
        done < <(grep '^ABOVE ' <<<"$kernel_out" || true)
    fi
fi

# Concept-map rows stay short enough to compare with their neighbours,
# and Sources cells name sources and files, not declarations or proofs
# (docs/concept-map.md, preamble). A row or Sources cell over 500
# characters fails (a warning until 2026-10-20, when 44 rows of section
# 15 and later 42 rows across the map had grown past it).
MAX_MAP_ROW=500
while IFS= read -r msg; do
    report "$msg"
done < <(LC_ALL=C awk -v max="$MAX_MAP_ROW" '
    # Characters, not bytes: UTF-8 continuation bytes are not counted.
    function ulen(t,   n) { n = gsub(/[\200-\277]/, "", t); return length(t) }
    /^\| / && !/^\| -/ {
        if (ulen($0) > max)
            printf "docs/concept-map.md:%d row has %d characters (limit %d)\n", NR, ulen($0), max
        # The last cell, splitting on | outside backticks.
        cell = ""; bt = 0
        for (i = 1; i <= length($0); i++) {
            c = substr($0, i, 1)
            if (c == "`") bt = !bt
            if (c == "|" && !bt) { last = cell; cell = "" } else cell = cell c
        }
        sub(/^ +/, "", last); sub(/ +$/, "", last)
        if (ulen(last) > max)
            printf "docs/concept-map.md:%d Sources cell has %d characters (limit %d)\n", NR, ulen(last), max
    }' docs/concept-map.md)

# Every row of a Markdown table has its header's cell count. GitHub
# splits a row at every unescaped |, even inside a code span, so a pipe
# in a cell is written \| (docs/concept-map.md, 2026-10-19 defect).
while IFS= read -r msg; do
    report "$msg"
done < <(git ls-files 'docs/*.md' | xargs awk '
    FNR == 1 { cols = -1 }
    /^\|/ {
        line = $0; gsub(/\\\|/, "", line)
        n = gsub(/\|/, "", line)
        if (cols < 0) cols = n
        else if (n != cols)
            printf "%s:%d table row has %d unescaped pipes, header has %d (write a pipe in a cell as \\|)\n", FILENAME, FNR, n, cols
        next
    }
    { cols = -1 }')

# One name, one statement (standards: naming.md, since 2026-10-20): a
# declaration name defined in two files fails unless
# scripts/duplicate_names.txt lists it, and a listed name no longer in
# two files fails too. Local and #[local] declarations are not checked.
DECL_KW='Lemma|Theorem|Definition|Fixpoint|CoFixpoint|Corollary|Proposition|Fact|Remark|Example|Instance|Class|Record|Structure|Inductive|CoInductive|Variant|Ltac|Axiom|Parameter'
DECL_PRE='[[:space:]]*(#\[[^]]*\][[:space:]]*)*((Global|Polymorphic|Monomorphic|Program)[[:space:]]+)*'
DUP_ALLOWED=scripts/duplicate_names.txt
dup_names=$(grep -HE "^${DECL_PRE}(${DECL_KW})[[:space:]]+[A-Za-z_]" "${VFILES[@]}" \
    | grep -vE '^[^:]+:[[:space:]]*#\[[^]]*local' \
    | sed -E "s/^([^:]+):${DECL_PRE}(${DECL_KW})[[:space:]]+([A-Za-z_][A-Za-z0-9_']*).*/\6 \1/" \
    | sort -u | awk '{ c[$1]++; f[$1] = f[$1] " " $2 } END { for (n in c) if (c[n] > 1) print n f[n] }' | sort)
allowed=$(grep -v '^#' "$DUP_ALLOWED" | awk 'NF { print $1 }' | sort)
while IFS= read -r line; do
    [ -n "$line" ] || continue
    name=${line%% *}
    grep -qxF "$name" <<< "$allowed" || report "$name is declared in more than one file:${line#"$name"} (prove it once, or list it in $DUP_ALLOWED with why the copies differ)"
done <<< "$dup_names"
while IFS= read -r name; do
    [ -n "$name" ] || continue
    awk '{ print $1 }' <<< "$dup_names" | grep -qxF "$name" || report "$DUP_ALLOWED lists $name, which is no longer declared in two files"
done <<< "$allowed"

if [ "$status" = 0 ]; then
    echo "standards: ${#VFILES[@]} files checked, no violations"
fi
exit $status
