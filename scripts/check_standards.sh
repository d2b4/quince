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

# Per-file checks, all in one pass of scripts/check_files.awk (since
# 2026-10-20; the shell loops it replaced started a process per file and
# per line). It prints its findings in this order, with these rules:
# - line 1 opens a (** ... *) docstring (standards: file-layout.md);
# - over MAX_LINES lines is a warning only (file-layout.md);
# - every Defined. says why it stays transparent, in a comment on its
#   line (proofs.md, since 2026-10-20);
# - no Admitted without a 'TODO: stuck' marker (proofs.md);
# - no pre-Quince locations in headers or imports (stale provenance);
# - Stdlib imports only from STDLIB_ALLOWED;
# - Axiom only in AXIOM_FILES;
# - no trailing whitespace;
# - the header (to the first line with "*)") has a License: line from
#   LICENSE_ALLOWED (licensing.md); an Apache-2.0 header names an
#   existing notice in docs/sources/licenses/ and has a Changes: line;
# - every file of the share-alike theories/StatsBook/ says CC BY-SA 4.0.
# Then, after the checks below on LICENSE files, the files that import
# Quince.Experiments, and the layer-import findings.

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
command -v gawk >/dev/null || { echo "standards: gawk is required" >&2; exit 1; }
file_out=$(MAX_LINES="$MAX_LINES" AXIOM_FILES="${AXIOM_FILES[*]}" \
    LICENSE_ALLOWED="$LICENSE_ALLOWED" STDLIB_ALLOWED="$STDLIB_ALLOWED" \
    LAYER_IMPORTS="$(for k in "${!LAYER_IMPORTS[@]}"; do printf '%s=%s;' "$k" "${LAYER_IMPORTS[$k]}"; done)" \
    gawk -f scripts/check_files.awk "${VFILES[@]}")
# Findings of one phase of check_files.awk (1, 2 or 3), as the loops did.
file_findings() {
    local tag a b experiments=0
    while IFS=$'\037' read -r tag a b; do
        case "$tag" in
            R1|R3) [ "${tag#?}" = "$1" ] && report "$a" ;;
            W1) [ "$1" = 1 ] && warn "$a" ;;
            N1) [ "$1" = 1 ] && { { [ -n "$a" ] && [ -f "$a" ]; } || report "$b"; } ;;
            X2) [ "$1" = 2 ] && { echo "$a"; experiments=1; } ;;
        esac
    done <<< "$file_out"
    if [ "$experiments" = 1 ]; then
        report "a file imports from Quince.Experiments; Experiments is a leaf layer"
    fi
    return 0
}
file_findings 1

# Share-alike directories carry their own LICENSE file (standards: licensing.md).
[ -f theories/StatsBook/LICENSE ] || report "theories/StatsBook/LICENSE is missing"

# Every upstream license notice referenced from headers exists.
for n in UniMath Coq-HoTT StatProofBook CC-BY-SA-4.0 FormalML; do
    ls docs/sources/licenses/"$n".* >/dev/null 2>&1 || report "docs/sources/licenses/$n.* is missing"
done

# Layer rule: nothing imports Quince.Experiments (standards:
# imports-and-layers.md), and the layer imports of LAYER_IMPORTS above.
file_findings 2
file_findings 3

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
