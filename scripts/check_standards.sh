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
    theories/Reals/Ring.v
    theories/Reals/Construction/QOrder.v
)
# License names a file header may declare (standards: licensing.md).
LICENSE_ALLOWED='MIT|CC BY-SA 4\.0|UniMath license|BSD 2-clause'
# Stdlib modules that may be imported under -noinit (standards: imports-and-layers.md).
STDLIB_ALLOWED='Setoid|Morphisms|Ring_theory|Field_theory|Ring|Field|InitialRing'

status=0
report() { echo "standards: $*" >&2; status=1; }

mapfile -t VFILES < <(find theories -name '*.v' | sort)

# Every .v file is listed in _CoqProject.
for f in "${VFILES[@]}"; do
    grep -qxF "$f" _CoqProject || report "$f is not listed in _CoqProject"
done

for f in "${VFILES[@]}"; do
    # Top-level docstring on line 1 (standards: file-layout.md).
    head -1 "$f" | grep -q '^(\*\*' || report "$f does not start with a (** ... *) docstring"

    # File size budget (standards: file-layout.md).
    lines=$(wc -l < "$f")
    [ "$lines" -le "$MAX_LINES" ] || report "$f has $lines lines (limit $MAX_LINES)"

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
for n in UniMath Coq-HoTT StatProofBook CC-BY-SA-4.0; do
    ls docs/sources/licenses/"$n".* >/dev/null 2>&1 || report "docs/sources/licenses/$n.* is missing"
done

# Layer rule: nothing imports Quince.Experiments (standards: imports-and-layers.md).
if grep -lE '^From Quince\.Experiments' "${VFILES[@]}" 2>/dev/null; then
    report "a file imports from Quince.Experiments; Experiments is a leaf layer"
fi

# Layer rule: Reals, Combinatorics, OrderTheory import only HoTT, Stdlib allow-list, or their own directory.
for f in "${VFILES[@]}"; do
    case "$f" in
        theories/Reals/*) own=Reals ;;
        theories/Combinatorics/*) own=Combinatorics ;;
        theories/OrderTheory/*) own=OrderTheory ;;
        *) continue ;;
    esac
    while IFS= read -r line; do
        dir=$(sed -E 's/^From Quince\.([A-Za-z]+).*/\1/' <<<"$line")
        [ "$dir" = "$own" ] || report "$f (layer $own) imports from Quince.$dir"
    done < <(grep -E '^From Quince\.' "$f" || true)
done

if [ "$status" = 0 ]; then
    echo "standards: ${#VFILES[@]} files checked, no violations"
fi
exit $status
