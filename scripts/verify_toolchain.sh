#!/usr/bin/env bash
# Check that the local OPAM switch holds exactly the pinned toolchain and
# that Coq-HoTT loads under -noinit. Exits non-zero on the first mismatch.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SWITCH_DIR="${OPAM_SWITCH:-$ROOT_DIR}"
case "$SWITCH_DIR" in
    /*) ;;
    *) SWITCH_DIR="$ROOT_DIR/$SWITCH_DIR" ;;
esac
EXPECTED_HOTT_PIN="git+https://github.com/HoTT/Coq-HoTT.git#fd312335d7949eb2b29aa33ad8552d5f49018a32"

fail() {
    echo "toolchain check failed: $*" >&2
    exit 1
}

command -v opam >/dev/null 2>&1 || fail "opam is not on PATH"
[ -d "$SWITCH_DIR/_opam" ] || fail "$SWITCH_DIR is not a local OPAM switch (run make setup)"

expected_packages=(
    "ocaml:5.2.1"
    "rocq-runtime:9.1.1"
    "rocq-core:9.1.1"
    "rocq-stdlib:9.1.0"
    "coq-hott:9.1"
    "coq-lsp:0.2.5+9.1"
)

for entry in "${expected_packages[@]}"; do
    package="${entry%%:*}"
    expected="${entry#*:}"
    actual="$(
        opam list --switch="$SWITCH_DIR" --installed --short \
            --columns=version "$package"
    )"
    if [ "$actual" != "$expected" ]; then
        fail "$package must be $expected; found ${actual:-not installed}"
    fi
done

actual_hott_pin="$(
    opam pin list --switch="$SWITCH_DIR" |
        awk '$1 == "coq-hott.9.1" { print $3; exit }'
)"
if [ "$actual_hott_pin" != "$EXPECTED_HOTT_PIN" ]; then
    fail "coq-hott must be pinned to $EXPECTED_HOTT_PIN; found ${actual_hott_pin:-no pin}"
fi

opam exec --switch="$SWITCH_DIR" -- rocq --version >/dev/null

printf 'From HoTT Require Import Overture.\n' |
    opam exec --switch="$SWITCH_DIR" -- \
        rocq repl -quiet -batch -noinit -indices-matter >/dev/null

printf 'From Stdlib Require Import Ring_theory.\n' |
    opam exec --switch="$SWITCH_DIR" -- \
        rocq repl -quiet -batch -noinit >/dev/null

echo "Toolchain verified: $(opam exec --switch="$SWITCH_DIR" -- rocq --version | head -1), Coq-HoTT 9.1 (pinned), coq-lsp 0.2.5+9.1."
