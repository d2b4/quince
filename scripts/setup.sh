#!/usr/bin/env bash
# Create the project-local OPAM switch at <repo>/_opam and install the
# pinned toolchain from quince.opam.locked (falling back to quince.opam
# when no lock exists yet). Idempotent: rerunning verifies and completes
# a partial install.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

ROCQ_REPO_NAME=rocq-released
ROCQ_REPO_URL=https://rocq-prover.org/opam/released
OCAML_VERSION=5.2.1
SWITCH_DIR="${OPAM_SWITCH:-$ROOT_DIR}"
case "$SWITCH_DIR" in
    /*) ;;
    *) SWITCH_DIR="$ROOT_DIR/$SWITCH_DIR" ;;
esac

if [ -f "$ROOT_DIR/quince.opam.locked" ]; then
    DEPS_FILE="$ROOT_DIR/quince.opam.locked"
else
    DEPS_FILE="$ROOT_DIR/quince.opam"
fi

need_command() {
    if ! command -v "$1" >/dev/null 2>&1; then
        echo "error: '$1' is required but was not found on PATH" >&2
        exit 1
    fi
}

need_command git
need_command make
need_command opam

if ! opam var root --global >/dev/null 2>&1; then
    init_args=(--bare --yes --no-setup)
    if [ "${QUINCE_DISABLE_OPAM_SANDBOXING:-0}" = "1" ]; then
        init_args+=(--disable-sandboxing)
    fi
    opam init "${init_args[@]}"
fi

if [ ! -d "$SWITCH_DIR/_opam" ]; then
    opam switch create "$SWITCH_DIR" "ocaml-base-compiler.$OCAML_VERSION" \
        --repositories="default,$ROCQ_REPO_NAME=$ROCQ_REPO_URL" \
        --no-install \
        --yes
fi

if ! opam repo list --switch="$SWITCH_DIR" --short | grep -qx "$ROCQ_REPO_NAME"; then
    opam repo add --switch="$SWITCH_DIR" "$ROCQ_REPO_NAME" "$ROCQ_REPO_URL" --yes
fi

# Refresh repository metadata so pinned versions newer than the opam
# root's cached index are visible.
opam update --switch="$SWITCH_DIR" --quiet

echo "Installing dependencies from $DEPS_FILE into $SWITCH_DIR/_opam"
opam install --switch="$SWITCH_DIR" --yes --deps-only "$DEPS_FILE"

OPAM_SWITCH="$SWITCH_DIR" "$ROOT_DIR/scripts/verify_toolchain.sh"

cat <<MSG

Setup complete. Local switch: $SWITCH_DIR/_opam

Build the library:          make
Verify toolchain + library: make verify
Activate in this shell:     eval "\$(opam env --switch=$SWITCH_DIR --set-switch)"
MSG
