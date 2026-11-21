# Quince build entry points. dune builds the Rocq theory (dune-project,
# theories/dune); this file only wraps it and the toolchain scripts.
# -j8 (raised from -j4 at Dan Blick's request, 2026-10-21): eight workers of
# 300–440 MB fit the 6G cap; the out-of-memory kills of 2026-10-19 and 20 were
# 20-job builds and hung proofs. Workers have since grown (a median of 2.3 GB
# among those killed), and a rebuild of most of the library under a session's
# memory cap often loses a job to the kernel's out-of-memory killer. So `build`
# runs `-j3` once more when `-j8` fails (owner's request, 2026-11-16): dune
# keeps what the first run finished, and a real compile error fails twice, the
# second time quickly. If `-j3` is killed too, run `dune build -j2` by hand.

ROOT_DIR := $(abspath .)
OPAM_SWITCH ?= $(ROOT_DIR)

ifneq ($(wildcard $(OPAM_SWITCH)/_opam),)
OPAM_EXEC ?= opam exec --switch=$(OPAM_SWITCH) --
else
OPAM_EXEC ?=
endif

.PHONY: all build setup toolchain-check verify lock clean distclean check-ids kernel-core

all: build

build:
	$(OPAM_EXEC) dune build -j8 || $(OPAM_EXEC) dune build -j3

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./quince.opam

verify: toolchain-check build
	python3 scripts/test_check_standards.py
	python3 scripts/test_verify.py
	python3 scripts/test_importers.py
	python3 scripts/test_print_modules.py
	python3 scripts/test_prune_imports.py
	uv run -q --project .claude/skills/rocq-search python -m unittest discover -q -s .claude/skills/rocq-search
	python3 scripts/check_standards.py
	python3 scripts/test_check_assumptions.py
	python3 scripts/test_lem_conclusions.py
	OPAM_SWITCH='$(OPAM_SWITCH)' python3 scripts/check_assumptions.py

# The closed core of Coq-HoTT and the kernel modules outside it
# (docs/standards/kernel.md); rerun after a new Coq-HoTT pin.
kernel-core: build
	python3 scripts/kernel_core.py --write

clean:
	-$(OPAM_EXEC) dune clean
	find theories -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' -o -name '*.aux' | xargs rm -f

distclean: clean
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d .lia.cache .nia.cache
