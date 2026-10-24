# Quince build entry points. dune builds the Rocq theory (dune-project,
# theories/dune); this file only wraps it and the toolchain scripts.
# -j8 (raised from -j4 at Dan Blick's request, 2026-10-21): eight workers of
# 300–440 MB fit the 6G cap; the out-of-memory kills of 2026-10-19 and 20 were
# 20-job builds and hung proofs.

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
	$(OPAM_EXEC) dune build -j8

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./quince.opam

verify: toolchain-check build
	python3 scripts/test_check_standards.py
	python3 scripts/test_verify.py
	uv run -q --project .claude/skills/rocq-search python -m unittest discover -q -s .claude/skills/rocq-search
	python3 scripts/check_standards.py
	python3 scripts/test_check_assumptions.py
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
