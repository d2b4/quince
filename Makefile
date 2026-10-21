# Quince build entry points. dune builds the Rocq theory (dune-project,
# theories/dune); this file only wraps it and the toolchain scripts.
# Keep -j4: more parallel jobs have run out of memory under the 6G cap.

ROOT_DIR := $(abspath .)
OPAM_SWITCH ?= $(ROOT_DIR)

ifneq ($(wildcard $(OPAM_SWITCH)/_opam),)
OPAM_EXEC ?= opam exec --switch=$(OPAM_SWITCH) --
else
OPAM_EXEC ?=
endif

.PHONY: all build setup toolchain-check verify lock clean distclean check-ids

all: build

build:
	$(OPAM_EXEC) dune build -j4

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./quince.opam

verify: toolchain-check build
	python3 scripts/test_check_standards.py
	python3 scripts/check_standards.py

clean:
	-$(OPAM_EXEC) dune clean
	find theories -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' -o -name '*.aux' | xargs rm -f

distclean: clean
	rm -f Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d .lia.cache .nia.cache
