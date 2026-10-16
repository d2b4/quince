# Quince build entry points. The Rocq rules themselves are generated from
# _CoqProject by `rocq makefile` into Makefile.rocq; this file only wraps
# that and the toolchain scripts.

ROOT_DIR := $(abspath .)
OPAM_SWITCH ?= $(ROOT_DIR)

ifneq ($(wildcard $(OPAM_SWITCH)/_opam),)
OPAM_EXEC ?= opam exec --switch=$(OPAM_SWITCH) --
else
OPAM_EXEC ?=
endif

ROCQ_MAKEFILE := Makefile.rocq

.PHONY: all build setup toolchain-check verify lock clean distclean check-ids

all: build

build: $(ROCQ_MAKEFILE)
	$(OPAM_EXEC) $(MAKE) -f $(ROCQ_MAKEFILE)

$(ROCQ_MAKEFILE): _CoqProject
	$(OPAM_EXEC) rocq makefile -f _CoqProject -o $(ROCQ_MAKEFILE)

setup:
	./scripts/setup.sh

toolchain-check:
	OPAM_SWITCH='$(OPAM_SWITCH)' ./scripts/verify_toolchain.sh

lock:
	opam lock --switch='$(OPAM_SWITCH)' ./quince.opam

verify: toolchain-check build
	./scripts/check_standards.sh

clean:
	-$(OPAM_EXEC) $(MAKE) -f $(ROCQ_MAKEFILE) clean 2>/dev/null
	find theories -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' -o -name '*.aux' | xargs rm -f

distclean: clean
	rm -f $(ROCQ_MAKEFILE) $(ROCQ_MAKEFILE).conf .$(ROCQ_MAKEFILE).d .lia.cache .nia.cache
