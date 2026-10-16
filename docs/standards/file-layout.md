# File layout

**One subject per file, 50 to 150 lines, never more than 250.** A file
over 250 lines fails `scripts/check_standards.sh`. Split by concept, not
by line count: definitions in one file, the lemmas about them in the
next.

**Line 1 is a docstring.** Every `.v` file starts with `(** ... *)`
stating, in this order:

1. What the file defines or proves, in one sentence.
2. The source: the upstream library, module, and author when known,
   or the word `Original`. For StatProofBook, the proof ID and slug
   (for example `P104 (var-mean)`).
3. The layer (the `theories/` subdirectory) and the project files it
   depends on.
4. A `License:` line naming the file's license and where its notice is
   kept, per [licensing.md](licensing.md).

Example:

```coq
(** Directed-complete partial orders (DCPOs).

    Translated from UniMath.OrderTheory.DCPOs.Core.Basics
    (Tom de Jong) into the Coq-HoTT foundation.

    Layer: OrderTheory.
    Dependencies: DirectedSets, HoTT Basics/Types/Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)
```

**Then imports, then content.** Imports come in the order given in
[imports-and-layers.md](imports-and-layers.md). Section headers inside
the file use `(** * Title *)` so coqdoc and readers see the same outline.

**One directory per subject.** `theories/<Subject>/` holds the files for
one mathematical area. A new subject gets a new directory, a line in the
layer table in [imports-and-layers.md](imports-and-layers.md), and a
section in `docs/sources/ledger.md`.

**No trailing whitespace, no tabs.** Checked by the script.
