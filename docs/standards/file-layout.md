# File layout

**One subject per file, usually 50 to 150 lines and about 250 at
most.** The 250 is a guideline: `scripts/check_standards.py` warns about
a longer file but does not fail. Split by concept, not by line count:
definitions in one file, the lemmas about them in the next. A file over
250 lines that is still one subject stays whole; never compress code,
join lines or drop comments to get under the guideline. Dan Blick made
the limit a guideline on 2026-10-18; until then the script failed on a
longer file.

**Line 1 is a docstring.** Every `.v` file starts with `(** ... *)`
stating, in this order:

1. What the file defines or proves, in one sentence.
2. The source: the upstream library, module, and author when known,
   or the word `Original`. For StatProofBook, the proof ID and slug
   (for example `P104 (var-mean)`). A theorem, definition or proof
   taken from a book or paper names the work's edition or version and
   the locator that was read (section, theorem or page), since a
   theorem number means nothing without its edition: a book as
   `<Author>, <Title>, <edition> (<year>), Theorem <n>`, an arXiv
   paper by the version read, as `arXiv 1808.00915v1, §6.2, p. 27`.
   An edition or locator not read from the work itself is marked as
   from memory. Existing headers are not swept: a header gets the
   edition when a session next edits its file or a review reaches it.
3. The layer (the `theories/` subdirectory) and the project files it
   depends on.
4. A `License:` line naming the file's license and where its notice is
   kept, per [licensing.md](licensing.md).

`scripts/check_standards.py` checks items 3 and 4 (since 2026-10-21
for item 3): the header has a line `Layer: <Dir>`, naming the file's
subdirectory of `theories/` (any layer for a file directly under it),
and a `Dependencies:` line. Since 2026-10-23 it also checks that each
kernel module the line's `HoTT` clause names is one the file depends on,
directly or through the Quince files it imports, as dune resolved them;
Quince modules go in their layer's clause (`Hierarchy List`), never in
the `HoTT` one. When an import changes, rewrite the line from the
file's imports rather than from a neighbour's header.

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
layer table in [imports-and-layers.md](imports-and-layers.md), and its
rows in the ledger file that `docs/sources/ledger.md` names for it.

**No trailing whitespace, no tabs.** Checked by the script.
