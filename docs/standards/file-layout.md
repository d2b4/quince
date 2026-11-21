# File layout

**One subject per file, usually 50 to 150 lines and about 250 at
most.** The 250 is a guideline (owner, 2026-10-18):
`scripts/check_standards.py` warns about a longer file and never fails
on one, and a review raises a file that would split by subject. Split
by concept, not by line count: definitions in one file, the lemmas
about them in the next. A file over 250 lines that is still one subject
stays whole; never compress code, join lines or drop comments to get
under the guideline.

**Line 1 is a docstring.** Every `.v` file starts with `(** ... *)`
stating, in this order:

1. What the file defines or proves, in one sentence.
2. The source: the upstream library, module, and author when known.
   When no upstream formal proof was adapted, a new header says
   "Written here, following" and the work whose statements the file
   follows, which credits that work (owner, 2026-11-20). Older headers
   say `Original` for the same thing, which does not mean the result is
   new; they are not swept, and the ledger's port kind stays
   `original`. For StatProofBook, the
   proof ID and slug
   (for example `P104 (var-mean)`). A theorem, definition or proof
   taken from a book or paper names the work's edition or version and
   the locator that was read (section, theorem or page), since a
   theorem number means nothing without its edition: a book as
   `<Author>, <Title>, <edition> (<year>), Theorem <n>`, an arXiv
   paper by the version read, as `arXiv 1808.00915v1, §6.2, p. 27`.
   An edition or locator not read from the work itself is marked as
   from memory. Existing headers are not swept: a header gets the
   edition when a session next edits its file or a review reaches it.
   The citation is stated as the source states it, or names each
   difference ([review-checklist.md](../process/review-checklist.md)).
3. The layer (the `theories/` subdirectory).
4. A `Provenance:` line for each source the file follows, just before
   the `License:` line: `Provenance: original.` when no upstream proof
   was adapted, and otherwise `Provenance: <source>; module <module>;
   commit <commit>; <n> upstream lines; <kind>.` (owner, 2026-11-20,
   evening, so that a rename or a move costs no ledger edit).
   `<source>` names its ledger file, `<n>` is `wc -l` of the upstream
   module at `<commit>`, and `<kind>` is one of the port kinds the
   ledger index defines. `scripts/ledger.py` gives the exact form.
5. A `License:` line naming the file's license and where its notice is
   kept, per [licensing.md](licensing.md):
   - no upstream proof adapted:
     `License: MIT (this repository's LICENSE). Written here.`, or
     `Original.` in an older header;
   - UniMath: the line points at the verbatim notice in
     `docs/sources/licenses/`;
   - StatProofBook: the line says CC BY-SA 4.0 and points at the
     directory `LICENSE`, and the source line gives the proof ID, slug,
     title, author, date and page URL;
   - Coq-HoTT: a file whose proof follows a Coq-HoTT construction says
     so in the line, and the notice is kept in `docs/sources/licenses/`;
   - an Apache-2.0 source: the three header items of
     [licensing.md](licensing.md).

The header says where the file came from; the ledger's tables are
generated from the `Provenance:` lines by `python3 scripts/ledger.py
--write`, and `scripts/check_standards.py` fails when a line is
malformed or a ledger file's table is not the one the headers give
(the index [`docs/sources/ledger.md`](../sources/ledger.md) says which
ledger file a row goes in). A ported file's License line must name the
notice of its source, and an original file's must say MIT and name no
notice.

`scripts/check_standards.py` checks items 3 to 5: the header has a
line `Layer: <Dir>`, naming the file's subdirectory of `theories/` (any
layer for a file directly under it).

**Facts about this file only** (owner, 2026-11-19). The owner's reason:
too much effort went into "trivial bookkeeping updates", and things
should be written so that they "do not require maintenance as other
parts of the codebase change".

- A header says what the file proves, where its content comes from, and
  its layer. It does not say which files import or re-export it, which
  file it was folded from beyond provenance, where else the same
  content lives, or which check reads it.
- A header has no `Dependencies:` line (owner, 2026-11-06): the imports
  below it are the record of what the file depends on, and a copy
  drifts.
- A derivable fact (who imports a file; a count of entries, lines or
  theorems; a list of paths the tree determines) is computed by a
  script, not written by hand, here or in any document. If a count
  matters, a script reports it.
- A batch that edits a file removes such references from it. There is
  no sweep.

Example:

```coq
(** Directed-complete partial orders (DCPOs).

    Translated from UniMath.OrderTheory.DCPOs.Core.Basics
    (Tom de Jong) into the Coq-HoTT foundation.

    Layer: OrderTheory.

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
