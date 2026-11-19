# Proof hints

A hint is advice for planning and building one absent node of the
[concept map](../concept-map.md). It names the statements to prove and
where they are stated, a route through them, the intermediate lemmas in
the order to build them, the Quince declarations that already cover
steps, and the obstacles the foundation puts in the way. The map row
links its hint file; one file here holds the hints of one map section,
named by its number, and each hint's heading is its node's name.

Hints serve the nodes whose sources begin with "original": those have
no upstream proof to adapt, so a session otherwise works out the route
itself. A hint does not choose work. The selection rules in
[process/selecting-sources.md](../process/selecting-sources.md) still
decide which node comes next.

## What a node's hint holds

- **Statements**, each with the work's edition and locator (theorem,
  section, page), read in the work itself. A statement taken from memory
  says so.
- **Route**: the proof plan in a few steps, in this file's own words.
- **Lemmas in build order**, as Rocq statements. Each was typechecked
  against the commit the hint names, in a scratch file outside the
  repository with its proof `Admitted`. A statement that no longer
  typechecks shows that the hierarchy has moved, not that the route is
  wrong; fix the statement first.
  Typechecking does not make a statement true: an over-general one can be
  false, as two of section 27's were over arbitrary scalars. Test a general
  statement against a small case before proving it.
  A section's binders never include `` `{ExcludedMiddle} ``, nor
  `` `{Univalence} `` beside it: each declaration that uses them binds
  them itself ([proofs standard](../standards/proofs.md), "never bound
  across a whole file"). A hint names the section's other binders only.
- **Already in Quince**: declarations to use instead of proving copies,
  found by `grep` and `Search`.
- **Obstacles**: classical steps and where `ExcludedMiddle` enters,
  choice, universes, numerals, and the entries of
  [process/pitfalls.md](../process/pitfalls.md) that apply.
- **Split**: sub-nodes, when the row is more than one batch.
- **Checked against**: the works read and the commit typechecked.

## Hints are advice

A batch may depart from its hint. When it does, it updates the hint in
the same commit and says why in the commit message, so the next reader
does not repeat the dead end. A batch that lands a node deletes the
node's hint, since the files and their headers now hold the route,
and removes the link to it from the node's map row; a hint file with
no hints left is removed.

One exception: a hint that a file header or a ledger row cites for its
route ("by the route of docs/hints/...") stays, since deleting it would
leave the citation pointing at nothing. Its heading then carries
"(landed: route record)", and the map rows of its node keep their link.
Planning skips such a hint; a batch that departs from it does not
update it, and the batch's own headers say what differs.

Hints follow the [licensing standard](../standards/licensing.md): a
route is described in the hint's own words, whatever the source's
license, and nothing is copied from a proof.
