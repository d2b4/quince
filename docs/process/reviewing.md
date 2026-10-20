# Reviewing the library

Defects are fixed before new nodes, but fixing them does not find them.
A review reads one section of the library that has already landed and
records what it finds as known defects, so the
[selection order](selecting-sources.md) takes them next.

## When a review is due

A review is due when five commits have landed on `main` since the last
commit whose subject begins `Review:`, counting from the commit that
added this document. `git log --format=%s` answers it, so nothing
records the count. A review is not due while the concept map's "Known
defects" list has three or more open items: those are fixed first.

At most one batch in six is a review.

## What one review covers

One section of the [concept map](../concept-map.md): the one whose last
`Review: section N` commit is oldest. A section never reviewed counts as
oldest, and ties go in map order. Section 0, the kernel, is not
reviewed.

## How to look

Start from cheap signals, then read only what they point at:

- the standards script's line-count warnings for the section's files;
- a declaration name, or a statement of the same shape, in two files;
- declarations that nothing else in `theories/` uses;
- proofs much longer than their neighbours;
- section hypotheses (`ExcludedMiddle`, choice, `Funext`,
  `Univalence`) that a later file might make unnecessary;
- backlog lines that name the section;
- a map row over about 500 characters.

List a module's statements instead of reading it, as for any batch.

## What counts as a finding

- A notion defined twice, or a structure beside one the hierarchy
  already has.
- A lemma proved for a special case that a more general lemma already
  covers, or several lemmas that one general statement would give as
  instances.
- A hypothesis that a file now present makes removable.
- A workaround the backlog marks as removable once something lands,
  such as the hand-written inequality chains that `linarith` replaced
  in `Analysis/`.
- Names or a file split that break the standards; a file over the line
  guideline that splits by subject.
- A map row whose state or Sources cell no longer matches its files; a
  backlog line that is stale.

A style preference that gains nothing is not a finding.

## What a review produces

A review edits no `.v` file. Each finding becomes an entry under "Known
defects" in the concept map, saying what is wrong, the files involved,
what fixing it gains, what builds on it (so the cost of waiting is
visible), and a fix sized to one batch. The commit's subject is
`Review: section N (<title>)`, and its body lists the findings, or says
nothing was found. A review that finds nothing still counts as the
section's review.

## Fixing a finding

Findings are coherence defects, so the selection order takes them
first, one per batch. "Known defects" lists open defects only: the
commit that fixes one deletes its entry and records the fix in its
message. A refactor keeps every statement it does not mean
to change: compare the declaration lines of the changed files before
and after, keep `Print Assumptions` of the main theorems the same or
smaller, and name in the commit message the statements that changed and
why. Dune rebuilds whatever depends on the change, so a passing `make
verify` means the rest still builds.

## Why

Until 2026-10-19 defects entered the map only when a batch happened to
trip over one, as the broken table rows did. Every file added on top of
a defect makes it costlier to fix, so the process now looks for them on
a schedule. Adopted on 2026-10-19 at Dan Blick's request.
