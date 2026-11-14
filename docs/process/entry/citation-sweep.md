# Entry: the candidates' sort

The citation sweep checked each file's formal statements against the
numbered results its header, docstring and ledger row cite. It ran from
2026-11-07 to 2026-11-13; every file has a verdict, and its record is
the index [citation-sweep.md](../../sources/citation-sweep.md) and the
commit log. What remains of it is the unsorted candidates in the
"Candidates" sections of the files under
[citation-sweep/](../../sources/citation-sweep/), results near a cited
one that the sweep read and the library may lack.

By the owner's decision of 2026-11-13 they are sorted on demand, not on
a schedule (item 0 of [selecting-sources.md](../selecting-sources.md)):

- when a chosen row is blocked on a prerequisite the map lacks, look
  for it among the candidates and add it as a row; this is part of the
  blocked row's batch;
- when selection reaches a section's marked rows and none is left to
  take, sort that section's candidates, as a batch of its own.

The steps common to every batch are in the [README](README.md).

## Read

1. The section's file under [citation-sweep/](../../sources/citation-sweep/):
   its candidates without a `Sort:` mark.
2. The section's map file under [concept-map/](../../concept-map.md),
   for the row a candidate extends; the preamble of
   [concept-map.md](../../concept-map.md) for what a row holds (a row
   stays under 500 characters).
3. The table under "The second candidates' sort" in
   [citation-sweep.md](../../sources/citation-sweep.md).

## Sort

Search the library for each candidate with the `rocq-search` skill and
end the candidate with one `Sort:` mark: row (name) added; in row
(name); present, with the files and declarations; dropped, with the
reason (out of scope, a remark or an example stated without proof, or
a trivial restatement of a present result); or proposed. A row added is
absent, beside the row it extends, and marked "(candidates' sort,
date)". A row that opens a topic no map row holds is proposed instead:
it waits for the owner's approval, listed in
[citation-sweep.md](../../sources/citation-sweep.md).

## Leave behind

- A `Sort:` mark on each candidate sorted.
- The new absent rows, and the proposed ones listed for the owner.
- A row in the table of "The second candidates' sort", with its counts
  and the number of candidates that remain.
