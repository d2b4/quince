# Entry: the candidates' sort

The citation sweep checked each file's formal statements against the
numbered results its header, docstring and ledger row cite. Every file
has a verdict; its record is the index
[citation-sweep.md](../../sources/citation-sweep.md) and the commit
log. What remains of it is the unsorted candidates in the "Candidates"
sections of the files under
[citation-sweep/](../../sources/citation-sweep/): results near a cited
one that the sweep read and the library may lack.

They are sorted on demand, in the two cases that "Candidates are sorted
on demand" in [selecting-sources.md](../selecting-sources.md) gives.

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
[citation-sweep.md](../../sources/citation-sweep.md) and under
"Questions for the owner" in [backlog.md](../backlog.md), which the
owner reads (owner, 2026-11-20, morning).

## Leave behind

- A `Sort:` mark on each candidate sorted.
- The new absent rows, and the proposed ones listed for the owner, in
  both places.
- A row in the table of "The second candidates' sort", with its counts
  and the number of candidates that remain.
