# Entry: citation sweep

A sweep batch checks that each file's formal statements match the
numbered results its header, docstring and ledger row cite. It changes
no statement: it rewords citations, adds absent map rows and records
candidates. The steps common to every batch are in the
[README](README.md).

## Read

1. Item 0 of [selecting-sources.md](../selecting-sources.md): the
   sweep's steps, the remainders (i) and the candidates (ii).
2. The citation bullet of [review-checklist.md](../review-checklist.md):
   the check itself.
3. The index [citation-sweep.md](../../sources/citation-sweep.md): the
   verdicts, the order, the counts. Then the section's file under
   [citation-sweep/](../../sources/citation-sweep/), its verdicts and
   candidates so far. A file is unswept when its path is in no file
   under citation-sweep/. Map rows often give a bare file name after
   one with its directory, so match names that way too, or list the
   unswept files from `git ls-files` instead of from the map (batch 191
   found 71 files that earlier batches had missed this way).
4. The section's map file under [concept-map/](../../concept-map.md),
   for the rows behind the files and where a remainder row goes; the
   preamble of [concept-map.md](../../concept-map.md) for what a row
   holds (a row stays under 500 characters).
5. Per file: its header, docstring and ledger row, then the cited result
   in the source, at the version the citation names. Read the work
   itself, not a summary of it; quote a formula or a theorem number from
   a PDF only after rendering its page.

Not needed: the porting workflow, the hierarchy and kernel standards,
and the pitfalls, unless a reworded `.v` file fails to build.

## Leave behind

- One verdict row per file in the section's sweep file, with the
  source's version, the locator read and the date.
- For "overstated, reworded": the header, docstring, ledger row and map
  row say what the file proves.
- For "differs, says so" and "overstated, reworded": the parts of the
  cited result the file does not prove, as absent map rows beside the
  row they belong to (i).
- Nearby results from the section already read, one line each, in the
  sweep file's candidates (ii).
- For "source unread": a backlog line asking for the work.
- The counts in the index updated.

## The candidates' sort

After the high-risk files are swept, one batch sorts the candidates in
the "Candidates" sections of the files under
[citation-sweep/](../../sources/citation-sweep/): it searches the library
for each with the `rocq-search` skill, drops what is out of scope, and
proposes map rows. Rows that open a new topic wait for the owner's
approval; extensions of existing rows follow the map's usual rules.
