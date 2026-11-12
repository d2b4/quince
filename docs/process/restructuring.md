# Restructuring of 2026-11-07

The owner approved this on 2026-11-07, relayed by another session, after
raising two concerns: central files growing without limit, and a size
cap seeming artificial ("maybe we can break it down somehow or separate
it into phases"). It is scheduled by item 0 of
[selecting-sources.md](selecting-sources.md): after the citation sweep's
back-fill batch and step (4)'s report. It moves documents and ports
nothing. Part 1, splitting the concept map and the citation sweep into
one file per section, landed in batches 103 and 104 (2026-11-11). Delete
this file when part 2 has landed.

## 2. Process documents by kind of work

- Give each kind of work a short entry document listing only what it
  needs to read: porting, review (with its audit), citation sweep, and
  defect fix. The orientation in `AGENTS.md` then points a session to
  the entry document for the work it selected, not to every process
  document; a sweep batch, for example, does not read the porting
  workflow.
- Split `docs/process/pitfalls.md` (1,210 lines, 17 sections) into one
  file per section under `docs/process/pitfalls/`, with a short index. A
  session searches them by error message or topic when it meets a
  problem, instead of reading them at the start.
- If cheap, measure the effect: the lines or characters of the documents
  the orientation names, before and after.
