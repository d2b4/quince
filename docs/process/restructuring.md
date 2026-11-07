# Restructuring of 2026-11-07

The owner approved this on 2026-11-07, relayed by another session, after
raising two concerns: central files growing without limit, and a size
cap seeming artificial ("maybe we can break it down somehow or separate
it into phases"). It is scheduled by item 0 of
[selecting-sources.md](selecting-sources.md): after the citation sweep's
back-fill batch and step (4)'s report. It moves documents and ports
nothing. Delete this file when both parts have landed.

## 1. Decentralize the central files

- Split `docs/concept-map.md`'s sections 1–21 into one file each under
  `docs/concept-map/`, as sections 22–32 already are; `concept-map.md`
  becomes a short index. The known defects stay there or get a file of
  their own. (It was 1,160 lines at `a4afa906`.)
- Split `docs/sources/citation-sweep.md` into one file per map section,
  each holding that section's verdicts and candidates, with the rules
  and counts in a short index.
- A map row gets no new field for what is proved: the file's header
  carries that, under the citation check, and the row links to the file.
- Update what reads these files: scripts (`scripts/check_standards.py`
  checks map rows), links, item 0 of `selecting-sources.md`, and
  `reviewing.md`.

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
