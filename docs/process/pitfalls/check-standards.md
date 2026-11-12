# Pitfalls: check_standards

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `check_standards` rejecting a name declared in two files, `Local` or not,
  even if they never meet, and reporting only the first kind of failure, so
  a fix can surface the next only after another `make verify`: search each
  new name with the rocq-search skill and grep `theories/` first. A general
  lemma may already exist under that name, as `integral_agree` did
  (2026-10-31).
- An `Optimization` file may not import `Combinatorics`, so
  `ListSum.sum_fin` is out of reach: write a sum over `Fin K` as `dot`,
  which is `sum_fin K (fun i => u i * v i)` by definition, usable by
  conversion in a higher layer (2026-11-01).
- A concept-map row is limited to 500 characters (`MAX_MAP_ROW`), and
  the limit fails only at the end of `make verify`, after the build: a
  sweep note added to a row should be a few words, the detail going to
  the ledger note; run `python3 scripts/check_standards.py` before
  `make verify` (2026-11-07).
- A comment line in a `.v` file that begins with a declaration keyword,
  such as `Corollary B.4, p. 35:38`, counts as a declaration of `B`, and
  can fail the check for a name declared twice: rewrap so that a citation
  of a numbered result does not start a line (2026-11-08).
- The script finds the map's section files and the other documents it
  checks with `git ls-files`, so a new, untracked `.md` file is not
  checked: batch 103 split the map into new files, `make verify` passed,
  and ten rows over 500 characters surfaced only in the next batch. Run
  `git add` on new documents before `make verify` (2026-11-11).
