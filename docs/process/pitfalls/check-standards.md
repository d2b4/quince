# Pitfalls: check_standards

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `<name> is declared in more than one file`: the script rejects a name
  declared in two files, `Local` or not, even if they never meet. Search
  each new name with the rocq-search skill and grep `theories/` first; a
  general lemma may already exist under that name, as `integral_agree`
  did. A comment line that begins with a declaration keyword, such as
  `Corollary B.4, p. 35:38`, counts as a declaration of `B`: rewrap so
  that a citation of a numbered result does not start a line. The
  script reports only the first kind of failure, so the next surfaces
  only after another `make verify` (2026-11-08).
- `row has N characters (limit 500)` and
  `table row has N unescaped pipes, header has M`: the document checks
  run only at the end of `make verify`, after the build, and read only
  files `git ls-files` lists, so an untracked new `.md` file is not
  checked at all (batch 103's ten long rows surfaced a batch later). A
  `|` inside a code span still counts as a cell separator: write
  `card X`, or `\|`, for `|X|`. Keep a sweep note in a map row to a few
  words, the detail in the ledger note. `git add` new documents, then run
  `python3 scripts/check_standards.py` before `make verify` (2026-11-12).
- `(layer Optimization) imports from Quince.Combinatorics`: an
  `Optimization` file cannot reach `ListSum.sum_fin`; write a sum over
  `Fin K` as `dot`, which is `sum_fin K (fun i => u i * v i)` by
  definition, usable by conversion in a higher layer (2026-11-01).
