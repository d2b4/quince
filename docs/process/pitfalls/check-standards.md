# Pitfalls: check_standards

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `<name> is declared in more than one file`: a name declared in two
  files fails even if they never meet (`Local` and `#[local]` are not
  checked). Search each new name with the rocq-search skill first; two
  copies that must stay go in `scripts/duplicate_names.txt` with why. A
  comment line starting with a keyword, as `Corollary B.4, p. 35`,
  declares `B`: rewrap the citation (2026-11-08).
- `row has N characters (limit 500)` or `Sources cell has N characters
  (limit 500)`: a row that lists many declarations or a long citation
  passes 500; name the main declarations only, keep sweep notes to a few
  words and the detail in the file's header, and count each edited row
  with `len()` before `make verify` (2026-11-21).
- `table row has N unescaped pipes, header has M`: a `|` in a code span
  still separates cells; write `card X` or `\|` for `|X|` (2026-11-19).
- A check that passes on a new document: the script reads only what
  `git ls-files` lists, and `make verify` runs it after the build. `git
  add` new files, then run `python3 scripts/check_standards.py` alone,
  which reports every failure in one run (2026-11-19).
- `(layer Optimization) imports from Quince.Combinatorics`: an
  `Optimization` file cannot reach `ListSum.sum_fin`; write a sum over
  `Fin K` as `dot`, `sum_fin K (fun i => u i * v i)` by definition,
  usable by conversion (2026-11-01).
