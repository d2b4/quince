# Pitfalls: check_standards

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `<name> is declared in more than one file`: the script rejects a name
  declared in two files, even if they never meet; a `Local` or
  `#[local]` declaration is not checked. Search each new name with the
  rocq-search skill and grep `theories/` first: a general lemma may
  already exist under that name. Two copies that must stay go in
  `scripts/duplicate_names.txt` with why. A comment line that begins
  with a declaration keyword, such as `Corollary B.4, p. 35:38`, counts
  as a declaration of `B`: rewrap so that a citation of a numbered
  result does not start a line (2026-11-08).
- `row has N characters (limit 500)` or `Sources cell has N characters
  (limit 500)`: keep a sweep note in a map row to a few words, the
  detail in the file's header. A rewording that lengthens many rows ("no
  X" to "under X", a clause added) pushes some past 500: count each
  edited row with `len()` before `make verify` (2026-11-19).
- `table row has N unescaped pipes, header has M`: a `|` inside a code
  span still counts as a cell separator; write `card X`, or `\|`, for
  `|X|` (2026-11-19).
- A check that passes on a new document it never read: the script reads
  only files `git ls-files` lists, and `make verify` runs it only after
  the build. `git add` new files first, then run `python3
  scripts/check_standards.py` alone, which reports every check's
  failures in one run (2026-11-19).
- `(layer Optimization) imports from Quince.Combinatorics`: an
  `Optimization` file cannot reach `ListSum.sum_fin`; write a sum over
  `Fin K` as `dot`, which is `sum_fin K (fun i => u i * v i)` by
  definition, usable by conversion in a higher layer (2026-11-01).
