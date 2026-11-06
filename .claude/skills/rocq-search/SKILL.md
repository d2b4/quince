---
name: rocq-search
description: Find a Quince lemma or definition by its type, name or module, and read its exact statement, with Rocq's own Search, About, Locate and Print over every built module. Use before reading theories/ with grep, sed or cat.
---

# Search the built library

`rocq_search.py` runs Rocq queries over every module the build has
produced, so it sees the whole library, not only what one file imports.
It prints each query's answer under the query, at most 40 lines each.
Loading the library takes about 2 seconds, so put several queries in
one call. Run it from the repository root:

```bash
uv run -q --project .claude/skills/rocq-search .claude/skills/rocq-search/rocq_search.py \
  'About eissect' 'Search (_ o _ == _) inside Quince.Algebra.AbExt'
```

Which query to use:

- `About name`: the exact statement of one declaration, and the
  library and line where it is declared. Use this in place of reading
  the lemma's lines. Modules are required, not imported, so a Quince
  name needs its full path (`About Quince.Tensor.AlternatingDet.alternating_det`);
  a pattern such as `Search (IsMultilinear det)` needs full paths too.
  `Search "part_of_name"` finds a name without its path.
- `Search _ inside Quince.Dir.File`: every declaration of one module,
  with its type. This is a module's API.
- `Search (pattern) inside M1 M2`, `Search "part_of_name"`, or
  `SearchRewrite (_ + 0)`: by the shape of the type, or by part of the
  name.
- `Locate name` or `Locate "notation"`: where a name or a notation
  comes from.

`inside` and `outside` take module names, never a directory: `inside
Quince.Measure` fails, while `inside Quince.Measure.Integral` works.
Without `inside`, a `Search` also returns Coq-HoTT's lemmas.

Reading the result:

- `-- N modules skipped` lists modules that did not load. Either a
  module they need was rebuilt after them, or their `.vo` is missing.
  That is normal while a batch builds one file at a time. To search a
  skipped module, build it with dune, then search again.
- The search sees the last build. To find what a file you have just
  changed declares, build that file first.
- `… N more lines` means the answer was cut. Narrow the query, or pass
  `--lines N`.
- Exit status 1 means a query failed, and its error is under it. 124
  means the timeout stopped the search, and 137 means the memory cap
  did: narrow the query rather than raise the limits.

The search changes nothing in the repository. It runs `rocq repl` in a
temporary directory, over the built `.vo` files.
