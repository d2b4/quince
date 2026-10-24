---
name: rocq-search
description: Find a Quince lemma or definition by its type, name or module, and read its exact statement, with Rocq's own Search, About, Locate and Print over every built module. Use before reading theories/ with grep, sed or cat.
---

# Search the built library with `rocq repl`

grep finds a lemma only by the words in its source. Rocq's `Search`
finds it by its type, and `About` prints the statement as the kernel
sees it, without the proof. Here they run against every module the
build has produced, so they see the whole library, not only what one
file imports. Loading all of it takes about 2 seconds.

Run this from the repository root. It puts the queries in a temporary
directory outside the repository, and it gives the search a memory cap
and a timeout of its own. Edit only the lines between the `EOF`
markers. Put `Time` in front of each query, so that each query's
output ends with a `Finished transaction` line:

```bash
T=$(mktemp -d)
{ echo 'From HoTT Require Import Basics Types.'
  find _build/default/theories -name '*.vo' \
    | sed 's|^_build/default/theories/|Require Quince.|; s|\.vo$|.|; s|/|.|g'
  cat <<'EOF'
Time About eissect.
Time Search (_ o _ == _) inside Quince.Algebra.AbExt.
Time Search "integral" inside Quince.Measure.Integral.
EOF
} > "$T/q.v"
systemd-run --user --scope --quiet -p MemoryMax=3G -p MemorySwapMax=0 \
  timeout 180 opam exec --switch=. -- rocq repl -q \
  -R _build/default/theories Quince -noinit -indices-matter \
  < "$T/q.v" > "$T/out.txt" 2> "$T/err.txt"; echo "exit $?"
grep -v '^\[Loading ML file\|^Welcome to Rocq\|^Skipping rcfile' "$T/out.txt" \
  | cut -c1-200 | head -80
echo "--- errors"
sed 's/Rocq < //g' "$T/err.txt" | grep -A3 '^> Time ' | grep -v '^> *^'
echo "--- skipped"
sed 's/Rocq < //g' "$T/err.txt" | grep -o '^> Require [A-Za-z0-9_.]*' \
  | cut -d' ' -f3 | sed 's/\.$//'
```

Reading the output:

- The queries print in order, each ending with its `Finished
  transaction` line. A query that failed shows `Finished failing
  transaction` instead, and its error is under `--- errors`.
- If the output stops before the last query's `Finished` line, `head`
  cut it: narrow the earlier queries, or run the later ones on their own.
- `--- skipped` lists the modules that did not load. Either a module
  they need was rebuilt after them, or their `.vo` is missing. That is
  normal while a batch builds one file at a time. To search a skipped
  module, build it with dune, then search again.
- Exit status 124 means the timeout stopped the search, and 137 means
  the memory cap did. Narrow the query rather than raise the limits.
- The search sees the last build. To find what a file you have just
  changed declares, build that file first.

Which query to use:

- `About name`: the exact statement of one declaration, and the
  library and line where it is declared. Use this in place of reading
  the lemma's lines.
- `Search _ inside Quince.Dir.File`: every declaration of one module,
  with its type. This is a module's API.
- `Search (pattern) inside M1 M2`, `Search "part_of_name"`, or
  `SearchRewrite (_ + 0)`: by the shape of the type, or by part of the
  name.
- `Locate name` or `Locate "notation"`: where a name or a notation
  comes from.
- `Print Module M` also lists a module, but it includes each record's
  generated `_rect` and `_ind` declarations, so it is long.

`inside` and `outside` take module names, never a directory: `inside
Quince.Measure` fails, while `inside Quince.Measure.Integral` works.
Without `inside`, a `Search` also returns Coq-HoTT's lemmas. Keep the
`head`: a broad `Search` can print thousands of lines.

The queries change nothing: they run in a fresh process over the built
`.vo` files and write only to the temporary directory.
