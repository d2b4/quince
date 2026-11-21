# Pitfalls: New files

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Section Theorem.`, "[identref] expected after 'Section'": `Theorem` is a
  keyword; give the section another name (2026-11-05).
- "Lexer: Unterminated comment" at the end of a new file: a title in
  italics right after a parenthesis, `(*Title*`, opens a nested comment;
  put the title outside parentheses. "Syntax error: illegal begin of
  vernac" at a header line: a `*)` inside it, as `[(ρ, *)]`, ends the
  comment there; write the point another way (2026-11-05).
- A new file or lemma that already exists: a file name taken by an
  unrelated file gets overwritten. `git ls-files theories | grep <Name>`
  before creating a file, and `Search` a lemma the hint does not list
  with the rocq-search skill before writing it (2026-11-04).
- "audit/dune.inc does not name the directories that declare a Theorem"
  from `make verify` after the first `.v` file of a new directory: run
  `python3 scripts/check_assumptions.py --dune > audit/dune.inc` and
  commit the file with the batch. Add the directory to an `Original-`
  ledger file and its line in `docs/sources/ledger.md` too, or
  `scripts/ledger.py --write` refuses the file (2026-11-21).
- A header's citation (line range, theorem number, author credit) that
  the work does not bear out, because it came from memory, from
  upstream's comment or from a neighbouring header: take each from the
  work. Print a range's first and last lines from the pinned checkout
  (`awk 'NR==a||NR==b'`), read a paper upstream cites before repeating
  it, and take an upstream credit from the file or from `git log --follow
  --format='%an %ad'` on it (2026-11-11).
- "Auto packing the repository in background" from `git log` in an
  upstream checkout: the read starts `gc --auto`, which writes into a
  checkout that must stay read-only, and a `-S` search runs past the Bash
  limit. Run `timeout 60 git -c gc.auto=0 -c maintenance.auto=false log
  ...`, and prefer `--follow -- <path>` to `-S` (2026-11-11).
- A cited work not in the daily library, a dead author's link (it returns
  HTML), or a bot check ("Client Challenge" from link.springer.com,
  "Making sure you're not a bot!" from a DSpace repository) that curl and
  WebFetch both get: look further before marking the work "not read".
  Course notes are on the course's own page (MIT OCW's
  `pages/lecture-notes/`); `https://archive.org/wayback/available?url=<page>`
  names a snapshot, and `http://web.archive.org/web/2025id_/<URL>` returns
  the file itself; OpenAlex (`api.openalex.org/works/doi:<doi>`) lists
  the repositories that hold a copy (2026-11-20).
- grep on a PDF's extracted text finds only the headings, because the
  text is symbol soup: render each page the citation names and read the
  image. An author's copy without printed page numbers is cited as
  "author's copy" with the PDF page (2026-11-07).
