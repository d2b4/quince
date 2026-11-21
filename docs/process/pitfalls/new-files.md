# Pitfalls: New files

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Section Theorem.`, "[identref] expected after 'Section'": `Theorem` is a
  keyword; give the section another name (2026-11-05).
- Comment delimiters in a header. "Lexer: Unterminated comment" at the
  end of a new file: a title in italics right after a parenthesis,
  `(*Title*`, opens a nested comment; put the title outside parentheses.
  "Syntax error: illegal begin of vernac" at a header line: a `*)` inside
  it, as `[(ρ, *)]`, ends the comment there; write the point some other
  way (2026-11-05).
- A new file or lemma that already exists. `git ls-files theories | grep
  <Name>` before creating a file, since a name taken by an unrelated file
  gets overwritten; and before writing a lemma the hint does not list,
  `Search` its statement with the rocq-search skill (2026-11-04).
- A header's citation (line range, theorem number or author credit) that
  the work does not bear out, because it was copied from memory, from
  upstream's own comment or from a neighbouring file's header (ranges off
  by two to five lines at the pinned commit; a proposition number and
  authors that upstream's comment gives wrongly; an author from a sibling
  file): take each from the work. Print a range's first and last lines
  from the pinned checkout (`awk 'NR==a||NR==b'`), read a paper upstream
  cites before repeating the citation, and take an upstream credit from
  the file or from `git log --follow --format='%an %ad'` on it
  (2026-11-11).
- A cited work not in the daily library, or whose author's page no
  longer serves it (the link returns HTML), left marked "not read": look
  for it before giving up. Course notes are on the course's own page (MIT
  OCW's `pages/lecture-notes/` lists each lecture's PDF and the full
  notes, as for 18.102, Spring 2021); a dead author's link is often in the
  Wayback Machine, `https://web.archive.org/web/2016/<the old URL>`
  (2026-11-14).
- grep on a cited PDF's extracted text finds only the headings, because
  the text is symbol soup: render each page the citation names and read
  the image. Such authors' copies carry no printed page numbers; cite them
  as "author's copy" with the PDF page (2026-11-07).
- "Auto packing the repository in background" from `git log` in an
  upstream checkout: reading its history starts `gc --auto`, which writes
  into a checkout that must stay read-only, and a `-S` search runs past
  the Bash limit. Run history reads as `timeout 60 git -c gc.auto=0 -c
  maintenance.auto=false log ...`, and prefer `--follow -- <path>` to `-S`
  (2026-11-11).
- A source's PDF behind a bot check ("Client Challenge" from
  link.springer.com, "Making sure you're not a bot!" from a DSpace
  repository such as the Saarland one): curl and WebFetch both get the
  challenge page. The Internet Archive often holds the repository's copy:
  `https://archive.org/wayback/available?url=<landing page>` names a
  snapshot whose HTML links the bitstream, and
  `http://web.archive.org/web/2025id_/<bitstream URL>` returns the PDF
  itself. OpenAlex (`api.openalex.org/works/doi:<doi>`) lists the
  repositories that hold a copy (2026-11-20).
- The first `.v` file of a new directory. `make verify` fails with
  "audit/dune.inc does not name the directories that declare a
  Theorem": run `python3 scripts/check_assumptions.py --dune >
  audit/dune.inc` and commit the file with the batch; and add the
  directory to an `Original-` ledger file and its line in
  `docs/sources/ledger.md`, or `scripts/ledger.py --write` refuses the
  file (2026-11-21).
