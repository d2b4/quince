# Pitfalls: New files

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Section Theorem.`, "[identref] expected after 'Section'": `Theorem` is a
  keyword (2026-11-05).
- A planned file name already taken by an unrelated batch's file,
  overwritten and restored from git: before creating a file, run `git
  ls-files theories | grep <Name>`, and for a lemma the hint does not list,
  `Search` its statement with the rocq-search skill (2026-11-04).
- "Lexer: Unterminated comment" at the end of a new file: a title in italics right after a parenthesis, `(*Manifolds and Differential Forms*`, opens a nested comment in the header. Put the title outside parentheses (2026-11-05).
- A header citing an upstream line range or declaration copied from memory or from upstream's own comment: section 31's EMSpace ranges were off by two to five lines at the pinned commit, and Coq-HoTT's `Homotopy/Hopf` cites arXiv 2301.02636v1's Proposition 2.19, which is 2.15 there, with the authors misnamed. Print the range's first and last lines from the pinned checkout (`awk 'NR==a||NR==b'`), and read a paper upstream cites before repeating the citation (2026-11-07).
- A cited work's PDF that the author's page no longer serves (the LMU links for Hofmann, "Syntax and semantics of dependent types", return HTML): try the Wayback Machine, `https://web.archive.org/web/2016/<the old URL>`, before marking the source unread. Hofmann's 54-page preprint came that way on 2026-11-07, after three batches had marked it unreadable.
- A cited PDF whose extracted text is symbol soup (Fiore, PPDP 2002, and Altenkirch, Hofmann and Streicher, CTCS 1995, on their authors' pages): grep finds only the headings, so render each page the citation names and read the image. Such author's copies carry no printed page numbers; cite them as "author's copy" with the PDF page (2026-11-07).
- "Auto packing the repository in background" from `git log` in an upstream checkout: reading its history (here `--follow` and `-S`) started `gc --auto`, which writes into a checkout that must stay read-only, and the `-S` search ran past the Bash limit. Run history reads as `timeout 60 git -c gc.auto=0 -c maintenance.auto=false log ...`, and prefer `--follow -- <path>` to `-S` (2026-11-11).
- A header crediting an upstream author the upstream file does not name: UniMath's `OrderTheory/Lattice` `Complement`, `Distributive` and `Boolean` carry no author line, and Quince credited Catherine Lelay, 2016, from `Lattice.v`'s; `git log --follow --format='%an %ad'` on each file gives Langston Barrett, 2019. Take a credit from the file or its history (2026-11-11).
