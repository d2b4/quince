# Reviewing the library

Defects are fixed before new nodes, but fixing them does not find them.
A review reads one section of the library that has already landed and
records what it finds as known defects, so the
[selection order](selecting-sources.md) takes them next.

## When a review is due

A review is due when five qualifying commits have landed on `main`
since the last commit whose subject begins `Review:`. A commit
qualifies unless it is a `Review:` commit or a known-defect fix, whose
subject cites a defect ID (or, before 2026-10-20, the words "known
defect"). A commit that changes no file under `theories/`, such as a
"Concept map: hints" commit, does not qualify either (settled
2026-11-17): a review reads landed library files, and such a commit
lands none. After a review that found nothing, the next one waits for ten
qualifying commits instead of five. `git log --format=%s` answers it,
so nothing records the count. A review is not due while the concept
map's "Known defects" list has three or more open items: those are
fixed first.

At most one batch in six is a review.

## The audit

By the owner's decision of 2026-11-07, relayed by another session, every
review batch also audits one file against its source, to estimate the
rate of errors the regular process leaves undetected. When reviews are
held back (three or more open defects, or ten commits after an empty
review), one file is still audited per five qualifying commits, in
whichever batch comes next.

- **Which file.** The candidates are the files under `theories/` that
  cite a source and whose map section has had at least one `Review:`
  commit. Sort their paths, read the batch's parent commit hash as a
  hexadecimal number, and take the file at that number modulo the
  count. Record the hash and the count.
- **What is checked.** The file's main statements against the cited
  source, read in the source, not recalled. An error is: a statement that
  differs from its citation without naming the difference (the citation
  check of [review-checklist.md](review-checklist.md)); a definition that
  does not define what its name and docstring claim; a hypothesis that
  cannot be satisfied; or a map row claiming more than the file proves.
  Style and organisation are not errors here; the review covers them.
- **What happens.** A small error is fixed in the batch; a larger one is
  recorded as a known defect with its ID. Either way it is logged.
- **The record.** One line per audit in
  [audit-log.md](../sources/audit-log.md): date, hash and count, file,
  source and locator read, verdict (no error, or the error's kind), and
  whether the file had been through the citation sweep.
- **The estimate.** The review's commit message gives the running
  totals: audits `n`, errors `k`, the rate `k/n` with a 95% Wilson
  interval, and the same for swept and unswept files apart. The auditor
  is the same kind of session as the author, so the rate is a lower
  bound.

## What one review covers

One section of the [concept map](../concept-map.md): the one whose last
`Review: section N` commit is oldest. A section never reviewed counts as
oldest, and ties go in map order. Section 0, the kernel, is not
reviewed, nor is a section none of whose rows is present (so far
skipped in practice, as the 2026-10-21 review of section 10 did;
written here 2026-10-22).

## How to look

Every review also reads the map's "Open foundation gaps" and "Known
defects", whichever section it covers: those shared entries belong to no
section (owner, 2026-11-19, [decisions.md](decisions.md)).

Start from cheap signals, then read only what they point at:

- the standards script's line-count warnings for the section's files;
- a declaration name, or a statement of the same shape, in two files;
- declarations that nothing else in `theories/` uses;
- proofs much longer than their neighbours;
- section hypotheses (`ExcludedMiddle`, choice, `Funext`,
  `Univalence`) that a later file might make unnecessary;
- a docstring or ledger row that cites a numbered result while the
  statement carries hypotheses the result does not have (a `Context` of
  assumed solutions, bounds or approximations is the usual sign): read
  the result in the source and compare;
- backlog lines that name the section;
- a map row over about 500 characters;
- an import of a section's file that the file compiles without (a finding
  only if nothing in the file uses it, item 8 of the decisions of
  2026-11-18 (late)): remove it
  from a scratch copy and compile that against the built tree, starting
  with the files many others load. Compiling is not enough: an import
  can supply an instance the statements elaborate with, so compare their
  printed form too (pitfalls, "Instance search: missing or wrong instances").

List a module's statements instead of reading it, as for any batch.

## What counts as a finding

- A notion defined twice, or a structure beside one the hierarchy
  already has.
- A lemma proved for a special case that a more general lemma already
  covers, or several lemmas that one general statement would give as
  instances.
- A hypothesis that a file now present makes removable.
- A workaround the backlog marks as removable once something lands,
  such as the hand-written inequality chains that `linarith` replaced
  in `Analysis/`.
- Names or a file split that break the standards; a file over the line
  guideline that splits by subject.
- An import the file does not use
  ([imports-and-layers.md](../standards/imports-and-layers.md)); the fix
  also adds the import to any file further up that relied on it.
- A citation that overstates: a statement that proves part, a special
  case or one step of the numbered result its docstring, header or ledger
  row cites, without saying which
  ([review-checklist.md](review-checklist.md)).
- A map row whose state or Sources cell no longer matches its files; a
  backlog line that is stale.
- An entry under the map's "Open foundation gaps" or "Known defects"
  that records past steps, counts of work done or dated progress, rather
  than its goal, its current state and what is left. The fix rewrites
  the entry to that state in one batch; the history stays in the commit
  messages and moves to no other file, and a pitfall a later session
  needs goes to the pitfalls or standards file where it applies.

A style preference that gains nothing is not a finding. Neither is a
stale derivable reference (which files import a file, where else its
content lives, a hand-kept count): the review deletes it in its own
batch, and a review whose only finding was that counts as empty (owner,
2026-11-19, [decisions.md](decisions.md)).

## What a review produces

A review edits no `.v` file, except to delete a stale derivable
reference from a comment (owner, 2026-11-19). Each finding becomes an entry under "Known
defects" in the concept map, headed by its ID, saying what is wrong, the files involved,
what fixing it gains, what builds on it (so the cost of waiting is
visible), and a fix sized to one batch. A fix that moves a
declaration or adds an import stays inside the layer table of
[imports-and-layers.md](../standards/imports-and-layers.md): S3-7's
fix, importing `Combinatorics/Cantor` into `OrderTheory/`, could not be
taken as written (2026-10-23). The commit's subject is
`Review: section N (<title>)`, and its body lists the findings, or says
nothing was found. A review that finds nothing still counts as the
section's review; it edits no file but the pitfalls section it
consolidates, leaves the map alone, and still commits, so that `git log`
alone records it.

## Consolidating pitfalls

Each review also consolidates one section of the
[pitfalls](pitfalls.md), one file under `pitfalls/`, named by the
heading the index gives it: the one consolidated longest ago. Its commit message records it on a line of its own, `Pitfalls
consolidated: <heading>`, so `git log --format=%B | grep '^Pitfalls
consolidated:'` answers which is next. The commit that first consolidated
the file says `all sections`; ties go in file order, and a heading split
off later counts from its parent's date.

- Merge entries that describe the same trap into one entry per trap.
- Start each entry with what a session would search for: the tactic or
  command, and the exact error text. Then the fix, and one date, the last
  time the trap was met.
- Drop tails that name the file where a trap was first met, unless the
  fix depends on that file.
- Remove entries for tool problems that no longer occur.
- Split a section over about 300 lines by subject into files of their
  own, each with a row in the index, keeping its name as the prefix of
  the new headings, since hints cite sections by name. When
  a hint cites an entry by date or section, keep the citation true.

Whether two entries describe the same trap takes judgment, so no script
checks it. The file reached 2,162 lines and 331 entries by 2026-11-05,
with seven bullets on `strip_truncations`, because nothing removed
entries; consolidating it once and then at each review was the owner's
request of that day. Between reviews, the index asks a session to
search before adding. The sections became files on 2026-11-11, when a
heading's history moved with it.

## Defect IDs

Each finding gets an ID when it is recorded and keeps it until it is
fixed: `S` and the section number, a hyphen, and the next number in
that section's sequence, which runs on across reviews and is never
reused or renumbered. `S15-3` is the third finding recorded for section
15. The first section 2 review's three findings were `S2-1` to `S2-3`
and the second's `S2-4` to `S2-6`; the sequence of a section whose
earlier findings carried no ID starts after the count its review
commits give. A commit that fixes a defect cites the ID in its subject,
as `(fixes S2-5)`.
Take the next number from every ID `git log` mentions,
`git log --format=%B | grep -o 'S15-[0-9]*'`: the review commit that
records a finding names its ID, so the log has every ID used, while the
map keeps only open ones. Search the whole log, not the section's own
commits: a section's ID may be given by another section's review, and a
fix's subject may not cite it (S15-11 came from the section 9 review, so
the fifth section 15 review's findings, first numbered S15-11 and
S15-12, became S15-12 and S15-13; 2026-10-29).

## Fixing a finding

Findings are coherence defects, so the selection order takes them
first, one defect class per batch. A fix batch fixes every instance of
its class across the whole library, not only the reviewed section's: a
duplicated lemma found in one section is merged wherever a copy lives.
"Known defects" lists open defects only: the commit that fixes one
deletes its entry and records the fix in its message. A refactor keeps every statement it does not mean
to change: compare the declaration lines of the changed files before
and after, keep `Print Assumptions` of the main theorems the same or
smaller, and name in the commit message the statements that changed and
why. Dune rebuilds whatever depends on the change, so a passing `make
verify` means the rest still builds.

## Why

Until 2026-10-19 defects entered the map only when a batch happened to
trip over one, as the broken table rows did. Every file added on top of
a defect makes it costlier to fix, so the process now looks for them on
a schedule. Adopted on 2026-10-19 at Dan Blick's request.

On 2026-10-20, again at Dan Blick's request, fix commits stopped
counting toward the next review, fixes became library-wide and defects
got stable IDs. Since the first review on 2026-10-19 there had been 18
reviews, 58 known-defect fixes and only 35 other commits; in four of
the intervals between reviews nothing new landed; and six commits were
each titled "known defect 1 of the section 15 review", the list having
been renumbered after each fix.
