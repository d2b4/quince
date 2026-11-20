# Reviewing the library

Defects are fixed before new rows, but fixing them does not find them.
A review reads one section of the library that has already landed and
records what it finds as known defects, so the
[selection order](selecting-sources.md) takes them next. Every file
added on top of a defect makes it costlier to fix, so the process looks
for defects on a schedule.

## When a review is due

A review is due when five qualifying commits have landed on `main`
since the last commit whose subject begins `Review:`, with these
limits:

- **Which commits qualify.** A commit qualifies unless it is a
  `Review:` commit, a known-defect fix (its subject cites a defect ID),
  or a commit that changes no file under `theories/`. A review reads
  landed library files, and those commits land none. Without this rule
  reviews and their fixes would feed each other and nothing new would
  land (owner, 2026-10-20). The commits of one mechanical change
  ([entry/mechanical-change.md](entry/mechanical-change.md)) count as
  one, so that its batches do not bring reviews of files it did not
  change (owner, 2026-11-20).
- **After a review that found nothing,** the next one waits for ten
  qualifying commits.
- **Not while three or more known defects are open:** those are fixed
  first. An entry marked `Waits:` is not counted ("Cosmetic findings"
  below).
- **At most one batch in six is a review,** so that looking for
  defects never takes more than a sixth of the batches that grow the
  library.

`git log --format=%s` answers all of it, so nothing records the count.

## The audit

Every review batch also audits one file against its source, to
estimate the rate of errors the regular process leaves undetected
(owner, 2026-11-07). When reviews are held back, one file is still
audited per five qualifying commits, in whichever batch comes next.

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
- **A theorem stated.** The audit also tries to state one theorem from
  the audited file's source with the library's definitions, so that
  the audit tests the library's breadth as well as its accuracy (owner,
  2026-11-20). If it cannot, it files the missing definition as a gap,
  an absent row in the concept map section where the definition
  belongs. It writes no proof, keeps no record beyond that gap, and is
  one small step per audit.
- **The record.** One line per audit in
  [audit-log.md](../sources/audit-log.md): date, hash and count, file,
  source and locator read, verdict (no error, or the error's kind), and
  whether the file had been through the citation sweep.
- **The estimate.** The commit message gives the running totals: audits
  `n`, errors `k`, the rate `k/n` with a 95% Wilson interval, and the
  same for swept and unswept files apart. The auditor is the same kind
  of session as the author, so the rate is a lower bound.

## What one review covers

One section of the [concept map](../concept-map.md): the one whose last
`Review: section N` commit is oldest. A section never reviewed counts as
oldest, and ties go in map order. Section 0, the kernel, is not
reviewed, nor is a section none of whose rows is present.

Every review also reads the map's "Open foundation gaps" and "Known
defects", whichever section it covers: those shared entries belong to no
section, so no review would otherwise read them (owner, 2026-11-19).

Every review also consolidates one pitfalls file ("Consolidating
pitfalls" below).

## How to look

Start from cheap signals, then read only what they point at. List a
module's statements instead of reading it, as for any batch.

- the standards script's line-count warnings for the section's files;
- a declaration name, or a statement of the same shape, in two files;
- declarations that nothing else in `theories/` uses;
- proofs much longer than their neighbours;
- hypotheses (`ExcludedMiddle`, choice, `Funext`, `Univalence`) that a
  later file might make unnecessary, or that are bound more widely than
  [proofs.md](../standards/proofs.md) allows;
- a docstring or ledger row that cites a numbered result while the
  statement carries hypotheses the result does not have (a `Context` of
  assumed solutions, bounds or approximations is the usual sign): read
  the result in the source and compare;
- backlog lines that name the section;
- a map row over about 500 characters;
- an import of a section's file that the file compiles without. Remove
  it from a scratch copy and compile that against the built tree,
  starting with the files many others load. Compiling is not enough: an
  import can supply an instance the statements elaborate with, so
  compare their printed form too (pitfalls, "Instance search: missing
  or wrong instances"). It is a finding only if nothing in the file
  uses the import
  ([imports-and-layers.md](../standards/imports-and-layers.md)).

## What counts as a finding

- A notion defined twice, or a structure beside one the hierarchy
  already has.
- A lemma proved for a special case that a more general lemma already
  covers, or several lemmas that one general statement would give as
  instances.
- A hypothesis that a file now present makes removable.
- A workaround the backlog marks as removable once something lands.
- Names or a file split that break the standards; a file over the line
  guideline that splits by subject.
- An import nothing in the file uses; the fix also adds the import to
  any file further up that relied on it.
- A citation that overstates: a statement that proves part, a special
  case or one step of the numbered result its docstring, header or ledger
  row cites, without saying which
  ([review-checklist.md](review-checklist.md)).
- A map row whose state or Sources cell no longer matches its files; a
  backlog line that is stale.
- An entry under the map's "Open foundation gaps" or "Known defects"
  that records past steps, counts of work done or dated progress,
  and not its goal, its current state and what is left. The fix rewrites
  the entry to that state in one batch; the history stays in the commit
  messages and moves to no other file, and a pitfall a later session
  needs goes to the pitfalls or standards file where it applies. No
  script check enforces this; it stays a review rule (owner,
  2026-11-19).

Not findings:

- A style preference that gains nothing.
- A stale derivable reference (which files import a file, where else
  its content lives, a hand-kept count). The review deletes it in its
  own batch, and a review whose only finding was that counts as empty
  (owner, 2026-11-19). One in a widely imported `.v` file is left for
  the next batch that edits the file, since deleting it costs the
  rebuild that "Cosmetic findings" below exists to avoid (owner,
  2026-11-20).

## What a review produces

- **No `.v` edit,** except to delete a stale derivable reference from a
  comment in a file that is not widely imported (owner, 2026-11-19). A
  fix is a batch of its own, with a plan and a commit that cites the
  defect, so a `Review:` commit stays a record of what was found.
- **One entry per finding under "Known defects"** in the concept map,
  headed by its ID, saying what is wrong, the files involved, what
  fixing it gains, what builds on it (so the cost of waiting is
  visible), and a fix sized to one batch. A fix that moves a
  declaration or adds an import stays inside the layer table of
  [imports-and-layers.md](../standards/imports-and-layers.md); a fix
  that cannot be taken as written wastes the batch that selects it.
  A cosmetic finding in a widely imported file is filed as waiting
  ("Cosmetic findings" below).
- **A commit** with the subject `Review: section N (<title>)`. Its body
  lists the findings, or says nothing was found, and has the line
  `Pitfalls consolidated: <heading>`.

A review that finds nothing still counts as the section's review. It
leaves the map alone and still commits, so that `git log` alone records
it.

## Consolidating pitfalls

Each review consolidates one file under [pitfalls/](pitfalls.md), named
by the heading the index gives it: the one consolidated longest ago.
`git log --format=%B | grep '^Pitfalls consolidated:'` answers which is
next. The commit that first consolidated the pitfalls says `all
sections`; ties go in file order, and a heading split off later counts
from its parent's date. Nothing else removes entries, and without this
the pitfalls grew to seven bullets on one tactic (owner, 2026-11-05).

- Merge entries that describe the same trap into one entry per trap.
- Start each entry with what a session would search for: the tactic or
  command, and the exact error text. Then the fix, and one date, the last
  time the trap was met.
- Drop tails that name the file where a trap was first met, unless the
  fix depends on that file.
- Remove entries for tool problems that no longer occur, and entries
  that a standard or a script check now prevents.
- Move an entry that holds for the whole library, whatever the tool,
  into the standard where it applies, as a rule with its reason.
- Split a file over about 300 lines by subject into files of their
  own, each with a row in the index, keeping its name as the prefix of
  the new headings, since hints cite sections by name. When a hint
  cites an entry by date or section, keep the citation true.

Whether two entries describe the same trap takes judgment, so no script
checks it. The consolidated file should come out shorter; if it does
not, say why in the commit message.

## Defect IDs

Each finding gets an ID when it is recorded and keeps it until it is
fixed: `S` and the section number, a hyphen, and the next number in
that section's sequence, which runs on across reviews and is never
reused or renumbered. `S15-3` is the third finding recorded for section
15. Stable IDs let a fix cite its defect in its subject, as
`(fixes S2-5)`, after the list above it has changed.

Take the next number from every ID `git log` mentions,
`git log --format=%B | grep -o 'S15-[0-9]*'`: the review commit that
records a finding names its ID, so the log has every ID used, while the
map keeps only open ones. Search the whole log, not the section's own
commits: a section's ID may be given by another section's review, and a
fix's subject may not cite it.

## Fixing a finding

Findings are known defects, so the selection order takes them before
new work, one defect class per batch. A fix batch fixes every instance
of its class across the whole library, not only the reviewed section's:
a duplicated lemma found in one section is merged wherever a copy
lives. A class with many instances that one rewrite fixes is a
[mechanical change](entry/mechanical-change.md).

"Known defects" lists open defects only: the commit that fixes one
deletes its entry and records the fix in its message.

A refactor keeps every statement it does not mean to change: compare
the declaration lines of the changed files before and after, keep
`Print Assumptions` of the main theorems the same or smaller, and name
in the commit message the statements that changed and why. Dune
rebuilds whatever depends on the change, so a passing `make verify`
means the rest still builds.

## Cosmetic findings

A cosmetic finding in a widely imported file is not fixed in a batch of
its own (owner, 2026-11-19 (night)). The two numbers below, 100
importers and three entries counted across files, are the owner's
(2026-11-20).

- **Cosmetic:** an unused import, the wording of a comment or a
  docstring, or anything else that changes no statement and no proof's
  behaviour.
- **Widely imported:** more than 100 files import the file, directly or
  through other files. `python3 scripts/importers.py theories/<path>.v`
  prints the count from dune's dependency file, so the tree must be
  built.
- **Why.** Dune rebuilds every importer of a changed file. The fix of
  S2-20 dropped three unused imports, a 30-second edit, and rebuilt the
  1,435 importers of `Reals/Dedekind`: `scripts/verify.py` reached its
  570 s timeout and the rerun took 6.5 minutes more. The batch took 17
  minutes and changed no statement; the owner's words were "near 17
  minutes between commits to do almost nothing". That is 960 s over
  1,435 files, about two thirds of a second an importer, so past 100
  importers the rebuild alone takes over a minute.
- **Filing.** The entry under "Known defects" starts its fix with
  `Waits:` and the file, as in "Waits: `Reals/Dedekind`". A finding the
  session meets outside a review is filed the same way.
- **Selection** passes over a waiting entry until three wait, on
  whichever files. A waiting entry is not counted among the three open
  defects that hold back a review ("When a review is due"): two that
  wait for months would otherwise let a single other defect hold
  reviews back (owner, 2026-11-20).
- **The fix** goes in with the next batch that changes the file for
  another reason; `grep -n 'Waits:' docs/concept-map.md` lists what
  waits. That batch deletes the entry and cites its ID in the message.
- **Three waiting entries** are fixed together in one defect-fix
  batch, with one `make verify` run.
- **Only the entries.** A batch that fixes waiting entries fixes those
  entries and no other instance of their class across the library: the
  rule exists to bound rebuilds, and a sweep would rebuild every
  importer of every file it touches. A library-wide sweep of a cosmetic
  class is a mechanical change, under
  [entry/mechanical-change.md](entry/mechanical-change.md) (owner,
  2026-11-20, morning).
