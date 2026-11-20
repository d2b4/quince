# Owner decisions

Arriving decisions and requests from the owner, before they are folded
into the rule files, the concept map or the backlog. Once folded, an
entry leaves this file, so no batch needs to read it and no register
grows with the work.

Decisions before 2026-11-17 were folded as they arrived; each standing
rule carries `(owner, date)` in the rule file it changed. Decisions of
2026-11-17 to 2026-11-19 were folded when this file took its present
form; their full relayed text is
`git show 09d8ce30:docs/process/decisions.md`, and
`git log -p -- docs/process/decisions.md` keeps every decision as
relayed. A file header, plan or script that cites `decisions.md` with a
date resolves through that log.

## When a decision arrives

The record comes first, in a commit of its own, and a folded entry
leaves this file (owner, 2026-11-20).

1. **Record it at once,** before going on with the batch: add a dated
   section under "Arrived, not yet folded" below, with what was asked,
   the owner's own words where the relay quotes them, and anything in
   the repository or in a standing decision that it conflicts with. A
   session that ends first loses the request (2026-11-16).

   Commit and push the record alone, without waiting for the batch in
   progress, because a record that waits for a long batch
   looks lost to the sender, who then asks the owner again
   (2026-11-18). Name the file to `git commit`, which then commits it
   and nothing else, whatever the batch has staged or changed:

   ```bash
   git commit -m 'Decision: <subject>' -- docs/process/decisions.md
   ```

   The commit changes nothing under `theories/`, `scripts/` or
   `audit/`, so it needs no verify run, and it is not a batch: nothing
   counts it.

   If the push is rejected because `main` moved, and the tree is dirty
   with the batch in progress, run `git stash push --include-untracked`,
   `git pull --rebase origin main`, push, then `git stash pop`. If any
   step conflicts, stop there and keep the local state (owner,
   2026-11-20, morning).
2. **Fold it,** in the same batch or the next:
   - each standing rule goes into the rule file where it applies, with
     `(owner, date)` and its reason, replacing what it supersedes
     there and not added beside it;
   - each piece of work goes where selection finds it: an entry under
     "Open foundation gaps" or a row in the concept map, or a backlog
     line;
   - a conflict is said in the commit message, and what the owner must
     settle goes under "Questions for the owner" in the backlog.
3. **Delete the entry** in the commit that finishes folding it, naming
   in that commit message where each part went. `git log -p --
   docs/process/decisions.md` keeps the relayed text permanently.

A decision that revises an earlier one replaces it in the rule file;
the rule file states only the rule now in force.

## Arrived, not yet folded

### 2026-11-20: seven changes to the vision

Relayed by another session on 2026-11-20. The owner asks for changes 0
to 6 below to `docs/vision.md`, as given, from a review of the 2026
literature on AI and formal mathematics; the reasons and citations are
in the owner's own note, outside the repository. Each "Current" passage
matches `docs/vision.md` at `f72154cc`; wording may adapt only where the
vision has moved since. They are made in one batch after the batch in
progress lands: documents only, with no `.v` file and no build. Change 7
of the note, a test of breadth in the audit, waits until the audit's
run-time gap lands and is not made now. The vision says nothing about
opening the repository; the owner has not decided that. No session gets
a new step or record from these changes. If a change conflicts with the
repository or with a decision that still stands, that change is left,
with the reason in the commit message and one line under "Questions for
the owner" in the backlog.

Conflicts found on recording: none. `docs/vision.md` has changed since
`f72154cc` only in `776475f7`, and the five "Current" passages are
still there. Change 7 was held back at first; the owner adopted it
later the same day (below), to be folded in the same batch.

The changes, as relayed:

#### Change 0: the kernel's claim

Current (opening, third paragraph):

> Agents write more than
> anyone could review by hand, but Rocq checks every proof and rejects a
> wrong one whoever wrote it, which is what makes it reasonable to let
> agents work unattended.

Proposed:

> Agents write more than
> anyone could review by hand, but Rocq checks every proof and, short of
> a bug in Rocq itself, rejects a wrong one whoever wrote it, which is
> what makes it reasonable to let agents work unattended.

#### Change 1: definitions among the open questions

Current (same paragraph):

> The harder questions are the ones Rocq cannot
> answer: whether a statement is the theorem it claims to be, and whether
> the definitions written in one session fit those written in the last.

Proposed:

> The harder questions are the ones Rocq cannot
> answer: whether a definition defines what its name says, whether a
> statement is the theorem it claims to be, and whether the definitions
> written in one session fit those written in the last.

#### Change 2: what a reader must read

Add after the opening's last paragraph ("The library is meant to be
used, …"):

> A reader should not have to read a proof to trust it. To trust a
> theorem, a reader reads its statement, the definitions the statement
> names, and the assumptions it carries; Rocq checks the rest. The
> library keeps that part short and close to its source, because the
> scarce resource in checking is a person's attention, not machine
> time.

#### Change 3: Quince beside Lean

Add after the paragraph in "One broad library" that ends "a theorem
about one would not apply to the others":

> Most formal mathematics now lives in Lean, around Mathlib, and so do
> the libraries other agents are building, which extend Mathlib and
> defer to its design. Quince makes the same choice of one curated
> hierarchy in a different foundation, for the reasons under "Built on
> foundations". The cost is that Lean's tools and libraries do not carry
> over, and Quince's results do not reach Mathlib's users.

#### Change 4: what Quince adds, and credit

Current (start of "Drawn from the literature"):

> The mathematics in Quince is known mathematics, and Quince claims no
> result as new. What it adds is the formal proof.

Proposed:

> The mathematics in Quince is known mathematics, and Quince claims no
> result as new. What it adds is a checked proof, on one hierarchy, that
> later work can use. A file is written here, following its source; when
> the proof follows an earlier formalization's route, the file names
> that work too. A claim that a result had no earlier formal proof is a
> search result, and it gives the date of the search.

#### Change 5: definitions in the main risk

Current ("Drawn from the literature", third paragraph, end):

> An agent
> that is stuck can add a hypothesis, drop a case or use a narrower
> definition, prove the weaker statement, and cite the full theorem, and
> Rocq will accept it. This is the main risk in a library that machines
> grow.

Proposed:

> An agent
> that is stuck can add a hypothesis, drop a case or use a narrower
> definition, prove the weaker statement, and cite the full theorem, and
> Rocq will accept it. An agent can also define a structure that differs
> from the standard one, and every theorem that names it inherits the
> difference. These are the main risks in a library that machines grow,
> and the second is the costlier, because one wrong definition spreads
> to every file built on it.

#### Change 6: what agent review can claim, and the open question

Current (end of "Written by agents"):

> Quince asks a harder question: whether one
> library can hold together across many independent sessions. The reviews
> and audits are how the test is kept honest, and a defect that a review
> finds counts as progress.

Proposed:

> Agents have since produced checked proofs at far larger scale in
> Lean. What is still open is whether such work can be read, navigated
> and built on, and Quince asks it as a question about one library:
> whether it can hold together across many independent sessions. The
> reviews and audits are how the test is kept honest, and a defect that
> a review finds counts as progress. They are agents' work, not peer
> review; until people outside the project read and use the library,
> Quince claims what Rocq checks and what its audits find, and no more.

#### Change 7, adopted later on 2026-11-20

Relayed by another session: "adopt change 7, now that the audit's
run-time gap has closed (`29ebc503`)", folded in the same batch as
changes 0 to 6.

1. **The vision.** At the end of "How work is chosen", replace

   > What matters is how much of the map is proved, what those theorems assume, and how well their statements hold up under audit.

   with

   > What matters is how much of the map is proved, what those theorems assume, how well their statements hold up under audit, and whether a theorem from a mapped subject's sources can be stated with the definitions the library has.

2. **The audit.** Add one line to `docs/process/reviewing.md`, where the
   audit's steps are: the audit tries to state one theorem from the
   audited file's source using the library's definitions. If it cannot,
   it files the missing definition as a gap.
   - It writes no proof.
   - It keeps no record beyond that gap.
   - It is one small step per audit.

Conflicts found on recording: none; the passage in item 1 is in
`docs/vision.md` (wrapped over three lines), and "The audit" in
`reviewing.md` lists the audit's steps.

### 2026-11-20: `StatsBook/` joins the import-layer check

Relayed by another session on 2026-11-20, answering the backlog
question from `f72154cc` on `StatsBook/` and the import-layer script:
"No reason for the exception was ever recorded, and `StatsBook/`'s
imports fit its row today, so the exception is a gap. `StatsBook/`
joins the script's `LAYER_IMPORTS` check. Do it in your next batch,
together with the vision changes if that fits, and remove the backlog
question."

Conflicts found on recording: none; the backlog line of 2026-11-20 under
"Questions for the owner" is the question it answers.
