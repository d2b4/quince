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

### 2026-11-20: the target state for the reals, and the closing of the constructive route

Relayed by another session on 2026-11-20. The reasons, measurements and
literature are in the owner's note of 2026-11-19 on the reals in a
constructive library (outside the repository); its "Target State" and
"Plan" sections are to be read before step 1. The relay, in its own
words:

**The target: classical by design, with constructive islands.**
- **One type.** Analysis, measure and probability are stated at `R`,
  under the Stdlib's names. No theorem is stated over `RealsModel` or
  another abstract type of reals.
- **The order.** `Rle` stays "`<` or `=`".
- **Total operations.** They keep their stated values off the domain,
  and the standards list those values.
- **Classical principles.** Excluded middle and choice stay hypotheses
  of the theorems that need them. Add no class for LPO, WLPO, LLPO or
  Markov's principle.
- **`Univalence`** stays on the reals.
- **Automation** stays classical.
- **The constructive islands** are the "Reals, constructive" rows in
  `Numbers/`.
- **The audit's excluded-middle count** is a report, not a goal.

**Do not:**
- change the definition of `Rle`, `Rabs`, `Rmax`, `Rmin`, `Rinv`,
  `Rpower` or `power`;
- re-prove classical theorems to lower the count;
- add a constructive `linarith`, or narrow `Univalence`;
- state analysis over an abstract reals interface.

**Work, in this order:**
1. **Record the target and close the route.** One batch, documents
   only, together with step 2.
   - In `docs/standards/proofs.md`, replace "the constructive route is
     paused" with the target in brief.
   - Mark `docs/plans/reals-constructive-route.md` closed, keeping its
     measurements. Reopen it only on a new fact: a mapped subject whose
     sources are constructive analysis over `R`; a reader outside the
     project who asks; or a change in Coq-HoTT that removes a measured
     cost.
   - Correct the map rows that call a file constructive or free of
     excluded middle when its declarations bind it. The note found
     these stale: `Analysis/CauchyComplete`, `IncrementBound`, `FTC`,
     `Complex` and `ComplexExp`. Check each candidate row against its
     file's binders.
   - Leave dated records, such as the citation sweep, as written.
   - In `docs/vision.md`, after the sentence "The library is
     constructive unless a theorem assumes otherwise: …", add this
     sentence: "Analysis over the real numbers is classical by design:
     its sources are classical, so its theorems take excluded middle
     and choice as hypotheses, and constructive results live in the
     number systems built for them."
2. **List the conventions.** Same batch as step 1, with no sweep and no
   change to a definition.
   - In `docs/standards/proofs.md`, give the value each total operation
     takes off its domain: `/ 0 = 0`, `sqrt` and `ln` at `x ≤ 0`, `tan`
     where `cos` vanishes, `0 · ∞ = 0`, `ediff ∞ ∞ = 0`, and any others
     you find.
   - Add the rule for the two powers: `Rpower` (the Stdlib's) is `1` at
     a base `≤ 0`, and `power` (FormalML's) is `0` there. A statement
     whose base may be zero uses `power`.
   - Add one line to `docs/process/review-checklist.md`: where the
     source has a side condition, the statement has it too, or the
     header says the convention is meant.
3. **Report choice in the audit.** One batch, report only, with no
   failure condition and no sweep.
   - `make verify`'s summary gains a line counting the audited theorems
     whose type binds a choice class (`HasTrChoice`,
     `HasDependentChoice`).
   - It also splits the `Univalence` count into theorems over the reals
     and the rest.
   - Change `scripts/check_assumptions.py` and its test.
4. **Two new map rows in section 2,** taken at their ordinary place in
   the selection order, after defects. The uniqueness row comes first.
   - **(a) Uniqueness.** Any two `RealsModel`s are isomorphic as
     ordered fields, by a unique isomorphism. Use new files only. It
     may need no more than `Funext`, but that is untried. Stop after
     three batches and write a backlog line saying what is stuck.
   - **(b) The instance, low priority.** Under excluded middle, `R` is
     an `IsConstructiveOrderedField` and an `IsConstructiveReals`. An
     optional second file proves that `R`'s `≤`, maximum and inverse
     agree with `cut_le`, `cut_max` and `cut_recip`; drop it first. Any
     lemma that would need a change to `Reals/Dedekind.v` or
     `Reals/Structure.v` is listed in the header and left.

If an item conflicts with the repository or with a decision thought
still to stand, that item is left, and the commit message and one
backlog line under the owner's questions say why.

Conflicts found when recording: none checked beyond these. The phrase
"the constructive route is paused" is in `docs/standards/proofs.md`, and
`docs/plans/reals-constructive-route.md` exists. Steps 1 to 3 are not
map rows or foundation gaps yet; folding enters them where selection
finds them.
