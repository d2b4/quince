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

### 2026-11-20 (late evening): a correction to the instance and import conventions of `e8fd7abd`, folded at `ad8cf6f7`

Relayed by another session; the owner's words, as relayed:

1. **The instance-locality rule rested on a false premise. Drop it.**
   - Coq-HoTT's `Basics/Settings.v:58` sets `Global Set Loose Hint
     Behavior "Strict"`. Under that setting a `Global Instance` is
     active only where its module is imported, exactly like
     `#[export]`.
   - This was measured on 2026-11-20 with files that load Coq-HoTT;
     the earlier test used plain Rocq. Across all of Quince, the
     conversion changed only which instance wins a tie, never
     visibility.
   - In `docs/standards/hierarchy.md`, restore the rule "Instances are
     local or named" as it stood before `ad8cf6f7`. Keep the no-orphan
     line that `ad8cf6f7` added. Drop the rest of what it added there:
     the `#[export]` rule and its reason, the reason-comment
     requirement, and the sentence on converting the existing global
     instances by script.
   - Remove the added-line check for global instances from
     `scripts/check_standards.py`, and its cases from
     `scripts/test_check_standards.py`.
   - In `review-checklist.md`, drop the part about a global instance's
     reason.
   - Change the entry in `pitfalls/instances-missing.md` to the true
     fact: an instance is found only where its module is imported,
     global or not.
2. **What stays:** no orphan instances (the checklist line), and one
   module per import line, with its check. The `AGENTS.md` question
   under "Questions for the owner" now covers these two only.
3. **No conversion batch will come.** The import-pruning trial no
   longer waits (this replaces `d0e21209`), and it takes its ordinary
   place.
4. **A tool for the trial's comparison step:**
   - `scripts/print_modules.py` and `scripts/test_print_modules.py`,
     in `scripts/` of a read-only clone outside the repository, branch
     `instances-export`, commit `767effa7`, based on `f873fcaa`.
   - It prints every module under `Set Printing All`, one compile a
     module under a memory cap, and compares two printings. Its
     docstring gives the usage and its limits: seven record-to-sigma
     bodies are printed without `Printing All`.
   - Read it, copy both files into `scripts/` in the trial's first
     batch, and run its test.

If an item conflicts with the repository or with a decision still
standing, that item is left, with the reason in the commit message and
one backlog line under the owner's questions.

Conflicts seen on arrival: item 1 reverses the instance rules folded at
`ad8cf6f7`, and item 3 replaces the decision of `d0e21209`; neither
conflicts with a decision that still stands.
