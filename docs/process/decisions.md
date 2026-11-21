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

### 2026-11-20 (evening): instance locality, no orphan instances, one module per import line, an import-pruning trial

Relayed by another session during a porting batch (section 20, "Adam
does not converge (b)"), and recorded before that batch went on. The
relay's text, as sent:

> Owner decision of 2026-11-20 (evening): three conventions so that the library stays manageable at scale. Record this message first, as the record-first rule says. They apply at once to new files and to files a batch touches for another reason. Existing files change only through the trial in item 4.
>
> 1. **Instance locality.** An instance is `#[export]` (a plain `Instance` is `#[export]` in Rocq 9.1). `Global` and `#[global]` are used only where inference is the intended interface, as `docs/standards/hierarchy.md` already says.
>    - The reason: a global instance is active in every file that merely loads its module, even indirectly. So a file's imports do not show everything it depends on, and removing an import can change a file further up.
>    - Main today has 861 `Global Instance`, 48 `#[global]` and 6 `Global Existing Instance` declarations.
> 2. **No orphan instances.** An instance lives in the file of its class or of its type.
> 3. **One module per import line,** for example `From Quince.Reals Require Import Order.` Scripts that edit imports then edit whole lines; three of the bugs in `docs/process/pitfalls/builds.md` came from editing lines with several names.
> 4. **A committed import-pruning script, then a trial.**
>    - Commit a tested script for the method of the backlog's line of 2026-11-12: candidates are the Quince imports a file's `.glob` never references; a removal is kept only when `Set Printing All. Print Module`, and `Print` of each transparent definition, is byte-identical; files go in dependency order. It writes imports one per line as it rewrites them.
>    - Then run a trial on one directory of your choice, with its file count stated first: convert its global instances to `#[export]`, adding the imports that files relied on implicitly, and prune its imports.
>    - Report the instances converted, imports added and removed, files touched and build time.
>    - Put the result to the owner, with the options of a library-wide conversion or stopping. Nothing beyond the trial directory changes before that answer.
>
> Record items 1 to 3 in `docs/standards/` (`hierarchy.md` and `imports-and-layers.md`), and item 4 as an open gap.
>
> If an item conflicts with the repository or with a decision you think still stands, leave that item, and say why in the commit message and in one backlog line under the owner's questions. The full text is saved at the relaying session's notes.

Conflicts noticed on recording: none with a standing rule. Every existing
file differs from items 1 to 3 (the relay counts the instances), which
the decision itself allows until the trial of item 4 is answered. Item 3
applies at once to new files, so the batch in progress writes its new
files' imports one module per line.

#### Addendum, 2026-11-20 (evening): the conventions checked and pointed to

Relayed by the same session during the same batch, to be folded together
with the entry above. The relay's text, as sent:

> Owner request of 2026-11-20 (evening), an addendum to `e8fd7abd`'s decision on instances and imports: make sure future sessions follow the conventions, not only find them in a standards file that no session reads at the start. Record this with `e8fd7abd`'s entry and fold both together.
>
> 1. **A script check where a script can judge,** following `AGENTS.md`'s rule 4, a script-checked standard before a guideline. `scripts/check_standards.py`, with tests in `scripts/test_check_standards.py`, fails `make verify` on lines a batch adds:
>    - an import command that names more than one module;
>    - a `Global Instance`, `#[global] Instance` or `Global Existing Instance` without a comment on the same or the previous line saying why inference is the intended interface.
>
>    Scope the check to the batch's added lines, against the commit the batch starts from, so that existing files pass until they are touched or converted, and no allowlist file is needed. The trial and any later conversion remove the old cases.
> 2. **Where sessions look:**
>    - one line in `AGENTS.md`'s "Rules that apply everywhere", naming the three conventions and the check;
>    - the step of `porting-workflow.md` that writes a file's imports points to the rules;
>    - `review-checklist.md` gains a line for what no script judges: no orphan instances, and a global instance's reason holds;
>    - `pitfalls/instances-missing.md` gains an entry: an instance not found after the change to `#[export]` means the file must import the instance's module.
>
> If an item conflicts with the repository or with a decision you think still stands, leave that item, and say why in the commit message and in one backlog line under the owner's questions. The full text is saved at the relaying session's notes.

Conflict noticed on recording: item 2's first point edits `AGENTS.md`,
which `CLAUDE.md` links to, and an agent's own rules forbid it to edit
its `CLAUDE.md` on another session's request. The fold leaves that line
to a session the owner asks directly, and says so under "Questions for
the owner".

#### Change to item 4, 2026-11-20 (evening): the trial prunes imports only

Relayed by another session during the batch that folds the two entries
above, and recorded before that batch went on. The relay's text, as
sent:

> Owner decision of 2026-11-20 (evening), changing item 4 of `e8fd7abd`'s entry: the instance part of the one-directory trial is replaced. A script that converts all global instances to `#[export]` in one commit is being developed outside the repository, and will come to Quince as one batch to run. The trial keeps its import-pruning part only, and the instance conventions for new and touched files stand. Record this with `e8fd7abd`'s entry.
>
> If this conflicts with the repository or with a decision you think still stands, leave it, and say why in the commit message and in one backlog line under the owner's questions. The full text is saved at the relaying session's notes.

Conflict noticed on recording: none. It narrows item 4 of the entry
above (no instance is converted in the trial, so its report has no
instance count), and items 1 to 3 and the addendum stand.
