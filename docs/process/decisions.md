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

### 2026-11-20 (evening): the ledger from the headers, and one definition of a chart

Relayed by another session, answering the two 2026-11-20 lines under
"Questions for the owner" in the backlog, which it asks to remove.
The owner's words, as relayed:

1. **The source ledger generated from the headers: option (b), with
   the notes dropped.**
   - Each file's header gains a short provenance line: source,
     module, commit, upstream lines, kind.
   - A script in `make verify` generates the ledger's tables from
     those lines.
   - The ledger's notes are dropped, not kept by file; git keeps
     them. This matches the owner's decision for Loquat's ledger the
     same day.
   - It is a mechanical change over the 3,331 files under
     `entry/mechanical-change.md`, with this file count as the owner's
     go-ahead: a committed script, and at most two batches.
2. **One definition of a chart: option (b).**
   - `IsChart` becomes a definition for `IsModelChart` at `fvec n`,
     and its field uses are renamed in the 67 files.
   - It is a mechanical change that alters only source text, under the
     same rule.
   - Restating `IsSmoothAtlas` as the Banach atlas, option (c), is not
     asked now.

"If an item conflicts with the repository or with a decision you think
still stands, leave that item, and say why in the commit message and in
one backlog line under the owner's questions."

Conflicts seen on recording: none yet checked. Item 1 drops the
ledger's notes, which the standing goal's "ledger row ... with upstream
line count and port kind" and `docs/standards/file-layout.md` describe;
the folding batch checks those rules and restates them.
