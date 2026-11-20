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

### 2026-11-20 (morning): fixes to the merged guidelines

Relayed by the session that monitors these runs; the owner's text,
with one name left out (a sibling repository's, written here as "the
sibling repository"):

> One batch of fixes to the guidelines just merged. The fixes come from
> a second independent review, which found no owner decision lost.
> Record this message first, as the record-first rule says. Then take
> the fixes as your next batch, after the batch in progress lands. Edit
> documents only, with no `.v` file. Run `make verify` only if a script
> changes.
>
> 1. **S15-18 is a mechanical change.** The concept map's "one batch
>    per directory" is replaced by `entry/mechanical-change.md`, whose
>    rule is the owner's of 2026-11-19 (evening): a committed script, a
>    count over all remaining files before the first batch, and the rest
>    in at most two batches. Reword the entry's fix line to say so. The
>    next S15-18 batch follows it.
> 2. **Guard rail 1 in `entry/mechanical-change.md`.** A change whose
>    only effect on `About` is argument order or implicit status counts
>    as source text, not as "what Rocq checks". The test is whether a
>    theorem's statement, hypotheses or axioms change. The classical
>    refactor would have passed the gate as worded, by changing argument
>    order alone.
> 3. **Bring the sibling repository's gates into
>    `mechanical-change.md`,** matching its
>    `docs/process/mechanical-changes.md`:
>    - the rail applies past about 20 files, callers included;
>    - pause and file a backlog question when a request has no count,
>      or when more than 20% of files are skipped or reverted;
>    - no `About` constraint that the owner did not ask for.
>
>    Make `AGENTS.md`'s summary say "files", as the rail does.
> 4. **Cosmetic findings** (`reviewing.md`, `entry/defect-fix.md`). A
>    batch that fixes waiting cosmetic entries fixes only those entries,
>    not every instance of the class across the library. A
>    library-wide class sweep of a cosmetic kind is a mechanical change
>    and goes under item 1's rule.
> 5. **A `Decision:` push when main moved.** Where the record-first
>    rule is stated, add: if the push is rejected and the tree is dirty,
>    run `git stash push --include-untracked`, `git pull --rebase origin
>    main`, push, then `git stash pop`. If any step conflicts, stop and
>    keep the local state.
> 6. **Small items:**
>    - `porting-workflow.md`: list the port kind `original` with the
>      others, and add `git add` before `verify.py`, as
>      `entry/README.md` has it.
>    - `entry/citation-sweep.md`: proposed rows go to the backlog's
>      "Questions for the owner" as well.
>    - `imports-and-layers.md`: name `Hierarchy/`'s self-imports, and
>      give one clause on why `StatsBook/` is not checked by script.
>    - `reviewing.md`: one clause of reason for "at most one batch in
>      six".
>    - `backlog.md`: delete the entries that are finished, and the
>      audit logs that git holds. Fix the stale `Reals/Dedekind` path
>      (now `Reals/Structure`).
>
> If an item conflicts with the repository or with a decision you think
> still stands, leave that item, and say why in the commit message and
> in one backlog line under the owner's questions.

Possible conflicts, for the batch that folds it:
- Item 3's "no `About` constraint that the owner did not ask for"
  against S15-18's entry in the concept map and "Fixing a finding" in
  `reviewing.md`, which ask that `About` before and after differ only
  by the dropped binder. Settled by the next entry.

### 2026-11-20 (morning, second): what item 3 bars

Relayed by the same session, answering the conflict above; the
owner's text:

> Comparing `About` before and after is allowed as a cheap scripted
> check that a change is only what it says. What item 3 bars is
> requiring other `About` differences, such as argument order or
> implicit status, to be avoided or reworked.
>
> S15-18 keeps its comparison and treats an order-only difference as a
> pass. Word item 3 of the guard rails that way in the fixes batch.
- Arrived while the first S15-18 batch under the mechanical-change
  rule was being built (`Topology/`, `Measure/`, `Tensor/`,
  `Learning/`, after a count over all 177 remaining files); that batch
  lands first, as the decision says.
