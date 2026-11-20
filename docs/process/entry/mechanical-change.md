# Entry: a mechanical change across many files

A mechanical change applies one rewrite to many files: binders moved,
an import dropped, a name changed. It arrives as a known defect, a step
of a foundation gap or an owner's request. The steps common to every
batch are in the [README](README.md).

The row limit of "Sizing a batch" in
[selecting-sources.md](../selecting-sources.md) does not fit such a
change, because the fixed cost of a batch (the plan, the rebuild, `make
verify`) then sets the pace and not the edit. On 2026-11-19 scripted
batches removed a block from about three files a minute, and the last
156 files, taken a few at a time, needed 31 batches.

## The rule

The owner's rule (2026-11-19):

- **Do it with a script committed under `scripts/`** while the change
  runs, so a later session can rerun or repair it; sessions pass
  nothing else on. **The batch that finishes the change deletes the
  script;** git history keeps it (owner, 2026-11-19 (night, later)).
- **Apply it in a few large batches**, not a few files per batch.
- **Each commit message gives the files changed and the files skipped,
  with the reasons.**
- **Hand fixes for the skipped files follow in one batch.** A file that
  still resists is listed in that batch's message and left for one
  later batch.
- **The commit history records the steps.** The map and the plans
  record only what is left.

## Read

1. The rule being applied, in the standard or the map entry that
   states it, with its reason.
2. The script, if an earlier batch committed one; `git log -- scripts/`
   shows what it has been run on.
3. "Fixing a finding" in [reviewing.md](../reviewing.md): which
   statements a refactor must keep, and how to compare them.

## Leave behind

- The changed files, and the script under `scripts/` until the batch
  that finishes the change deletes it.
- A commit message with the files changed, the files skipped and why,
  and what is left.
- The map entry or plan cut to what is left; nothing that logs the
  steps.

## Guard rails

These come from the review of the refactor of 2026-11-19 (owner,
2026-11-20), and the gates of a sibling repository's rule for the same
work (owner, 2026-11-20, morning). They apply to a change of more than
about twenty files, callers included.

1. **Say what the change buys.** Before the first batch, the plan in
   "Current batch" says whether the change alters what Rocq checks or
   only the source text. The test is whether a theorem's statement,
   hypotheses or axioms change, or an audited count; a change whose
   only effect on `About` is argument order or implicit status is
   source text, since the classical refactor would otherwise have passed
   by changing argument order alone (owner, 2026-11-20, morning). A
   source-only rule applies to new and touched files, with no sweep,
   unless the owner asks for the sweep knowing the file count.
2. **Count first.** Run the script over every file without committing,
   and put in the plan how many files it fits, how many it skips and
   why, and how many call sites change. The number of files a rule fits
   decides its cost.
3. **Pause on a missing count or many skips.** When a request gives no
   count, or when more than 20% of the files are skipped or reverted,
   write the question under "Questions for the owner" in the backlog
   and take other work until it is answered: either means the rule
   fits the library worse than the request assumed.
4. **Two readings.** When a rule or a request can be met in two ways
   that change different numbers of files, land a trial of at most
   twenty files in the smaller way, write the question for the owner,
   and take other work until it is answered.
5. **`About` as a check, not a constraint.** Comparing `About` before
   and after is allowed, as a cheap scripted check that a change is only
   what it says. No rule requires another `About` difference, such as
   argument order or implicit status, to be avoided or reworked unless
   the owner asked for it; such a difference passes (owner, 2026-11-20,
   morning, second).
6. **One count towards reviews.** A mechanical change counts once
   towards reviews and audits, however many commits it takes, so that
   its batches do not bring reviews of files it did not change
   ([reviewing.md](../reviewing.md), "When a review is due").
