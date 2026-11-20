# Entry documents, one per kind of work

A batch is one kind of work. Each kind has a short entry document that
lists what it reads, in order, and what it leaves behind, so a session
reads the documents its batch needs and no others. A rule is stated
once, in the file where it applies; an entry document points at it.

| Kind | Selected by ([selecting-sources.md](../selecting-sources.md)) | Entry document |
| --- | --- | --- |
| Review, and the audit that rides with any batch | item 1, and the audit's own count | [review.md](review.md) |
| Defect fix | item 2 | [defect-fix.md](defect-fix.md) |
| Porting: a foundation gap or a map row | items 3 and 4 | [porting.md](porting.md) |
| A mechanical change across many files | items 2 and 3, when the work is one rewrite | [mechanical-change.md](mechanical-change.md) |
| The candidates' sort | on demand, under item 4 | [citation-sweep.md](citation-sweep.md) |

## Every batch

1. **Resume or select.** [GOAL.md](../../../GOAL.md)'s "Current batch"
   names a batch in progress, which is finished first. Otherwise take
   the first unblocked item of "Choosing the next gap" in
   [selecting-sources.md](../selecting-sources.md); the item says which
   kind of work it is.
2. **Is the audit due?** One file is audited per five qualifying
   commits ([reviewing.md](../reviewing.md), "When a review is due",
   says which commits qualify), in whichever batch comes next. The last
   line of [audit-log.md](../../sources/audit-log.md) gives the last
   audit's parent hash. Count the qualifying commits that
   `git log --format='%h %s' <parent>..` lists, the audit's own commit
   among them; at five, this batch also does the audit in
   [review.md](review.md).
3. **Plan.** Write the plan into "Current batch" before building, as
   the standing goal says.
4. **Build**, by the kind's entry document. A cosmetic finding that
   waits on a file the batch changes is fixed with it
   ([reviewing.md](../reviewing.md), "Cosmetic findings").
5. **Land.** `git add` every new file first, since `check_standards`
   reads `git ls-files`. Go through
   [review-checklist.md](../review-checklist.md). Run
   `python3 scripts/verify.py` in the foreground; it must exit 0.
   Clear "Current batch" to `(none)`, commit the batch as one commit
   with its plan in the message, and push.

## When something else happens

- **An owner decision arrives** (relayed by another session). Record
  it before anything else, by "When a decision arrives" in
  [decisions.md](../decisions.md): a session that ends first loses it.
- **A step fails.** Search the [pitfalls](../pitfalls.md) by the error
  text. A trap you met and solved gets an entry there, in the file of
  its tool; search before adding.
- **A script or tool is wrong.** Add a dated line to
  [backlog.md](../backlog.md).
- **A rule here is wrong, unclear, or contradicts another.** Correct a
  plain error (a dead pointer, a statement the repository has
  overtaken) in the batch that finds it, and say so in the commit
  message. Where two rules contradict, or the fix would change what a
  rule asks, write the question under "Questions for the owner" in the
  backlog ("Changing these documents" in
  [the process README](../README.md)).
- **The owner must decide.** Write the question under "Questions for
  the owner" in the backlog, with the options and what each costs, and
  take the next item.
