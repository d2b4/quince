# Entry documents, one per kind of work

A batch is one kind of work. Each kind has a short entry document that
lists what it reads, in order, and what it leaves behind, so a session
reads the documents its batch needs and no others. The rules stay where
they were written; an entry document points at them and repeats none.

| Kind | Selected by ([selecting-sources.md](../selecting-sources.md)) | Entry document |
| --- | --- | --- |
| Citation sweep, and the candidates' sort after it | item 0 | [citation-sweep.md](citation-sweep.md) |
| Review, and the audit that rides with any batch | item 1, and the audit's own count | [review.md](review.md) |
| Defect fix | item 2 | [defect-fix.md](defect-fix.md) |
| Porting: a foundation gap or a map node | items 3 and 4 | [porting.md](porting.md) |

## Every batch

1. **Resume or select.** Read [GOAL.md](../../../GOAL.md): its standing
   goal is the cycle, and "Current batch" names a batch in progress,
   which is finished first. Otherwise take the highest unblocked item
   of "Choosing the next gap" in
   [selecting-sources.md](../selecting-sources.md); its first sentences
   say which kind it is.
2. **Is the audit due?** One file is audited per five qualifying commits
   ([reviewing.md](../reviewing.md), "When a review is due" says which
   commits qualify), in whichever batch comes next. The last line of
   [audit-log.md](../../sources/audit-log.md) gives the last audit's
   parent hash. Count the qualifying commits that
   `git log --format='%h %s' <parent>..` lists, the audit's own commit
   among them; at five, this batch also does the audit in
   [review.md](review.md). (Audits landed in batches 93, 98 and 103.)
3. **Plan.** Write the plan into "Current batch" before building, as the
   standing goal says.
4. **Build**, by the kind's entry document.
5. **Land.** `git add` every new file first, since `check_standards`
   reads `git ls-files`. Then `python3 scripts/verify.py` in the
   foreground; it must exit 0 (124 is a timeout: run it once more).
   Clear "Current batch" to `(none)`, commit the batch as one commit
   with its plan in the message, and push.

When a step fails, search the [pitfalls](../pitfalls.md) by the error
text rather than reading them at the start. A defect in a script or
tool gets a dated line in [backlog.md](../backlog.md); a trap met gets a
dated entry in the pitfalls file of its tool. The rules in
[AGENTS.md](../../../AGENTS.md) hold for every kind.
