# Research process

Quince grows by re-proving results from other libraries and books into
one hierarchy, toward the [vision](../vision.md). This directory says
how a proof gets chosen, ported, reviewed, and recorded, and what
evidence each step leaves behind. The standards in `docs/standards/`
say what the result must look like.

A session starts from [entry/README.md](entry/README.md), which gives
the steps of every batch and one entry document per kind of work. It
reads the documents that entry lists and no others.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose the next gap in the [concept map](../concept-map.md) | [selecting-sources.md](selecting-sources.md) | A row changing state in the map; for a new source, a file under `docs/sources/ledger/` |
| Port one file | [porting-workflow.md](porting-workflow.md) | The `.v` file, its header ([file-layout.md](../standards/file-layout.md)), a ledger row ([ledger.md](../sources/ledger.md)) |
| Check before a commit | [review-checklist.md](review-checklist.md) | A green `make verify` and a commit |
| Review a landed section, when due | [reviewing.md](reviewing.md) | Findings under "Known defects" in the concept map; a `Review:` commit |

## Where each kind of fact lives

Each kind of fact has one home, so a session knows where to look and
nothing is kept twice.

| Fact | Home | Leaves when |
| --- | --- | --- |
| A rule and its reason | the standard or process file where it applies | its condition passes, or a check replaces it |
| What is open: defects, gaps, each row's state | the [concept map](../concept-map.md) | the fix or the row lands |
| Other open work, blockers, questions for the owner | [backlog.md](backlog.md), dated | it lands or is answered |
| A trap met while proving, and its fix | [pitfalls/](pitfalls.md), searched and not read | the tool is fixed, or a rule now prevents it |
| An owner decision, as it arrived | [decisions.md](decisions.md) | its rules are folded and its work is entered where selection finds it |
| What was done, when and why | commit messages | never; `git log` reads them |

No standing file keeps history. A rule file says what holds now and
why; it does not say what held before, when a rule was adopted, or what
a past batch did. One exception: a rule the owner set carries
"(owner, date)", so a session can tell a decision from a habit.

## Changing these documents

The rules are part of the work, and a session changes them in the batch
where it finds the need, in the same commit (owner, 2026-11-20).

**Who may change what.**

- A session may reword a rule that is unclear, remove a copy of a rule
  stated elsewhere, correct a rule the repository has overtaken, and
  add a reason to a rule that lacks one. The commit message says which
  rule changed and why.
- A rule marked "(owner, date)", the selection order, the licensing
  rules and the checks' strictness change only by an owner decision.
  A session that thinks one of them is wrong writes the question under
  "Questions for the owner" in the backlog and follows the rule
  meanwhile. It may instead settle the question with a procedure
  accepted under Danblick's
  [Accepting a procedure that replaces asking Dan](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/review/accepting-a-procedure.md),
  which lists what always stays with the owner, licensing included
  (owner, 2026-12-26).
- No session adds a script check for a guideline (proof length, file
  length); the owner keeps those for reviews to raise.

**From a finding to a rule.** A review records each finding as a known
defect, and a fix repairs the library. That does not stop the next
file from repeating it. A first finding of its kind is left at the fix.
When a review records a kind of finding that an earlier review already
recorded (search `git log --grep='^Review:' --format=%B` for its
words), it says so in the finding's entry, naming the earlier ID. The
batch that fixes that entry also stops the third occurrence, in the
same commit, by asking why the rules let it happen:

- *No rule covers it:* add the rule, in the file where it applies, with
  the reason; or, if the rule would be the owner's to set, ask.
- *A rule covers it, and sessions miss it:* move it to where the work
  reads it (the entry document's list, or the checklist), or add a
  script check, with a fixture, when the rule is mechanical.
- *A rule covers it, and it was read and misread:* reword it, and state
  the case that was misread.

The change goes with the fix and not with the review, because a check
added in a `Review:` commit would fail `make verify` on the violation
still open. The fix commit names the change on a line
`Rule changed: <file>, <rule>`.

**Pruning.** Rules shrink when their occasion passes, not on a
schedule:

- the batch that makes a rule's condition true deletes that clause
  (for example, a selection pass whose last row just landed);
- the batch that adds a script check deletes the prose it replaces,
  keeping one line that names the check;
- a session that spots a rule stated in two files keeps it where it
  applies and replaces the copy with a pointer;
- a session that sees a rule marked "(owner, date)" that the repository
  seems to have overtaken flags it under "Questions for the owner" in
  the backlog.

**What a rule looks like.** One statement, its reason in a clause or a
sentence, and the check that enforces it if there is one. A rule with
no reason a reader can test invites the widest reading; give the
reason, or the case the rule exists to prevent.
