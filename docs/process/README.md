# Research process

Quince grows by re-proving results from other libraries and books into
one hierarchy, toward the [vision](../vision.md). This directory says
how a proof gets chosen, ported, reviewed, and recorded, and what
evidence each step leaves behind.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose the next gap in the [concept map](../concept-map.md) | [selecting-sources.md](selecting-sources.md) | A node changing state in the map; for a new source, a file under `docs/sources/ledger/`, listed in `docs/sources/ledger.md` |
| Port one file | [porting-workflow.md](porting-workflow.md) | The `.v` file, its header, a ledger row |
| Record where it came from | [source-attribution.md](source-attribution.md) | Header fields and ledger columns |
| Review a landed section, when due | [reviewing.md](reviewing.md) | Findings under "Known defects" in the concept map; a `Review:` commit |
| Review before merge | [review-checklist.md](review-checklist.md) | A green `make verify` and a commit |

A session reads only the documents its kind of work needs: the entry
documents in [entry/](entry/README.md), one per kind (porting, review
and audit, citation sweep, defect fix), list them. The pitfalls in
[pitfalls.md](pitfalls.md) are searched when a step fails, not read.

The standards in `docs/standards/` say what the result must look like;
this directory says how to get there. Neither is a work queue: open
work lives in `docs/process/backlog.md`, dated, and nowhere else.
Owner requests that change what is taken next are kept, as made, in
[decisions.md](decisions.md).

The process is adopted from the experiment that preceded Quince. That
experiment ported the first files in `theories/` and found that most
set-level algebra ported mechanically, with import and tactic renames
only.
