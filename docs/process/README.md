# Research process

Quince grows by porting proofs from other libraries and books into one
foundation. This directory says how a proof gets chosen, ported,
reviewed, and recorded, and what evidence each step leaves behind.

| Step | Document | Leaves behind |
| --- | --- | --- |
| Choose a source and a batch | [selecting-sources.md](selecting-sources.md) | A section in `docs/sources/ledger.md` |
| Port one file | [porting-workflow.md](porting-workflow.md) | The `.v` file, its header, a ledger row |
| Record where it came from | [source-attribution.md](source-attribution.md) | Header fields and ledger columns |
| Review before merge | [review-checklist.md](review-checklist.md) | A green `make verify` and a commit |

The standards in `docs/standards/` say what the result must look like;
this directory says how to get there. Neither is a work queue: open
work lives in `docs/process/backlog.md`, dated, and nowhere else.

The process is adopted from the experiment that preceded Quince, which
ported the first files in `theories/` and measured that the port of set-level
algebra is mostly mechanical.
