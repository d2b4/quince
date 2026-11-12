# Sources

`ledger.md` indexes the ledger, one file per source under `ledger/`,
which records, for every file in `theories/`, the upstream
library, the commit the port read from, the license and when it was
checked, and the upstream line count and the port kind. Add a row when you add a
file; add a file under `ledger/` when you add a source. The rules for what goes in a
row are in `docs/process/source-attribution.md`.

`citation-sweep.md`, with one file per map section under
`citation-sweep/`, records the citation sweep the owner asked for on
2026-11-07 (`docs/process/selecting-sources.md`, item 0): for each file
checked, whether its statements match the numbered results its header,
docstrings and ledger row cite.
