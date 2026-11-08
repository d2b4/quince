# Audit log

One line per audit of a randomly chosen file against its source, made
with each review batch, or while reviews are held back with the next
batch after every five qualifying commits, counted from `4c197fbb`
(`docs/process/reviewing.md`, "The audit").

The count (first used 2026-11-07): every tracked `.v` file under
`theories/` (`git ls-files 'theories/*.v'`) but `Smoke.v`, sorted with
`LC_ALL=C sort`; every section with files has a `Review:` commit, and
sections 28–30 have no `.v` files yet. Should the chosen file cite no work,
take the next one in that order.

| Date | Parent hash, count | File | Source and locator read | Verdict | Swept |
| --- | --- | --- | --- | --- | --- |
| 2026-11-07 | `c5b26093`, 2953 | `theories/Measure/LinfSpace.v` | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLinf.v`: `LiRRV`, `LiRRV_eq`, `LiRRVnorm`, `LiRRV_norm0` (lines 1007-1328) and `LiRRVq` to `LiRRVq_norm0` (lines 1424-1635) | no error: the norm's laws are `LiRRVq_norm_plus`, `_scal_strong` and `_norm0`; the header names the general measure and the metric for the uniform space, and claims no module laws; the ledger row's locator now includes lines 1424-1650 | no |
| 2026-11-07 | `873c22c4`, 2953 | `theories/Measure/LpComplete.v` | FormalML at `8ee433dc`, `ProbTheory/RandomVariableLpR.v`: `LpRRV_lim` (line 3469), `L2RRV_lim_complete` (4343), `LpRRVq_lim_complete` (4470); Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, 7.20, p. 204, rendered; Folland, Theorem 6.6, unread (closed) | no error: `lp_cauchy_limit` is Axler's 7.20 for real-valued functions and `p < ∞`; sequences for filters named. The header now cites 7.20 and names the general measure where FormalML's is a probability space; the ledger note names upstream's lemmas; Folland joins the backlog line asking for it | no |
