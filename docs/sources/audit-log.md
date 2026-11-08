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
| 2026-11-07 | `ac4a825c`, 2953 | `theories/Numbers/PosLaws.v` | Coq-HoTT at `fd312335`, `Spaces/Pos/Spec.v`, lines 1–156 and 169–208 (171 non-blank, as the ledger row says), diffed against the file | no error: every statement is upstream's, word for word; upstream's `Defined` on `pos_add_succ`, `pos_add_carry_spec_r` and `pos_succ_inj` are `Qed`, as note 289 says, and only section headings differ | yes |
| 2026-11-07 | `2bd18349`, 2953 | `theories/Numbers/LocatorTimes.v` | Coq-HoTT at `fd312335`, `Analysis/Locator.v`: `locator` (line 49), the section `binary_ops` with `x y`, `l : locator x`, `m : locator y`, and `locator_times : locator (x * y)`, aborted (lines 711–713) | no error: `locator_times` is upstream's statement, proved over any constructive ordered field with `IsCofArchimedean`, without upstream's completeness, univalence or enumerations of `Q`; `locator` is upstream's with `cof_of_Q` for the cast; the header says upstream is used for the statement only | no |
| 2026-11-07 | `45d134c1`, 2953 | `theories/MDP/BanditLower.v` (index 1453 is `BanditLists.v`, which cites no work, so the next file) | Mei, Xiao, Szepesvári and Schuurmans, arXiv 2005.06392v3: Update 1, Lemma 5, Theorem 2, p. 4, and (67), p. 13, rendered; (68)-(69), p. 14, and the remark on non-unique optimal actions, p. 5, text | error, small (a difference not named), fixed: the header gave `\|l\|` and their `5/(c² t)` side by side, but did not say that their general inequality (67) has `\|A⋆\|` where `share_lojasiewicz` has `\|l\|`, so the rate carries `\|l\|` even for one optimal arm. Header, docstrings and ledger note 68 now say so. The step range, the existential `c` and the map row are stated as they are | no |
