# Owner decisions

Requests and decisions from the owner that change what the process
takes next, recorded on the day they arrive, so that a later session
finds them in the repository. The work they ask for is listed where
selection finds it (the concept map's open gaps, or
[selecting-sources.md](selecting-sources.md)); this file keeps the
request as it was made.

## 2026-11-17: a `positivity` tactic

Relayed by another session, with the owner's approval of the proposal
as written: "add the two files, register a hint beside each sign lemma,
and use the tactic in new proofs"; rewriting old proofs is optional.

- `positivity` proves `0 < e`, `0 ≤ e` and `e <> 0` over `R`, in place
  of hand-built chains of `Rmult_lt_0_compat`, `Rinv_pos` and
  `Rmult_le_pos`. The proposal counted, at `5d455e60`, 6,089 of 173,253
  tactic sentences naming a sign or nonzero lemma, 1,483 of them nesting
  two or more.
- Two files, written and tested outside the repository at `5d455e60`:
  `theories/Reals/Positivity.v` (the tactic, four lemmas, hints for
  `Rabs`, `INR`, `pow`, `Rmin`) and `theories/Analysis/PositivityFunctions.v`
  (hints for `exp`, `sqrt`, `Rpower`, `sum_fin`, `fsum`, and `linarith`
  as the last resort). They import no Stdlib module and use no
  `Prop`-valued equality. Their header, the credit to Mathlib's
  `positivity` and the ledger row are checked against Quince's rules
  when they are copied in.
- The tactic applies `Rlt_neq` and `Rlt_neq_neg` of `Reals/Order`: keep
  both when step (4) of "No proof through Rocq Stdlib's `Prop`" deletes
  that file's `Prop` parts.
- A hint is registered beside each sign lemma, in the lemma's file,
  which then imports `Reals/Positivity`: `#[export] Hint Resolve
  exp_pos : positivity.` for a lemma without premises, and `#[export]
  Hint Extern 1 (lt zero (pow _ _)) => simple apply pow_lt; positivity
  : positivity.` for one with sign premises. The trial met these without
  a hint: `pi_pos` (`Analysis/Pi`), `rind_nonneg`
  (`Measure/IndicatorReal`), `expectation_nonneg`
  (`Probability/LebesgueExpectation`), `std_normal_pos`
  (`Probability/NormalDensity`), `softmax_Z_pos` and `softmax_nonneg`
  (`MDP/SoftmaxPolicy`), `grid_mesh_pos` (`Differential/DiffeoGrid`),
  `sum_range_nonneg` (`Hierarchy/RangeSum`).
- New proofs use `positivity` for a sign goal; a paragraph in
  `docs/standards/proofs.md` beside the one on `linarith` says so. An
  old proof's hand-built sign fact is replaced when that proof is
  rewritten.
- Limits, from the proposal: it fails on a goal with an unresolved
  term (assert the fact first; no `ltac:(positivity)` inside `refine`);
  it unfolds a `set` variable and no other definition; its `linarith`
  does not instantiate hypotheses.
- Evidence offered: in 40 sampled files it closed 160 of 199 hand-built
  sign facts, compile time unchanged (104.9 s against 105.0 s of CPU).
- Correction of the same day, also approved by the owner: the
  finite-sum hints of `PositivityFunctions` use `apply sum_fin_nonneg`
  and `apply fsum_nonneg` in place of `simple apply`, because a goal's
  sum may reach its monoid by another chain of instances than the
  lemma's, and `simple apply` then fails on a true goal (`0 ≤ fsum (fun
  s => μ s * μ s)` in `MDP/SoftmaxVanish`). The replaced file has the
  fix; with it the trial still closes 160 of 199 sites.

Taken as the open foundation gap "A `positivity` tactic" in the
concept map, before the remaining layers of the `Prop` migration, since
`positivity` closes the `t <> 0` goals `cfield_paths` leaves.
