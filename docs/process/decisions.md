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

## 2026-11-18: the cut operations opaque, with paths

Relayed by another session, on the question of the backlog line of
2026-11-18 about elaboration over the Dedekind-cut reals: take the
second option. `R0` … `Rinv` become opaque constants, each with a path
to the cut operation it stands for, and the structure is carried along
those paths, as `Rlt` already is. `R` stays `Cut`.

- Why this does not reopen the sealing. The owner's words: "What I
  didn't want was hiding the assumptions behind axioms." On 2026-11-16
  he rejected the cuts sealed behind a module with today's axiom
  signature and a global `ExcludedMiddle`. An opaque constant with a
  path to its definition hides no assumption: it declares no axiom, the
  path states what the constant is, and excluded middle stays a
  hypothesis wherever it is needed.
- What to keep. `audit/allowed-axioms.txt` gains nothing. A file that
  needs the cut operation's definition rewrites along the path, and
  says so.
- Excluded middle is never a global hypothesis (owner, 2026-11-18:
  "Let's make sure also that it's not a global hypothesis"). There is
  no global instance of `ExcludedMiddle`. No `Context` or `Hypothesis`
  binds it across a whole file or library, and no opaque constant or
  path depends on it. Each theorem that needs it takes it as its own
  hypothesis; one that does not, does not. If a section binds it, the
  section holds only theorems that use it.
- Measure as you go. Record the effect on memory and compile time in
  the step's commit message, in particular for `Analysis/PowLimit`. If
  opacity breaks more proofs than giving the unknowns by hand would
  fix, say so in the backlog and wait for the owner.
- Anything that conflicts with the repository, or with a decision
  still standing, is said in the commit message.

Two conflicts, found on the day it arrived (step (11) of the gap's
commit message says how each was met):

- `Rinv` with `Rinv 0 = 0` decides the order, so the cuts' inverse
  takes excluded middle and univalence. An opaque `Rinv` would be an
  opaque constant that depends on excluded middle. `Rinv` stays as it
  was, a transparent definition taking both as hypotheses.
- Steps (1)–(10) of the gap put each file's statements in a
  `Section Classical` with `` Context `{lem : ExcludedMiddle}
  `{ua : Univalence} ``. Rocq gives a section variable only to the
  declarations that use it, so after the section each theorem takes
  excluded middle exactly when it uses it, as the decision asks; but the
  section binds it across the whole file and holds theorems that do not
  use it, which the decision's wording forbids. The backlog has the
  question for the owner; until it is answered, `Fourier/` is not put in
  such a section.

The answer to the second conflict, relayed by another session on
2026-11-18 (the copy of 17:30 was lost when its session ended): the rule
applies to the work already landed. The owner's words, asked again after
steps (6) to (10): "Per theorem, strictly". The `Section Classical` of
steps (1)–(10), which binds `ExcludedMiddle` and `Univalence`, is
replaced by a binding on each theorem that needs excluded middle,
directory by directory, as further steps of the foundation gap, ordered
against the remaining steps as the session judges best. A theorem that
needs only `Univalence` takes only that. New files bind per theorem from
the start (first: `Analysis/ImproperComplex` and
`Complex/CImproperDerivative`, 2026-11-18).
