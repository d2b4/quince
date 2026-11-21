# Hints: 21. Theory of deep networks

Hints for the absent original nodes of section 21 of the
[concept map](../concept-map/21-deep-networks.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. `theories/DeepLearning/` does not exist
at that commit, and nothing in `theories/` defines a network, ReLU or
the logistic function as an activation: every network definition below
is a proposed shape. Where a later node repeats an earlier node's
definition, its scratch file carried a copy; the real files import it.

The layer `DeepLearning` and the row "Feedforward networks" landed on
2026-11-01, in `DeepLearning/Feedforward` (`ffnet`, `ffnet_affine`,
`ffnet_layer`, `ffnet_eval`, `ffnet_depth`, `ffnet_comp`, `act_vec`,
`shallow`, `relu`, which is `Reals/Parts.pos_part`) and
`DeepLearning/FeedforwardGradient`. The rows below import them, and a
scratch copy of their shapes below is replaced by the import.

## ReLU networks in one dimension (b3)

This starts a new section before "Universal approximation (a)": the
hint file has no section for the landed rows (a)–(b2). The row has two
parts of different weight. The one-dimensional part (x1) is ready; the
`d`-dimensional part (x2) is a far target.

**Statements.** Bach, *Learning Theory from First Principles* (PDF of
May 26, 2025), section 9.3.1, printed p. 257 (PDF p. 273), paragraph
"Universal approximation properties":

- F1. Piecewise affine functions approximate any function in `L₂` of
  `[-R, R]`, Lebesgue measure. Bach cites Rudin (1987) and gives no
  proof. Stated here for ReLU sums on any `(u, v)`: for `f ∈ L²(R)`
  zero off `(u, v)` and `ε > 0` there are a ReLU sum `N` and a constant
  `c` with `‖f − χ_(u,v) (N + c)‖₂ < ε`. "`L²` of an interval" is read as
  Quince's `ContinuousDense` reads it, as the `f ∈ L²(R)` zero off the
  interval; that is a restatement, not Bach's wording.
- F2. A helper: if `|g − h| ≤ δ` on `[u, v]` then
  `‖χ_(u,v) (g − h)‖_p ≤ δ (v − u)^{1/p}`.
- F3 (far target). The extension to `R`ᵈ: Bach, same paragraph, p. 257,
  writes `f(x) = (2π)^{-d} ∫ f̂(ω) e^{iωᵀx} dω` and approximates the
  one-dimensional sine and cosine by ReLU superpositions; the
  quantitative form is section 9.3.4, printed pp. 263–264 (PDF
  pp. 279–280), eqs. (9.12)–(9.14), where `γ₁(f) ≤ (2π)^{-d} (2/R)
  ∫ |f̂(ω)| (1 + 2R²‖ω‖²) dω` on the ball of radius `R` (read in the page
  text only, not rendered). Bach's transform has no `2π` in the
  exponent; Quince's `Fourier/Transform.fourier_transform` uses
  `e^{−2πitx}`, so the constants change with the convention.

**Route** (for F1).

1. `ContinuousDense.continuous_dense_lp_interval` with `p = 2` and
   `ε/2` gives a continuous `g`, zero off `(u, v)`, with
   `‖f − g‖₂ < ε/2`.
2. `ReluDensity.relu_universal_1d` on `[u, v]` with
   `δ = ε / (4 (v − u)^{1/2})` gives `ns`, `c` with
   `|relu_sum ns x + c − g x| < δ` on `[u, v]`.
3. F2 (`lp_norm_cut_le`): the cut-down difference is bounded by
   `δ χ_(u,v)`, so it is in `L²` (`LpIndicatorBound.islp_of_rind_bound`)
   with norm at most `δ (v − u)^{1/2} = ε/4`. Since `g = χ_(u,v) g`,
   `χ_(u,v) (N + c) − g = χ_(u,v) (N + c − g)`.
4. `Minkowski.minkowski` (or `minkowski_minus`) adds the two errors:
   `ε/2 + ε/4 < ε`.

**Lemmas in build order.** In a section with the instances
`measurable_R` and `issigmaalgebra_R`, as in `ContinuousDense`.

L1. F2. L2. F1.

```coq
Lemma lp_norm_cut_le (p : R) (hp : 0 < p) (u v : R) (huv : u < v) (g h : R -> R)
  `{!IsMeasurableMap g} `{!IsMeasurableMap h} (delta : R) (hd : 0 ≤ delta)
  (hgh : forall x, u ≤ x -> x ≤ v -> Rabs (g x - h x) ≤ delta)
  : lp_norm lebesgue p (fun x => rind (open_interval u v) x * (g x - h x))
    ≤ delta * power (v - u) (/ p).

Theorem relu_dense_l2_interval (u v : R) (huv : u < v) (f : R -> R)
  `{!IsLp lebesgue 2 f} (hf : forall x, (x ≤ u) + (v ≤ x) -> f x = 0)
  (eps : R) (he : 0 < eps)
  : merely {ns : list (R * R * R) & {c : R &
      (IsLp lebesgue 2 (fun x => f x - rind (open_interval u v) x * (relu_sum ns x + c))
       * (lp_norm lebesgue 2 (fun x => f x - rind (open_interval u v) x * (relu_sum ns x + c))
          < eps))%type}}.
```

Test by hand of F2's constant: `g − h ≡ δ` on `[u, v]` gives
`∫ χ_(u,v) δ² = δ² (v − u)`, so the norm is `δ (v − u)^{1/2}`, equal to
the bound at `p = 2`.

**Already in Quince** (confirmed at `5b0ed38c`).

- `Measure/ContinuousDense.v`: `continuous_dense_lp_interval` (any
  `0 < p`, `f` zero off `(u, v)`; under `Univalence`, `ExcludedMiddle`).
- `DeepLearning/ReluDensity.v`: `relu_universal_1d` (a `relu_sum` plus a
  constant within `ε` on `[a, b]`), `relu_universal_1d_shallow`,
  `pwl_interpolant`; `DeepLearning/ReluRepresent.v`: `relu_sum`.
- `Measure/LpIndicatorBound.v`: `islp_of_rind_bound`;
  `Measure/Minkowski.v`: `minkowski`, `minkowski_minus`;
  `Measure/LpIntegrable.v`: `IsLp`, `lp_norm`;
  `Measure/IndicatorReal.v`: `rind`; `Measure/IntervalLength.v`:
  `open_interval`.
- Lacking for F1: only L1 and L2. Lacking for F3: any Fourier transform
  on `R`ᵈ. Section 26's rows and `theories/Fourier/` are on the line
  only (`fourier_transform : (R -> C) -> R -> C`, `fourier_inversion_at`
  for `f : R -> C`); no row of section 26 states the transform on `R`ᵈ.

**Obstacles.**

- F1 inherits `ExcludedMiddle` from `relu_universal_1d` and
  `Univalence`, `ExcludedMiddle` from `continuous_dense_lp_interval`.
- L1 needs measurability of `rind (open_interval u v) · (g − h)`; the
  measurability of `relu_sum ns` (continuous) must be found or proved.
  This was not checked.
- F3 is blocked on the transform on `R`ᵈ, its inversion, and the
  variation norm `γ₁` of section 9.3.2. An alternative not through
  Fourier (from memory, not Bach's route): `L²(R`ᵈ`)` density of
  continuous compactly supported functions, then section 21's
  `UniversalApproximation` on a box. Quince has the first only on `R`
  (`continuous_dense_lp`), so this route also needs a new
  `Measure` row.

**Split.**

- (b3x1) L1, L2, in `DeepLearning/ReluL2.v`; Bach §9.3.1, printed p. 257
  (PDF p. 273). One session.
- (b3x2) far target, F3; Bach §9.3.1, p. 257, and §9.3.4, pp. 263–264
  (PDF pp. 279–280). Blocked on a Fourier transform on `R`ᵈ (section
  26) or on `L²(R`ᵈ`)` density of continuous functions (section 6's
  measure rows).

**Faults in the source.** None found.

**Checked against.** Bach, p. 257 (rendered), pp. 263–264 (text); the
statements typechecked at `f34319d0`.

**Checked against.** Bach, *Learning Theory from First Principles*, PDF of
May 26, 2025, p. 257 (rendered pages). Not read: Bach, *Learning Theory from
First Principles*, PDF of May 26, 2025, section 9.3.4, eqs. (9.12)-(9.14).
The Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Universal approximation (a)

**Statements.** Costarelli and Spigler, "Constructive approximation by
superposition of sigmoidal functions", *Anal. Theory Appl.* 29 (2013),
169–196, is closed, and its publisher's download returned no PDF. The
statement below was read from two open texts that state it:

- the AFP entry *Sigmoid_Universal_Approximation* (BSD licence;
  document dated February 6, 2026), theorem
  `sigmoidal_approximation_theorem`, p. 25 (rendered): for a sigmoidal
  and bounded `σ`, `a < b`, `f` continuous on `[a, b]` and `ε > 0`,
  there are `N > 0` and `w > 0` such that
  `f(a) σ(w(x - x₀)) + Σ_{k=2}^{N+1} (f(x_k) - f(x_{k-1})) σ(w(x - x_k))`
  is within `ε` of `f` on `[a, b]`, where
  `x_k = a + (k - 1)(b - a)/N` (so `x₀ = a - h`, `x₁ = a`);
- arXiv 2512.03635v1, Lemma 6.1 and Theorem 6.2, p. 7 (rendered),
  states the same construction.

The scratch statements follow the AFP entry's indexing exactly
(`unif_part`, and `S (S k)` for `k < N` in place of `k ∈ {2..N+1}`).

**Route.**

1. Steep sigmoids are close to the step away from `0`
   (`sigmoidal_step`): from the two limits.
2. The partition and its three facts (`unif_part_1`, `unif_part_last`,
   `unif_part_step`).
3. With the step function in place of `σ`, the network at `x` is
   `f a` plus a telescoping sum up to the last node left of `x`
   (`cs_telescope`), which is `f` at that node.
4. Error: split at the node `x_j` nearest `x` (`unif_part_locate`).
   Terms far from `x` are within `ε'` of the step's value by step 1,
   weighted by `|f x_k - f x_{k-1}|`, which uniform continuity makes
   small; the one or two terms near `x` are bounded by `σ`'s bound
   times one increment. Choose `N` from uniform continuity first, then
   `w` from step 1 with `h / 2` as the gap.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Definition IsSigmoidal (sigma : R -> R) : Type := limit_bot sigma 0 * limit_top sigma 1.
Definition IsBoundedFun (sigma : R -> R) : Type := {M : R & forall z, Rabs (sigma z) ≤ M}.

Definition logistic (z : R) : R := / (1 + exp (- z)).
Lemma logistic_pos (z : R) : 0 < logistic z.
Lemma logistic_lt_1 (z : R) : logistic z < 1.
Lemma logistic_sigmoidal : IsSigmoidal logistic.
Lemma logistic_deriv (z : R) : derivable_pt_lim logistic z (logistic z * (1 - logistic z)).
Definition prim_logistic : Primitive := {| prim_deriv := logistic_deriv |}.

Lemma sigmoidal_step (sigma : R -> R) (hs : IsSigmoidal sigma) (eps h : R)
  (he : 0 < eps) (hh : 0 < h)
  : merely {w0 : R & prod (0 < w0) (forall w z, w0 ≤ w ->
      prod (h ≤ z -> Rabs (sigma (w * z) - 1) < eps) (z ≤ - h -> Rabs (sigma (w * z)) < eps))}.

Definition unif_part (a b : R) (N : nat) (k : nat) : R
  := a + (INR k - 1) * ((b - a) / INR N).
Lemma unif_part_1 (a b : R) (N : nat) : unif_part a b N 1 = a.
Lemma unif_part_last (a b : R) (N : nat) (hN : 0 < INR N) : unif_part a b N (S N) = b.
Lemma unif_part_step (a b : R) (N k : nat) (hN : 0 < INR N)
  : unif_part a b N (S k) - unif_part a b N k = (b - a) / INR N.

Definition cs_net (sigma f : R -> R) (a b : R) (N : nat) (w x : R) : R
  := f a * sigma (w * (x - unif_part a b N 0))
     + sum_range (fun k => (f (unif_part a b N (S (S k))) - f (unif_part a b N (S k)))
                           * sigma (w * (x - unif_part a b N (S (S k))))) N.

Lemma cs_telescope (f : R -> R) (a b : R) (N j : nat)
  : f a + sum_range (fun k => f (unif_part a b N (S (S k))) - f (unif_part a b N (S k))) j
    = f (unif_part a b N (S j)).

(* `{ExcludedMiddle} on each declaration that uses it *)
Lemma unif_part_locate (a b : R) (N : nat) (hN : 0 < INR N) (hab : a < b) (x : R)
  (ha : a ≤ x) (hb : x ≤ b)
  : merely {j : nat & (j < N)%nat * (unif_part a b N (S j) ≤ x)
                       * (x ≤ unif_part a b N (S (S j)))}%type.

Theorem sigmoidal_approximation (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) (a b : R) (hab : a < b) (f : R -> R) (hc : continuous_on f a b)
  (eps : R) (he : 0 < eps)
  : merely {N : nat & {w : R & prod (prod (0 < INR N) (0 < w))
      (forall x, a ≤ x -> x ≤ b -> Rabs (cs_net sigma f a b N w x - f x) < eps)}}.
```

**Already in Quince.**

- `Analysis/LimitAtInfinity.limit_top`, `limit_bot`;
  `Analysis/Exp` (`exp_plus`, `exp_increasing`) and
  `Analysis/ExpDerivative.continuity_exp`.
- `StatsBook/LogregPnlo.logreg_pnlo` works with the logistic function
  in a statistics setting, but no layer outside `StatsBook/` imports
  it, and its CC BY-SA proofs are not adapted into an MIT directory
  ([standards/licensing.md](../standards/licensing.md)). Prove
  `logistic_deriv` and the positivity lemmas from `Analysis/Exp`.
- `Hierarchy/RangeSum.sum_range`, `Reals/Axioms.INR`,
  `Analysis/UniformContinuity.Heine_cor2`.

**Obstacles.**

- `cs_net` is a shallow network with one input; the bridge to the
  feedforward row is `shallow_eval` with `N + 1` hidden units, which a
  batch should state as a corollary so row (b) can consume it.
- `IsBoundedFun` is a separate hypothesis, as in the AFP entry: a
  sigmoidal function need not be bounded unless it is also continuous
  or monotone. The AFP entry defines boundedness as `|σ|` bounded
  above, which is `IsBoundedFun`.
- `*` inside a `%type` scope is read as a product type; write `prod`.

**Split.** One batch, in `DeepLearning/Sigmoidal`.

**Landed** 2026-11-01, in `DeepLearning/Sigmoidal` (the activations,
`sigmoidal_step` with one steepness in place of all `w ≥ w0`, the
logistic function without its derivative) and `SigmoidalDensity`
(`cs_net` on `ReluDensity.unif_grid` with the step `h` as a parameter,
`cs_error`, `sigmoidal_approximation` with `N + 1` cells, and the
`shallow` form). `unif_part_locate` and `cs_telescope` were not needed:
the error bound is an induction over the terms with three cases for
`x` against the last node.

**Split again** 2026-11-01: the map splits (c3d3b2c) into (c3d3b2c1),
`q(t)` at the data; (c3d3b2c2), `G(t)` regrouped by the points (eq. 93);
(c3d3b2c3), `G(t) ≤ κ₂(t)` past a threshold; (c3d3b2c4), `κ₂` summable
and Lemma 14.

**Landed (c3d3b2c1)** 2026-11-01: `DeepLearning/StageQPoint`.
`check_orth` is eq. 66 (`w̌` lies in `Q_j`, and `Q_j` is self-adjoint and
kills `T_j`). `supp_q_margin` needs only `m < Ms`, not the stopping
stage: `dot_tilde_acc_after` moves `tilde_acc Ms` to `tilde_acc m.+1`.
`s_point Ms m i t` is `Σ_{q < Ms - S m} xᵢᵀw̌_{S m + q, m} /
iter_ln_seg (S m) (S q) t` and `k_point m i t = tilde_beta i /
iter_ln_prod (S m) t`; `supp_q_exp` needs `0 < ln∘ʳ t` for `r ≤ m`.
`sum_range_tri` swaps `Σ_{l<n} Σ_{j<l}` into `Σ_{j<n} Σ_{q<n-S j}` at
`l = S j + q`; `sum_range_stop` cuts a sum whose tail vanishes. A
`sum_range` is not syntactically a `fold_range`, so rewrite with
`fold_range_ext` fails: `apply fold_range_ext` to an asserted equation.
For (c3d3b2c2): `⟨q_lin(t), v⟩ = Σ_m ŵ_mᵀv / iter_ln_prod (S m) t`;
expand `ŵ_m` by `StageDecomp.w_hat_eq67` and `check_sum` by
`QuadSystem.dot_quad_comb`, swap with `sum_range_tri`, and split
`iter_ln_prod (S (S j + q))` by `IteratedLogRecip.iter_ln_prod_seg`
into `iter_ln_prod (S j)` times `iter_ln_seg (S j) (S q)`, which gives
`Kₙ(1 - sₙ)`. Sum over the data with `StageDecomp.sum_hit`.

**Landed (c3d3b2c2)** 2026-11-01: `DeepLearning/StageGradSplit`.
`q_lin_points` takes `0 < ln∘ʳ t` for `r < Ms`; `sum_partition` and
`grad_part_points` take the stopping stage as `Ms` itself
(`st_K X (mm_stage X sep Ms) = 0`), and `grad_part_points` takes
`/ L = eta`. The terms are `if stage_supp m i then … else 0` inside
`sum_fin N`, summed by `sum_range` over `m < Ms`; `sum_range_fin_swap`
exchanges the two sums. For (c3d3b2c3): bound each `S_m` term by
`StagePoint.stage_point_le` with `g = -ℓ'(u)`, `u = xᵢᵀw(t)`,
`z = xᵢᵀr(t)`, `K = k_point`, `s = s_point`, `ψ = psi_stage`; its
`hu` is `StageQPoint.supp_q_exp` with `u = xᵢᵀq(t) + z` (`stage_res`
is `w - q`). Each `S_m⁺` term goes to `plus_point_le` with
`v = xᵢᵀq(t)` from `StageQPoint.plus_q_margin`, which needs `v ≥ 0`
past a threshold. Under `if`, `destruct (stage_supp …)` and then
`ring_paths` close the pointwise goals.

**Split again** 2026-11-01: (c3d3b2c3) becomes (c3d3b2c3a), the bound at
a time where each point's conditions hold, and (c3d3b2c3b), those
conditions past a threshold.

**Landed (c3d3b2c3a)** 2026-11-01: `DeepLearning/StageGradBound`.
`grad_part_le` takes the loss as `TailResidual` does (`hneg`, `htp`,
`htm`), one threshold `M` with `up, um ≤ M`, `0 ≤ M`,
`e^{-μ₋M} ≤ 1/2` and `δ ≤ -ℓ'(u)` on `u ≤ M`, and at each point
`M < xₙᵀq(t)`; on `S_m` also `|sₙ| ≤ 1/2`, `(3/2)Kₙ ≤ δ` and
`3(δₙ + cₙ) ≤ 1/2`, with `c_point` and `d_point` as defined there
(`δₙ` uses `xₙᵀq - 3`, since `zₙ ≥ -3` is where `stage_point_le` needs
the lower tail). `psi_stage_bounds` is used with `Mx = Ms`. For
(c3d3b2c3b): `k_point ≤ tilde_beta / t` and `c_point ≤ C / ln∘ᵐ t` by
`iter_ln_prod_ge_1`-style bounds; `|s_point| ≤ Σ |xₙᵀw̌| / ln∘ᵐ⁺¹ t`
as in `StageH.psi_exponent_abs`; `xₙᵀq(t) → ∞` from `supp_q_margin`
on `S_m` and from `plus_q_margin` with `StageMargins.plus_margin` on
`S_m⁺`, where the later stages' `ln∘ˡ⁺¹ t`, `l > m`, are dominated by
`(xₙᵀŵ_m) ln∘ᵐ⁺¹ t` and `xₙᵀh_l` is bounded (`StageH.h_stage_bounded`).
A `pose proof` of `stage_point_le` with `ltac:(linarith)` arguments
timed out; state each side condition with
`assert` first.

**Landed (c3d3b2c3b1)** 2026-11-01: `DeepLearning/StageQLarge`.
`q_point_large`: at a point of `S_m` or `S_m⁺`, `A ≤ xₙᵀq(t)` once
`exp∘^{Ms+1}(q_level A m n) ≤ t`; `IteratedLog.iter_ln_from_all` turns
that into `q_level ≤ ln∘ʳ t` for every `r ≤ Ms + 1`. For (c3d3b2c3b2):
take one level `a` above every `q_level` (a `sum_range` over `m` and a
`sum_fin` over the points of the nonnegative levels; `sum_fin_term_le`),
above `M + 3 + B`, where `e^{-μB} ≤ 1/24` (`exp(-y) ≤ 1/(1+y)`), and
above `Ms`-indexed bounds for `sₙ` and `cₙ` (`|sₙ| ≤ Σ|xₙᵀw̌| / ln∘ᵐ⁺¹ t`
by `iter_ln_seg_recip_le_factor`, `cₙ`'s numerator over `ln∘ᵐ t`), and
`Kₙ ≤ β̃ₙ / t` by `iter_ln_prod_ge_x`; then `grad_part_le` at every
integer `t ≥ exp∘^{Ms+1}(a)`. `linarith` handled `(a + b) * u` against
`a * u + b * u` here; `/ x ≤ 1` is `Archimedean.Rinv_le_contravar` and
`decfield_inv_one`.

**Landed (c3d3b2c3b2)** 2026-11-01: `DeepLearning/StageGradLarge`.
`grad_part_le_large`: `G(t) ≤ κ₂(t)` at every integer `t` with
`exp∘^{Ms+1}(a) ≤ INR t`, `a = grad_level M μ₊ μ₋ δ`; it adds `0 < δ`
to `grad_part_le`'s hypotheses. The level is `1 + Σ_m Σ_n` of
`12 aₙ + (3/2)β̃ₙ/δ`, with `aₙ = q_level A m n` for
`A = M + 4 + 24(1/μ₊ + 1/μ₋)`: `aₙ` bounds both `w̌` numerators
(`checks_le_level`), so one target serves `sₙ`, `cₙ` and `δₙ`
(`e^{-y}·24 ≤ 1` for `y ≥ 24`, `exp_neg_small`). `iter_exp_start_le`
(the tower increases with its start) turns `aₙ ≤ a` into
`q_point_large`'s hypothesis. `linarith` reads `3 / 2`, `/ 2` and
`/ 12` as constants, but not a `set` name against its body: restate a
hypothesis with `change` before `linarith`, since `fold` misses it. For
(c3d3b2c4): `κ₂(INR t)` is summable over `t` past the tower, from
`Kₙ = β̃ₙ/∏_{r≤m} ln∘ʳ t`, `sₙ² ≤ (Σ|xₙᵀw̌|)²/(ln∘ᵐ⁺¹ t)²`,
`cₙ² ≤ (Σ|xₙᵀw̌|)²/(ln∘ᵐ t)²`, `δₙ ≤ 2e^{-μ(ln t - Bₙ - 3)}` on `S_m`
(`supp_q_lower`), and `e^{-xₙᵀq} ≤ e^{Cₙ ln∘ᵐ⁺² t + Dₙ}/ln∘ᵐ t` on
`S_m⁺` (`plus_q_lower`), by `StageGamma.level_sq_series` and Lemma 16.

**Split again** 2026-11-01: the map splits (c3d3b2c4) into (c3d3b2c4a),
the `S_m` terms of `κ₂` summable; (c3d3b2c4b), the `S_m⁺` terms; and
(c3d3b2c4c), Lemma 14 assembled.

**Landed (c3d3b2c4a)** 2026-11-01: `DeepLearning/StageSuppSeries`.
`supp_series`: from `a` with its levels `r ≤ Ms` at least `1`,
`Σ_{t<T} supp_bound m i (a + INR (S t)) ≤ supp_series_bound m i a`.
`StageGradLarge.s_abs_le` is `|sₙ| ≤ Sₙ/ln∘ᵐ⁺¹ t`, taken out of
`s_small`. The tails use `iter_ln_series_le 0 (2μ)`, with
`iter_ln_prod 0 t` and `iter_ln 0 t` reducing to `1` and `t` by
`change`. A `linarith` over the four-term sum with `set` functions of
`t` was killed by the memory cap; `Rplus_le_compat` three deep and
`Rmult_le_compat_l` per term check at once. For (c3d3b2c4b): on
`S_m⁺`, `plus_q_margin` keeps `Σ_{l<m} ln∘ˡ⁺¹ t`, which
`plus_q_lower` drops; with `θₙ = xₙᵀŵ_m > 1` (`plus_margin`),
`e^{-xₙᵀq(t)} ≤ e^{Dₙ} · iter_log_term ν (m + 2) t` for `ν_r = 1`
(`r < m`), `ν_m = θₙ`, `ν_{m+1} = -Cₙ`, since `Rpower x (-ν) =
exp(-ν ln x)`; then `IteratedLogTerm.iter_log_series` with `m₀ = m`,
`L = 1`, from `a ≥ iter_exp (m + 1)`.

**Landed (c3d3b2c4b)** 2026-11-01: `DeepLearning/StagePlusSeries`.
`plus_series`: from `a` with its levels `r ≤ Ms + 1` at least `1`,
`Σ_{t<T} 2e^{-xₙᵀq(a + INR (S t))} ≤ plus_series_bound m i a`.
`plus_q_levels` is `plus_q_lower` with `Σ_{l<m} ln∘ˡ⁺¹ t` and
`θₙ ln∘ᵐ⁺¹ t` kept; `plus_exp_le` turns it into `e^{Dₙ}` times
`iter_log_term (plus_nu m i) (S m + 1)`, where `shift_nu m θ c` is
`(1, …, 1, θ, -c, -c, …)` by recursion on `m` (no decidable `<`), and
`iter_log_term_exp` rewrites the product as `exp` of a sum
(`InfiniteProduct.exp_sum_range`). The sum then uses `IteratedLogTerm.iter_log_term_le`
and `iter_ln_series_le` directly, not `iter_log_series`, so the bound
is an explicit term and needs no `iter_exp` threshold. `S m + 1` is not
convertible to `S (S m)`: rewrite `nat_add_comm (S m) 1` first, and
unfold `sum_range` by an `assert ... by reflexivity`, since `change`
silently left the goal alone. For (c3d3b2c4c): `kappa2 (a + INR (S t))`
splits by `sum_range_swap` and `StageGradSplit.sum_range_fin_swap`
into the `supp_series` and `plus_series` sums (an `if` per point,
bounded by its branch); `StageResidual.kappa1_series` sums `κ₁`;
`grad_part_le_large` holds at integers past `exp∘^{Ms+1}(a)`, so take
an integer `t₀` above the tower and `a := INR t₀`, with
`INR (t₀ + S t) = a + INR (S t)`; then `stage_res_inner_le`.

**Landed (c3d3b2c4c)** 2026-11-01: `DeepLearning/StageResInner`,
Lemma 14. `kappa2_series` bounds `κ₂`'s partial sums along
`a + INR (S t)` by `kappa2_series_bound` (levels `r ≤ Ms + 1` at `a`):
`sum_range_swap` needs its function given explicitly, then
`sum_range_fin_swap`, `sum_fin_le` and `recall (S_ m i) as b eqn:e`
per point. In the section with `grad_part_le_large`'s hypotheses and
an integer `t0` with `exp∘^{Ms+1}(a) ≤ INR t0`: `res_inner_le` gives
eq. 74 at each `t ≥ t0`; `kappa1_from` and `kappa2_from` bound
`Σ_{t<T} κ(INR (t0 + S t))`. `kappa1_nonneg` (`0 < τ`) and
`kappa2_nonneg` (levels `r ≤ Ms` at `τ`) give the signs. For (c3d4b):
`ResidualSequence.residual_sq_le_kappa` takes `r' t := stage_res (S t0 +
t)` (or `t0 + S t`, matching the sums' index; `nat_add_succ_r`), with
`k1 t := kappa1 (INR (t0 + S t))` and the same for `k2`; its `κ₀`
input is (c3d4a)'s `kappa0_from`. The threshold `t0`
exists only `merely` (`Archimedean.archimedes_inv` is truncated), so
take it inside a proof of a proposition.

**Landed (c3d4a)** 2026-11-01: `DeepLearning/StageIncrement`,
`StageKappa0`, eq. 73. `inc_norm_le` splits `r(t+1) - r(t)` by eq. 86
(`stage_res_step`) into `‖∇L‖/L + wh_norms/t + κ₁(t)`, with `q_lin_le`
from `iter_ln_prod_ge_x`; `inc_sq_le` squares it by `sq_sum3_le`. In
`StageKappa0`'s section (an `L`-smooth `f ≥ 0` for `loss_grad X dl`,
`0 < L`, and an integer `t0` with levels `r ≤ Ms` at `INR t0` at least
1): `kappa0_from s hs T` bounds `Σ_{t<T} ‖r(S (t0 + S t)) - r(t0 + S
t)‖²` by `3 (2 f(w0)/L + wh_norms² s + K²)`, `K = kappa1_bound (INR
t0)`, `s` from `InverseSquares.inverse_squares_summable`. For
(c3d4b), `residual_sq_le_kappa`'s `hinc` wants `r' (S t) - r' t`: with
`r' t := r (t0 + S t)`, rewrite `t0 + S (S t)` to `S (t0 + S t)` by
`nat_add_succ_r`. `levels_from` lifts the levels at `t0` to `t0 + S
t`; `kappa1_nonneg` takes unused `mup mum` (pass `1 1 Rlt_0_1
Rlt_0_1`).

**Landed (c3d4b)** 2026-11-01: `DeepLearning/StageDecomposition`,
Theorem 13. No truncation: `t_thr := NatRound.ceil_nat` of the tower
replaces `archimedes`. `res_bounded_from` feeds
`residual_bounded_kappa` with `r' t := r (t_thr + S t)`; `hinc` and
`hin` rewrite `t_thr + S (S t)` by `nat_add_succ_r`. Instantiating
`res_inner_le` takes about 13 s, so pass `t` and `ht` explicitly (an
`exact` with `_` for them timed out at 30 s). `rho_eq` is
`ρ = r + Σ_m h_m`, `h_sum_le` sums eq. 84, and `bounded_of_from` covers
`t ≤ t₀` by a finite sum (`leq_dichotomy`, `nat_add_sub_r_cancel`).
`theorem13_stop` drops `hM` with `MaxMarginStages.stop_stage`. For
(c3d4c), Theorem 3 (eq. 3, p. 4, rendered): `w(t) - ŵ₀ ln t` is
`Σ_{1≤m<M} ŵ_m ln∘ᵐ⁺¹ t + ρ(t)`, and `ln∘ᵐ⁺¹ t ≤ ln ln t` where the
levels are at least 1 (`ln x ≤ x` iterated), so the norm is at most
`Σ_m ‖ŵ_m‖ ln ln t + C`; `ŵ₀ = st_wh (mm_stage 0)` is the max-margin
vector of `X` (`st_wh_max_margin`, stage 0 has every point).
`ImplicitBias.direction_of_bounded_residual` wants a constant bound,
so the direction needs a variant for `C₁ ln ln t + C` (the ratio
`ln ln t / ln t → 0`).

**Landed (c3d4c1)** 2026-11-01: `DeepLearning/StageLogLog`. With
`S Ms` stages, `rho3_eq` splits off `ŵ₀ ln t` per coordinate by
`sum_range_shift`; `iter_ln_le_lnln` is `iter_ln_level_le t 2 m`, and
the hypothesis is stated with `r <= S (S m)`, since `m + 2` does not
reduce. Levels at any `t > t_thr` come from `levels_thr` and
`iter_ln_mono`. `theorem3_loglog_stop` takes `Fin (S N)` so that
`stop_stage` is not `0` (`neq_nat_zero_succ`). For (c3d4c2): from
`‖w(t) - ŵ ln t‖ ≤ A ln ln t + C` for `t > T`, adapt
`ImplicitBias.direction_of_bounded_residual`, whose proof uses only
`unit_sub_le`, `norm_sub_abs_le`, `unit_scalar` and `‖w‖ ≥ ‖ŵ‖ ln t - D`
with `D` constant. It needs `D(t)/ln t → 0`; `ln y ≤ 2√y` (from
`ln √y ≤ √y`) or `exp z ≥ z²/2` gives `ln ln t / ln t → 0`.
`ŵ ≠ 0` for a nonempty dataset, from its margin constraint.

**Landed (c3d4c2)** 2026-11-01: `DeepLearning/StageDirection`.
`ln_le_lin` gives `A ln L + C ≤ c L` for `L ≥ L₀ ≥ 1` and any sign
of `A`, from `ln_le_sub1` at `L/k` with `k = 2|A|/c + 1`, so no
square root is needed. `direction_of_loglog_residual` runs the proof of
`direction_of_bounded_residual` with `c = ε‖ŵ‖/(2(2+ε))` and threshold
`m + S T` (`leq_add_r`, `leq_add_l`). `wh0_pos` is `max_margin_pos`
at stage 0, whose points are `stage_pts X idmap _` by definition
(`N := S N` must be given). Theorem 3 is now proved whole for every
nonempty separable dataset. `ln_le_lin` and
`direction_of_loglog_residual` moved to `DeepLearning/ImplicitBias` on
2026-11-05 (S21-5), where `direction_of_bounded_residual` is their case
`A = 0`, `T = 0`.

**Checked against.** The AFP entry *Sigmoid_Universal_Approximation*,
p. 25 (rendered); arXiv 2512.03635v1, Lemma 6.1 and Theorem 6.2, p. 7
(rendered); Costarelli and Spigler not read (closed); the statements
typechecked at `05b6a89`.

## Universal approximation (b)

**Statements.** Telgarsky's notes, section 2.2, pp. 13–14 (rendered
p. 14): Theorem 2.2 is the Stone-Weierstrass theorem; Lemma 2.3 shows
that the span of `x ↦ exp(aᵀ x)` is dense in the continuous functions
on a compact set; Theorem 2.3 (Hornik, Stinchcombe and White) deduces
that shallow networks with a sigmoidal (or ReLU) activation are dense
on compact sets, by approximating each exponential, a ridge function
of `aᵀ x`, by a one-variable network. TorchLean (a Lean development,
arXiv 2602.22631v2), Appendix F, Theorem F.1, p. 53 (rendered), states
the ReLU case on any compact `K ⊆ R`ᵈ: for continuous `f` and `ε > 0`
some single-hidden-layer ReLU network is within `ε` of `f` on `K`; it
is a statement shape only. Bach's section 9.3.1 proves
several-variable density through Fourier representations instead;
the node's Stone-Weierstrass route is Telgarsky's.

**Route.**

1. The box. Quince's `CompactBox.compact_box` makes `vec_box lo hi` a
   compact subset of `R`ᵈ with the sup metric, but `stone_weierstrass`
   wants a compact space. Build the subspace `box lo hi`, its metric,
   and `compact_subspace`: the whole subspace is compact.
2. The exponential span `exp_span` over lists `(c, a)`: closed under
   sums (`exp_sum_app`), products (`exp_sum_mult`, by
   `exp (a · x) exp (a' · x) = exp ((a + a') · x)`) and constants, so
   an `IsFunctionAlgebra`.
3. Its members are continuous (composition of `exp` with a continuous
   linear map, then sums), and it separates points (`a = e_i` at the
   coordinate where two points differ, and `exp_increasing`).
4. `stone_weierstrass` gives `exp_span_dense`.
5. For each exponential `exp (a · x)`, `a · x` ranges over a bounded
   interval on the box (`dot_box_bound`); the one-variable
   universality hypothesis gives a shallow network in `t = a · x`, and
   `shallow_ridge` turns it into a network in `x`. `shallow_plus` sums
   the networks for the terms of the list. Choose the precision of each
   term as `ε / (2 Σ |c|)`.

**Lemmas in build order.**

```coq
(* proposed shape: one-variable density, which row (a) and the ReLU row (b2) prove *)
Definition IsUniversal1 (sigma : R -> R) : Type
  := forall (f : R -> R) (a b : R), a < b -> continuous_on f a b -> forall eps, 0 < eps ->
     merely {m : nat & {u : fvec (R := R) m & {w : matrix (R := R) m 1 & {t : fvec (R := R) m &
       {c : R & forall x, a ≤ x -> x ≤ b
         -> Rabs (shallow sigma u w t c (fun _ => x) - f x) < eps}}}}}.

Lemma sigmoidal_universal1 `{ExcludedMiddle} (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) : IsUniversal1 sigma.
Lemma relu_universal1 `{ExcludedMiddle} : IsUniversal1 relu.

(* in a section over `{Funext} {d : nat} *)
Definition box (lo hi : fvec (R := R) d) : Type := {x : fvec (R := R) d & vec_box lo hi x}.
Definition box_dist {lo hi : fvec (R := R) d} (p q : box lo hi) : R := sup_dist p.1 q.1.
Global Instance ismetric_box (lo hi : fvec (R := R) d) : IsMetric (@box_dist lo hi).
Lemma compact_subspace (lo hi : fvec (R := R) d)
  : @IsCompact (box lo hi) (open_metric box_dist) ⊤.

(* then over (lo hi : fvec d), with the box's metric topology and open_R *)
Fixpoint exp_sum (l : list (R * fvec (R := R) d)) (x : fvec (R := R) d) : R
  := match l with
     | nil => 0
     | (c, a) :: l' => c * exp (dot a x) + exp_sum l' x
     end.
Definition exp_span (g : box lo hi -> R) : HProp
  := merely {l : list (R * fvec (R := R) d) & forall x, g x = exp_sum l x.1}.

Lemma exp_sum_app (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
  : exp_sum (l1 ++ l2) x = exp_sum l1 x + exp_sum l2 x.
Definition exp_pairs (l1 l2 : list (R * fvec (R := R) d)) : list (R * fvec (R := R) d)
  := fold_right (fun p acc => list_map (fun q => (fst p * fst q, snd p + snd q)) l2 ++ acc)
       nil l1.
Lemma exp_sum_mult (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
  : exp_sum l1 x * exp_sum l2 x = exp_sum (exp_pairs l1 l2) x.

Global Instance isfunctionalgebra_exp_span : IsFunctionAlgebra exp_span.
Lemma exp_span_continuous (g : box lo hi -> R) : exp_span g -> IsContinuous g.
Lemma exp_span_separates : separates_points exp_span.
Theorem exp_span_dense (f : box lo hi -> R) (cf : IsContinuous f) : uniform_closure exp_span f.

Lemma dot_box_bound (a : fvec (R := R) d) (x : box lo hi)
  : Rabs (dot a x.1) ≤ sum_fin d (fun i => Rabs (a i) * Rmax (Rabs (lo i)) (Rabs (hi i))).
Lemma shallow_ridge (sigma : R -> R) {m : nat} (u : fvec (R := R) m) (w : matrix (R := R) m 1)
  (t : fvec (R := R) m) (c : R) (a x : fvec (R := R) d)
  : shallow sigma u w t c (fun _ => dot a x)
    = shallow sigma u (fun j i => w j fin_zero * a i) t c x.

Theorem universal_approximation (sigma : R -> R) (hu : IsUniversal1 sigma)
  (f : box lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
  : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
      {c : R & forall x : box lo hi, Rabs (shallow sigma u W t c x.1 - f x) < eps}}}}}.
```

**Already in Quince.**

- `Probability/StoneWeierstrass.stone_weierstrass` (section 12's
  Stone-Weierstrass (b)): a compact metric space as `⊤`, an
  `IsFunctionAlgebra` of continuous functions that separates points;
  `Topology/FunctionAlgebra.IsFunctionAlgebra`, `uniform_closure`,
  `separates_points`.
- `Topology/CompactBox.vec_box` and `compact_box`;
  `Topology/SupMetric.sup_dist`; `Topology/RealMetric.open_R`,
  `continuity_iff`; `Topology/Space.continuous_compose`.
- `Probability/Weierstrass.weierstrass` (polynomials on an interval) is
  not needed here.

**Obstacles.**

- No lemma at `05b6a89` turns a compact subset into a compact subspace;
  `compact_subspace` is new and belongs in `Topology/`, not here.
- `Topology/RealContinuous` has sums, scalars and `max` but no product
  rule; `exp_span_continuous` goes through composition with `exp`
  and sums only, which suffices.
- The row's prerequisite "(a)" is too narrow: ReLU networks need the
  ReLU row's `relu_universal_1d` instead, so `IsUniversal1` is the
  interface and either row discharges it.
- `DeepLearning/ReluDensity.relu_universal_1d_shallow` concludes in
  `IsUniversal1 relu`'s body, so `relu_universal1` is that corollary.
  `DeepLearning/SigmoidalDensity.sigmoidal_universal_1d_shallow`
  (landed 2026-11-01) concludes in `IsUniversal1 sigma`'s body, from
  `Sigmoidal.IsSigmoidal` and `IsBoundedFun`, so `sigmoidal_universal1`
  is that corollary.
- The theorem is on a box, not an arbitrary compact set; Telgarsky's
  Theorem 2.3 is on compact sets. A compact set lies in a box, so the
  general form follows once compact sets of `R`ᵈ are bounded, which a
  batch should check exists before proving it.

**Split.** (a) the compact subspace, the exponential span and its
density (steps 1–4), in `Topology/CompactSubspace` and
`DeepLearning/ExpSpan`; (b) the theorem (step 5), in
`DeepLearning/UniversalApproximation`.

**Landed (b1)** 2026-11-01, as the map's row (b1): `Topology/CompactSubspace`
states the subspace for any compact subset of any metric space
(`sub_dist`, `ismetric_sub_dist`, `compact_subspace`), and
`DeepLearning/ExpSpan` takes `box_space lo hi` and `box_dist` as that
subspace of `vec_box lo hi` (steps 1-4 as proposed, with
`exp_scale` in place of `list_map` inside `exp_pairs`, and separation
by `e^{(x - y) · z}` through `EuclideanNorm.dot_self_zero` in place of a
coordinate). `continuous_dot` there is step 5's continuity of `a · x`;
`dot_box_bound`, `shallow_ridge` and the theorem are row (b2). Give
`stone_weierstrass` the compactness term inline (`pitfalls.md`,
Universes: diagnosis and sections).

**Landed (b2)** 2026-11-01, as the map's row (b2):
`DeepLearning/UniversalApproximation` has `IsUniversal1` as proposed,
with `sigmoidal_universal1`, `logistic_universal1` and `relu_universal1`
as corollaries; `dot_box_bound` bounds by
`box_radius a = Σᵢ |aᵢ| (|loᵢ| + |hiᵢ|)` in place of `Rmax`, through
`dot_vec_bound` on any vectors; `shallow_ridge` takes the one-input
weight at `fin_last`. In place of the precision `ε / (2 Σ |c|)`, each
term `c e^{a · x}` is approximated as a whole by a network of `c e^t`
on `[-B - 1, B + 1]` (`ridge_exp_approx`), and `exp_sum_approx` halves
the precision at each term of the list, through `shallow_approx` (the
theorem's conclusion as a predicate), `shallow_approx_zero` and
`shallow_approx_plus`. Telgarsky's Theorem 2.3 (p. 14) is stated for
`[0, 1]`ᵈ (Definition 2.1 and Remark 2.4, p. 12, reduce compact sets to
it by rescaling); the form on an arbitrary compact set of `R`ᵈ is not
proved.

**Checked against.** Telgarsky's notes, Theorem 2.2 (p. 13, text),
Lemma 2.3 and Theorem 2.3 (pp. 13–14, rendered p. 14); Bach, section
9.3.1 (rendered p. 256), for the different route; TorchLean,
Theorem F.1, p. 53 (rendered); the statements typechecked at
`05b6a89`.

## Universal approximation (b1b)

This continues "Universal approximation (b)". Telgarsky's proof of
Lemma 2.2 is complete, and Quince's `DeepLearning/ExpSpan` already
follows its twin, Lemma 2.3, so this is a short section (short hint).

**Statement.** Telgarsky, *Deep learning theory lecture notes* (version
2021-10-27 v0.0-e7150f2d), Lemma 2.2, p. 13: `F_cos,d` is universal.
`F_cos,d` is the span of `x ↦ cos(wᵀx + b)` (definition of `F_σ,d`,
p. 12; universality, Definition 2.1, p. 12, on a compact set). The
proof checks Stone–Weierstrass (Theorem 2.2, p. 13); the separator for
`x ≠ x'` is `f(z) = cos((z − x')ᵀ(x − x')/‖x − x'‖²)`, with
`f(x) = cos(1) ≠ cos(0) = f(x')`. Products close under
`2 cos y cos z = cos(y + z) + cos(y − z)` (p. 12).

**Proof to follow.** Lemma 2.2's four steps, p. 13, in the layout of
`ExpSpan`: a list of `(c, (a, b))` stands for `Σ c cos(a · x + b)`;
closure under products by `CosineSum.cos_mult_cos`; continuity by
`TrigDerivative.continuity_pt_cos` composed with `ExpSpan.continuous_dot`
plus a constant; separation by the normalised separator above, with
`cos 1 < cos 0` from `CosZero.cos_decreasing_02`; density by
`stone_weierstrass` with the compactness term given inline, as in
`exp_span_dense`.

**Gaps.** The notes write `∈ F_d` for the separator (p. 13) where
`F_cos,d` is meant, and the separator needs `‖x − x'‖² ≠ 0`, which a
session gets from `x ≠ x'` through `dot_self_zero`, as
`exp_span_separates` does. Nothing else is missing.

**Lemmas** (typechecked; section over `` `{Funext} {d : nat} (lo hi :
fvec d) ``, `ExcludedMiddle` from L5 on, as `cos_mult_cos` and
`cos_decreasing_02` take it). L1 the sum, L2 `cos_ridge_sum_app`, L3
the product lists, L4 `cos_ridge_sum_scale`, L5 `cos_ridge_sum_mult`,
L6 the algebra, L7 continuity, L8 the separator's values, L9
`cos 1 < cos 0`, L10 separation, L11 density.

```coq
Fixpoint cos_ridge_sum (l : list (R * (fvec (R := R) d * R))) (x : fvec (R := R) d) : R
  := match l with
     | nil => 0
     | (c, (a, b)) :: l' => c * cos (dot a x + b) + cos_ridge_sum l' x
     end.
Example cos_ridge_sum_one (c b : R) (a x : fvec (R := R) d)
  : cos_ridge_sum ((c, (a, b)) :: nil) x = c * cos (dot a x + b) + 0
  := idpath.
Definition cos_ridge_span (g : box_space lo hi -> R) : HProp
  := Build_HProp (merely {l : list (R * (fvec (R := R) d * R)) &
                            forall x, g x = cos_ridge_sum l x.1}).
Lemma cos_ridge_sum_app (l1 l2 : list (R * (fvec (R := R) d * R))) (x : fvec (R := R) d)
  : cos_ridge_sum (l1 ++ l2) x = cos_ridge_sum l1 x + cos_ridge_sum l2 x.
Fixpoint cos_ridge_scale (c : R) (a : fvec (R := R) d) (b : R)
  (l : list (R * (fvec (R := R) d * R))) : list (R * (fvec (R := R) d * R))
  := match l with
     | nil => nil
     | (c', (a', b')) :: l' =>
         (/ 2 * (c * c'), (a + a', b + b')) :: (/ 2 * (c * c'), (a - a', b - b'))
           :: cos_ridge_scale c a b l'
     end.
Fixpoint cos_ridge_pairs (l1 l2 : list (R * (fvec (R := R) d * R)))
  : list (R * (fvec (R := R) d * R))
  := match l1 with
     | nil => nil
     | (c, (a, b)) :: l1' => cos_ridge_scale c a b l2 ++ cos_ridge_pairs l1' l2
     end.
Lemma cos_ridge_sum_scale (c : R) (a : fvec (R := R) d) (b : R)
  (l : list (R * (fvec (R := R) d * R))) (x : fvec (R := R) d)
  : cos_ridge_sum (cos_ridge_scale c a b l) x = c * cos (dot a x + b) * cos_ridge_sum l x.
Lemma cos_ridge_sum_mult (l1 l2 : list (R * (fvec (R := R) d * R))) (x : fvec (R := R) d)
  : cos_ridge_sum l1 x * cos_ridge_sum l2 x = cos_ridge_sum (cos_ridge_pairs l1 l2) x.
Global Instance isfunctionalgebra_cos_ridge_span : IsFunctionAlgebra cos_ridge_span.
Lemma cos_ridge_span_continuous (g : box_space lo hi -> R) (hg : cos_ridge_span g)
  : IsContinuous g.
Lemma cos_ridge_separator (x x' : fvec (R := R) d) (hxx : dot (x - x') (x - x') <> 0)
  : (cos_ridge_sum ((1, (scalar (/ dot (x - x') (x - x')) (x - x'),
                        - (dot x' (x - x') / dot (x - x') (x - x')))) :: nil) x = cos 1 + 0)
    * (cos_ridge_sum ((1, (scalar (/ dot (x - x') (x - x')) (x - x'),
                        - (dot x' (x - x') / dot (x - x') (x - x')))) :: nil) x' = cos 0 + 0).
Lemma cos_one_lt : cos 1 < cos 0.
Lemma cos_ridge_span_separates : separates_points cos_ridge_span.
Theorem cos_ridge_span_dense (f : box_space lo hi -> R) (cf : IsContinuous f)
  : uniform_closure cos_ridge_span f.
```

The names avoid `TrigSeries.cos_sum` and `CosineSum.cos_scale`,
`cos_pairs`, which exist. Hand test of L8: `x = (2, 1)`, `x' = (1, 1)`
give `x − x' = (1, 0)`, norm `1`, bias `−1`, so `f(x) = cos 1`,
`f(x') = cos 0`.

**Starts from** (confirmed at `5b0ed38c`): `DeepLearning/ExpSpan.v`
(`box_space`, `box_dist`, `continuous_dot`, `continuous_sum_fin`, and
`exp_span_dense` as the template), `Analysis/CosineSum.v`
(`cos_mult_cos`), `Analysis/CosZero.v` (`cos_decreasing_02`),
`Analysis/TrigDerivative.v` (`continuity_pt_cos`),
`Analysis/TrigSeries.v` (`cos_0`), `Topology/FunctionAlgebra.v`
(`IsFunctionAlgebra`, `separates_points`), `Probability/StoneWeierstrass.v`
(`stone_weierstrass`), `LinearAlgebra/EuclideanNorm.v`
(`dot_self_zero`). One session: (b1b) L1–L11 in
`DeepLearning/CosSpan.v`.

**Checked against.** Telgarsky, pp. 12–13 (rendered p. 13, text
p. 12); typechecked at `f34319d0`.

**Checked against.** Telgarsky, *Deep learning theory lecture notes*,
2021-10-27 v0.0-e7150f2d, p. 13 (rendered pages), p. 12 (page text). The
Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Depth separation

**Statements.** Two versions, the second used here:

- Telgarsky, "Benefits of depth in neural networks", COLT 2016 (PMLR
  49; arXiv 1602.04485v2), Theorem 1.1, p. 2 (rendered): for every
  `k ≥ 1` and `d ≥ 1` there is `f : R`ᵈ` → R` computed by a standard
  ReLU network with `2k³ + 8` layers and `3k³ + 12` nodes such that
  every function computed by `(t, α, β)`-semi-algebraic gates in
  at most `k` layers and at most `2ᵏ / (tαβ)` nodes (or by a small
  combination of decision trees) is at `L¹` distance at least `1/64`
  on `[0, 1]`ᵈ.
- Telgarsky's notes, section 5.2, Theorem 5.1, p. 35 (rendered): the
  ReLU case for `L ≥ 2`: `Δ^{L²+2}` (the triangle map iterated) is a
  ReLU network with `3L² + 6` nodes and `2L² + 4` layers, and any ReLU network with at most `2^L` nodes and at
  most `L` layers has `∫₀¹ |f - g| ≥ 1/32`. Proposition 5.1 (p. 34)
  computes `Δᵏ`, and Lemma 5.1 (p. 36) bounds the affine pieces of a
  network by its widths and depth.

**Route.**

1. The triangle `tri` as three ReLUs; on `[0, 1/2]` and `[1/2, 1]` it
   is `2x` and `2 - 2x`, and it maps `[0, 1]` to itself.
2. `tri_iter k` alternates between `0` and `1` on the grid of mesh
   `2⁻ᵏ` (`tri_iter_even`, `tri_iter_odd`), by induction on `k` and
   the two pieces.
3. `tri_iter k` is a network of depth `k + 1` and width `3`
   (`tri_iter_net`), by the feedforward row's composition.
4. Counting knots: with the ReLU row's knot lists, each layer of width
   `w` turns `l` knots into at most `(2w + 2)(l + 2)` (step 3 of the
   ReLU row on each unit, `length_succ_zeros`); by induction a network
   of width `≤ w` and depth `≤ L + 1` has at most `(2w + 2)^{L+1}`
   knots on `[a, b]` (`ffnet_knots`). This is cruder than Lemma 5.1's
   count and is chosen because it is a clean induction.
5. Sup form: if the knots are fewer than `2ᵏ`, some double cell
   `[2j/2^{k+1}, (2j+2)/2^{k+1}]` contains none (`knots_miss_cell`, by
   pigeonhole). There `g` is affine, while `tri_iter (S k)` goes
   `0, 1, 0`; an affine function is at distance `≥ 1/2` from it at one
   of the three points (`affine_misses_peak`).
6. `L¹` form: on every knot-free double cell the same comparison holds
   on a set of positive length; summing over the cells without knots
   gives a constant lower bound. The `1/32` of the scratch statement
   is Theorem 5.1's constant and has not been checked against this
   counting; a batch must redo the count and may get a different
   constant.

**Lemmas in build order.**

```coq
(* proposed shapes; relu, ffnet, net1, IsPwlOn from the rows above *)
Fixpoint ffnet_width_le {n m : nat} (N : ffnet n m) (w : nat) : Type
  := match N with
     | @ffnet_affine _ _ _ _ => Unit
     | @ffnet_layer _ h _ _ _ N' => (h <= w)%nat * ffnet_width_le N' w
     end.

Definition tri (x : R) : R := 2 * relu x - 2 * 2 * relu (x - / 2) + 2 * relu (x - 1).
Fixpoint tri_iter (k : nat) (x : R) : R
  := match k with
     | O => x
     | S k' => tri (tri_iter k' x)
     end.

Lemma tri_left (x : R) (h0 : 0 ≤ x) (h1 : x ≤ / 2) : tri x = 2 * x.
Lemma tri_right (x : R) (h0 : / 2 ≤ x) (h1 : x ≤ 1) : tri x = 2 - 2 * x.
Lemma tri_unit (x : R) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (0 ≤ tri x) * (tri x ≤ 1).
Lemma tri_iter_even (k j : nat) (hj : (2 * j <= nat_pow 2 k)%nat)
  : tri_iter k (INR (2 * j) / pow 2 k) = 0.
Lemma tri_iter_odd (k j : nat) (hj : (2 * j + 1 <= nat_pow 2 k)%nat)
  : tri_iter k (INR (2 * j + 1) / pow 2 k) = 1.
Theorem tri_iter_net (k : nat)
  : {N : ffnet 1 1 & (ffnet_depth N = S k) * ffnet_width_le N 3
                     * forall x, net1 N x = tri_iter k x}%type.

(* next_knot, succ_zeros: a refinement of row (a)'s pwl_relu_comp; see Obstacles *)
Lemma length_succ_zeros (f : R -> R) (ps : list R) : (length (succ_zeros f ps) <= length ps)%nat.
Theorem ffnet_knots (w L : nat) (N : ffnet 1 1) (hw : ffnet_width_le N w)
  (hL : (ffnet_depth N <= S L)%nat) (a b : R)
  : merely {l : list R & IsPwlOn (net1 N) a b l
             * (length l <= nat_pow (2 * w + 2) (S L))%nat}%type.
Lemma knots_miss_cell (k : nat) (l : list R) (hl : (length l < nat_pow 2 k)%nat)
  : merely {j : nat & (j < nat_pow 2 k)%nat
      * knot_free l (INR (2 * j) / pow 2 (S k)) (INR (2 * j + 2) / pow 2 (S k))}%type.
Lemma affine_misses_peak (g : R -> R) (x y z : R) (hxz : x < z) (hzy : z < y)
  (hmid : (y - x) * g z = (y - z) * g x + (z - x) * g y) (e : 2 * z = x + y)
  : (/ 2 ≤ Rabs (g x)) + (/ 2 ≤ Rabs (g y)) + (/ 2 ≤ Rabs (1 - g z)).

Theorem depth_separation_sup (w L k : nat)
  (hk : (nat_pow (2 * w + 2) (S L) < nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  : merely {x : R & (0 ≤ x) * (x ≤ 1) * (/ 2 ≤ Rabs (net1 N x - tri_iter (S k) x))}%type.

(* constant to be re-derived; see step 6 *)
Theorem depth_separation_l1 (w L k : nat)
  (hk : (nat_pow (2 * w + 2) (S L) < nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  (pr : Riemann_integrable (fun x => Rabs (net1 N x - tri_iter (S k) x)) 0 1)
  : / (2 * 2 * 2 * 2 * 2) ≤ RiemannInt _ 0 1 pr.
```

**Already in Quince.**

- `Analysis/Integral.RiemannInt`, `Riemann_integrable`;
  `Analysis/IntegralContinuous.continuity_implies_RiemannInt` and
  `Analysis/IntegralPiecewise` for splitting the integral over cells.
- `Reals/Pow.pow`, `Reals/Axioms.INR`, HoTT's `nat_pow`.
- The feedforward row's composition and the ReLU row's knot lists.

**Obstacles.**

- The ReLU row's `pwl_relu_comp`, as landed in row (a), adds the chord
  zeros of every pair of points (`pair_zeros`), which grows
  quadratically; the depth count needs the successor-only list
  `succ_zeros`. A batch for this row first proves `pwl_relu_comp` again
  with `succ_zeros`, where `next_knot` chooses by `Rle_lt_dec` (which on the
  cuts takes `ExcludedMiddle`): on a knot-free `[x, y]` with a sign change, the
  point `list_min_such` gives for `y ≤ k` is the successor of the one
  `list_max_such` gives for `k ≤ x` (`PiecewiseLinear`, as
  `pwl_relu_comp` uses them), since no point of the
  list lies strictly between them.
- The uniform-width count is too weak for Theorem 5.1's parameters.
  Theorem 5.1 bounds total nodes (`≤ 2^L`) and layers (`≤ L`); one
  layer may then have width `2^L`, and `(2 · 2^L + 2)^{L+1}` exceeds
  the `2^{L²+2}` pieces of `Δ^{L²+2}`. Lemma 5.1 (p. 36, text) instead
  bounds a node in layer `i` by `2^i ∏_{j<i} m_j` pieces from the
  per-layer widths `m_j`, and the whole network by `(2m/L)^L` with `m`
  the total. A batch that wants Telgarsky's parameters should state
  `ffnet_knots` with per-layer widths (a product of `2m_j + 2`
  factors) and finish with the arithmetic-geometric mean inequality;
  the scratch `depth_separation_sup` is the weaker uniform-width
  corollary, correct as stated.
- `depth_separation_l1` takes integrability as a hypothesis; a batch
  should discharge it from continuity of both functions.
- The COLT paper's semi-algebraic gates are out of scope; the node is
  the ReLU case.

**Split.** (a) steps 1–5, the sup form, in `DeepLearning/Triangle` and
`DeepLearning/DepthSeparation`; (b) step 6, the `L¹` form. On
2026-11-01 the map split (a) into (a1), steps 1–3, and (a2), steps 4–5.

**Landed (a1)** 2026-11-01: `DeepLearning/Triangle` has `tri` (renamed
`tri_map`, since `Hierarchy/DiagonalSum` has a `tri`), `tri_left`, `tri_right`, `tri_unit` and `tri_iter` as proposed, and
`tri_iter_succ` (`Δᵏ⁺¹ = Δᵏ ∘ Δ`), which the grid induction uses. The
grid lemmas take real hypotheses and points in place of `nat` ones:
`tri_iter_even k j : 2 * INR j ≤ pow 2 k -> tri_iter k (2 * INR j /
pow 2 k) = 0`, and `tri_iter_odd` at `(2 * INR j + 1) / pow 2 k`; both
come from `tri_grid`, which states them for any `x` with
`x * pow 2 k` equal to the numerator, so the induction divides by
nothing. `Archimedean.INR_le`, `INR_le_inv` and `INR_nat_pow` convert
to `nat` for the pigeonhole of (a2). `ffnet_width_le` is in
`Feedforward`, with `ffnet_pre_width` and `ffnet_comp_width`.
`tri_iter_net` (under `Funext`) composes `ffnet_comp tri_net N`, with
`tri_net` first, so the depth `nat_add 2 (S k)` reduces to
`S (S (S k))`. Evaluating a concrete network needs `change` to the
written sum: `cbn` leaves the vector `+` of `affine` unreduced.

**Landed (a2)** 2026-11-01: `ReluPiecewiseLinear.pwl_relu_comp` now
adds `succ_zeros f (a :: b :: l)` (with `next_knot`, `next_knot_spec`,
`length_succ_zeros`); `pair_zeros` is gone. `NetworkPiecewiseLinear.pwl_relu_vec`
states its list, `l ++ fin_concat h (fun i => succ_zeros ...)`, with
`length_fin_concat`. `DepthSeparation` has `ffnet_knots_vec`
(`length l' + 2 ≤ (w + 1)^(depth - 1) (length l + 2)`, proved through
`INR_le_inv` and `linarith` in place of `nat` arithmetic), `ffnet_knots`
(`length l + 2 ≤ 2 (w + 1)ᴸ`, sharper than the proposed `(2w + 2)^{L+1}`),
`knots_miss_cell` (a `sig`, not `merely`, for cells `c + j d` of any
width `d`, by bisection with `list_split_at`), `affine_misses_peak` on
the three values (`2 v = u + w`), `depth_separation_sup` under
`2 (w + 1)ᴸ ≤ 2ᵏ`, and `depth_separation`, which packs the witness
`tri_iter_net (S k)`. Row (b) can take the knot-free cell from
`knots_miss_cell` and the comparison from `affine_misses_peak`; it
still has to count the knot-free cells, not find one.

**Landed (b)** 2026-11-01: `DeepLearning/DepthSeparationL1.depth_separation_l1`
proves `/ 64 ≤ ∫₀¹ |net1 N - Δᵏ⁺¹|` (written `/ (2 * 2 * 2 * 2 * 2 * 2)`)
under `4 (w + 1)ᴸ ≤ 2ᵏ`, for every integrability proof; the constant is
not Theorem 5.1's `1/32`, since the widths are bounded uniformly and
each knot-free cell of width `8d` carries `d/4` (`CellIntegral.cell_bound`,
by cases on the affine piece at the ends of the middle quarter and of
the cell, with no change of variables). `CellIntegral.cells_integral`
counts the cells by the bisection of `knots_miss_cell`, its cell
hypothesis taking the ends as equations (`x = c + j d`, `y = x + d`)
so that no integrability proof is transported. `Triangle.tri_cell` gives
`Δᵏ` inside a cell (`x 2ᵏ = 2j + s` gives `s`, `2j + 1 + s` gives `1 - s`),
with `2j + s ≤ 2ᵏ` in place of `2j + 1 ≤ 2ᵏ` so that the induction
covers `x = 1`. Integrability is discharged without a case on the knots:
`PwlIntegral.pwl_integrable` splits a piecewise-linear function at its
knots, and `|f| = 2 relu f - f` keeps it piecewise linear
(`depth_separation_integrable`).

**Checked against.** Telgarsky, COLT 2016, Theorem 1.1, p. 2
(rendered), and Lemmas 3.8, 3.10, 3.11 and Theorem 3.12, pp. 8–10
(text); Telgarsky's notes, Proposition 5.1, p. 34 (text), Theorem 5.1,
p. 35 (rendered), Definition 5.1 and Lemmas 5.1–5.2, pp. 36–37 (text);
the statements typechecked at `05b6a89`.

## Generalisation of norm-bounded networks

**Statements.**

- Bartlett and Mendelson, "Rademacher and Gaussian complexities: risk
  bounds and structural results", *JMLR* 3 (2002), 463–482,
  Theorem 12, p. 469 (rendered): structural facts about Rademacher
  complexity, among them monotonicity, the convex hull, and (part 4)
  the contraction `R_n(φ ∘ F) ≤ 2 L_φ R_n(F)` for `L_φ`-Lipschitz `φ`
  with `φ(0) = 0`. Theorem 18, p. 474 (text), applies them to two-layer
  networks through Gaussian complexity.
- Telgarsky's notes, Theorem 14.1, pp. 99–100 (rendered p. 100): for
  networks whose nodes take `ρ`-Lipschitz activations, `σ(0) = 0`, of
  `ℓ¹`-bounded combinations (`‖w‖₁ ≤ B`) of the previous layer, the
  unnormalised empirical Rademacher complexity `URad` at depth `L`
  is at most `‖X‖_{2,∞} (2ρB)^L √(2 ln d)`. Lemma 14.1 (p. 100) lists
  the structural facts used, including invariance under convex hulls.
- Golowich, Rakhlin and Shamir, "Size-independent sample complexity of
  neural networks" (arXiv 1712.06541v5), Theorem 1, p. 7 (rendered):
  for activations satisfying their Lemma 1 (1-Lipschitz and
  positive-homogeneous) and real-valued networks of depth `d` with
  `‖W_j‖_F ≤ M_F(j)`, the empirical Rademacher complexity on `m`
  points is at most `(1/m) ∏ M_F(j) (√(2 log(2) d) + 1) √(Σ ‖xᵢ‖²)`.
  Their proof bounds the complexity through `(1/λ) log E sup exp(λ …)`
  and peels one layer at a time inside the exponential.

**Route.**

1. A stand-in for section 20's empirical Rademacher complexity over a
   set `V ⊆ R`ⁿ of restricted outputs, unnormalised by `n`, as the
   average over the `2ⁿ` sign vectors of the supremum of correlations.
   It is stated as a relation `IsURad V r`, because the supremum may
   not exist without boundedness.
2. Structural facts: monotonicity, the `ℓ¹` hull (a factor `2B`, from
   the hull of `V ∪ -V`), and the contraction lemma. The contraction
   lemma is Theorem 12(4)'s, coordinate by coordinate: change one sign
   at a time and use `|φ y - φ z| ≤ ρ |y - z|`.
3. Theorem 14.1 by induction on depth: the layer class at `k + 1` is
   `σ ∘ (ℓ¹ hull of the layer at k)`, so each layer multiplies by
   `2ρB` (contraction then hull). The base case, the signed
   coordinates of the sample, is Massart's finite-class lemma over
   `2d` vectors.
4. GRS Theorem 1: peel layers inside an exponential moment rather than
   the supremum, which turns the product of `2`s into the `√k` factor.
   The route goes through `E exp(λ sup …)` and Jensen; it needs section
   20's Massart-type moment bound.

**Lemmas in build order.**

```coq
(* proposed stand-in for section 20's Rademacher complexity (a); in a
   section over `{Funext} {n : nat} *)
Definition sign_val (b : Fin 2) : R := match b with inl _ => 1 | inr _ => - (1 : R) end.
Definition corr (e : Fin n -> Fin 2) (u : fvec (R := R) n) : R
  := sum_fin n (fun i => sign_val (e i) * u i).
Definition corr_set (V : fvec (R := R) n -> HProp) (e : Fin n -> Fin 2) : R -> HProp
  := fun t => merely {u : fvec (R := R) n & (V u * (t = corr e u))%type}.
Definition IsURad (V : fvec (R := R) n -> HProp) (r : R) : Type
  := {s : (Fin n -> Fin 2) -> R & (forall e, is_lub (corr_set V e) (s e))
        * (r = fsum s / pow 2 n)}%type.

Lemma urad_mono (V V' : fvec (R := R) n -> HProp) (h : forall u, V u -> V' u)
  (r r' : R) : IsURad V r -> IsURad V' r' -> r ≤ r'.

Definition map_set (phi : Fin n -> R -> R) (V : fvec (R := R) n -> HProp) : fvec (R := R) n -> HProp
  := fun v => merely {u : fvec (R := R) n & (V u * (v = fun i => phi i (u i)))%type}.
Theorem urad_contraction (rho : R) (hrho : 0 ≤ rho) (phi : Fin n -> R -> R)
  (hphi : forall i y z, Rabs (phi i y - phi i z) ≤ rho * Rabs (y - z))
  (V : fvec (R := R) n -> HProp) (r r' : R)
  : IsURad V r -> IsURad (map_set phi V) r' -> r' ≤ rho * r.

Definition l1_hull (B : R) (V : fvec (R := R) n -> HProp) : fvec (R := R) n -> HProp
  := fun v => merely {m : nat & {w : fvec (R := R) m & {us : Fin m -> fvec (R := R) n &
       prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B) (forall j, V (us j)))
         (v = fun i => sum_fin m (fun j => w j * us j i))}}}.
Theorem urad_l1_hull (B : R) (hB : 0 ≤ B) (V : fvec (R := R) n -> HProp)
  (h0 : V (fun _ => 0)) (r r' : R)
  : IsURad V r -> IsURad (l1_hull B V) r' -> r' ≤ 2 * B * r.
Lemma urad_bounded (V : fvec (R := R) n -> HProp) (M : R)
  (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : fvec (R := R) n & V u})
  : {r : R & IsURad V r}.

(* in a section over `{Funext} {d n : nat} (X : Fin n -> fvec d) *)
Definition restrict (C : (fvec (R := R) d -> R) -> HProp) : fvec (R := R) n -> HProp
  := fun u => merely {g : fvec (R := R) d -> R & (C g * (u = fun i => g (X i)))%type}.

Fixpoint layer_class (sigma : R -> R) (B : R) (k : nat) : (fvec (R := R) d -> R) -> HProp
  := match k with
     | O => fun g => merely {j : Fin d & g = fun x => x j}
     | S k' => fun g => merely {m : nat & {w : fvec (R := R) m &
         {gs : Fin m -> fvec (R := R) d -> R &
           prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B)
                      (forall j, layer_class sigma B k' (gs j)))
             (g = fun x => sigma (sum_fin m (fun j => w j * gs j x)))}}}
     end.

Definition sample_norm_2inf : R
  := fmax (fun j : Fin d => sqrt (sum_fin n (fun i => X i j * X i j))).

Theorem urad_layer_class (sigma : R -> R) (rho B : R) (hrho : 0 ≤ rho) (hB : 0 ≤ B)
  (hs0 : sigma 0 = 0) (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
  (k : nat) (r : R) (hr : IsURad (restrict (layer_class sigma B k)) r)
  : r ≤ sample_norm_2inf * pow (2 * rho * B) k * sqrt (2 * ln (2 * INR d)).

Definition frob {p q : nat} (W : matrix (R := R) p q) : R
  := sqrt (sum_fin p (fun i => sum_fin q (fun j => W i j * W i j))).
Fixpoint ffnet_frob_le {p q : nat} (N : ffnet p q) (M : nat -> R) (j : nat) : Type
  := match N with
     | @ffnet_affine _ _ W b => (frob W ≤ M j) * (b = fun _ => 0)
     | @ffnet_layer _ _ _ W b N' => (frob W ≤ M j) * (b = fun _ => 0) * ffnet_frob_le N' M (S j)
     end%type.
Definition frob_outputs (sigma : R -> R) (k : nat) (M : nat -> R) : fvec (R := R) n -> HProp
  := fun u => merely {N : ffnet d 1 & (ffnet_depth N = k) * ffnet_frob_le N M 0
                        * (u = fun i => ffnet_eval sigma N (X i) fin_zero)}%type.

Theorem urad_frobenius (sigma : R -> R) (hs0 : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
  (hs : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
  (k : nat) (M : nat -> R) (r : R) (hr : IsURad (frob_outputs sigma k M) r)
  : r ≤ fold_right (fun j acc => M j * acc) 1 (seq k)
        * (sqrt (2 * ln 2 * INR k) + 1) * sqrt (sum_fin n (fun i => dot (X i) (X i))).
```

**Already in Quince.**

- `Reals/Completeness.is_lub` and `completeness` (for `urad_bounded`);
  `Combinatorics/FiniteSum.fsum` over `Fin n -> Fin 2`, with
  `finite_forall` for its finiteness.
- `Analysis/FiniteMax.fmax`, `Analysis/Sqrt.sqrt`, `Analysis/Ln`.
- The feedforward row's `ffnet`, `ffnet_eval`, `ffnet_depth`.
- Nothing at `05b6a89` defines Rademacher complexity; section 20's rows
  (a) and (b) are absent.

**Obstacles.**

- Section 20's definition is being drafted at the same time. `IsURad`
  is a stand-in; the batch replaces it with section 20's row (a)
  definition and keeps the lemmas' shapes. Its normalisation (here by
  `2ⁿ` only, not by `n`) must be matched.
- The contraction lemma is not in section 20's rows (a) or (b) as
  written. Either section 20 adds it (Shalev-Shwartz and Ben-David,
  chapter 26, states it) or this node builds it; the lead should
  decide which.
- The notes' Theorem 14.1 states `√(2 ln d)`. Its base case, the
  coordinate projections with both signs, is a class of `2d` vectors,
  and the scratch statement uses `ln (2d)` because the finite-class
  bound over `2d` vectors gives that; whether the notes' `ln d` is a
  normalisation or a slip was not settled.
- There is no `Finite Bool` instance; signs are `Fin 2`.
- GRS's `√k` route (step 4) is longer than the other steps and needs a
  moment form of Massart's lemma that section 20's row (b) may not
  state.

**Split.** (a) steps 1–3, with the contraction and hull lemmas and
Theorem 14.1, in `DeepLearning/NetworkRademacher`; (b) step 4, GRS
Theorem 1.

**Landed (a1)** 2026-11-01: `Learning/RademacherSet` (`sign_flip`,
`expect_sign_flip`, `expect_signed_sum`, `corr_set`, `IsURad`,
`urad_le_of`, `urad_ge_of`, `urad_exists`, `urad_mono`, `urad_unique`,
`urad_nonneg`) and `Learning/RademacherSetOps` (`image_set`,
`urad_neg`, `urad_shift`, `urad_scale`, `l1_hull`, `urad_l1_hull`). The
row is split into (a1) these, (a2) the contraction lemma, (a3)
Theorem 14.1 and (b) GRS Theorem 1. `IsURad` is the stand-in of step 1
with the signs of `Learning/SignAverage` (`Fin n -> Bool`, `rsign`,
`signed_sum`, `sign_space`) in place of `Fin 2` and `sign_val`, so it
agrees with `RademacherMassart.rad_fin` on finite sets up to the
factor `n` and the `0` that `fmax` adds; the files sit in `Learning/`
because section 20's row (a) will need the same definition. The hull
bound is proved directly, not through Lemma 14.1 (3) and (4): a
combination's correlation is at most `B (S(σ) + S(-σ))`, and
`expect_sign_flip` averages `S(-σ)` to `URad(V)`. For (a2): peel one
coordinate at a time, pairing each sign vector with the one that
differs at that coordinate (an equivalence of `Fin n -> Bool`, so
`FiniteSumTypes.fsum_equiv` applies as in `expect_sign_flip`); for a
fixed pairing, `sup (A + φ(u_k)) + sup (A - φ(u'_k))` is at most
`sup (A + ρ u_k) + sup (A - ρ u'_k)` by `|φ y - φ z| ≤ ρ |y - z|` and
the symmetry of the pair. Telgarsky's notes were read at version
2021-10-27 v0.0-e7150f2d, Lemma 14.1 on p. 100 (rendered).

**Landed (a2)** 2026-11-01: `Combinatorics/FinMember` (`fin_memb`,
`fin_all`, `fin_memb_all`) and `Learning/RademacherContract`
(`equiv_flip_at`, `signed_rest`, `urad_coord_step`, `coord_hybrid`,
`urad_compare`, `urad_contract`). The source is Telgarsky's Lemma 13.3
(p. 95, rendered), which states the lemma without absolute values and
without `φ(0) = 0`; Shalev-Shwartz and Ben-David's Lemma 26.9 was not
read (the host still returned an error page) and is no longer cited.
`urad_compare` is the general form: if `|F u i - F w i| ≤ |F' u i - F'
w i|` on `V` for every coordinate, then `URad(F V) ≤ URad(F' V)`; it
replaces one coordinate at a time along `fin_all n`, and every
intermediate complexity exists because both maps are bounded by one
`M`, so `urad_contract` asks for a bounded inhabited `V`. For (a3):
Theorem 14.1 peels a layer with `urad_contract` (activations with
`σ(0) = 0`, so `0 ∈` the next class) and then `urad_l1_hull`.

**Landed (a3)** 2026-11-01: `DeepLearning/NetworkRademacher`
(`layer_class`, `restrict_sample`, `add_zero`, `urad_layer_zero`,
`restrict_succ_sub`, `layer_bounded`, `urad_layer_class_zero`,
`urad_layer_class`). The induction runs on each class with `0` added
(`add_zero`): layer `0` has no `0` of its own, and `urad_l1_hull` needs
one. Layer `k + 1` with `0` lies in `σ` of the `ℓ¹` hull of layer `k`
with `0` (the empty combination gives `σ 0 = 0`); for `k ≥ 1` adding
`0` changes nothing. The base case is `RademacherMassart.massart_lam`
with `bound_of_lam`, before the division by `n`, so the bound has
`ln (d + 1)` and needs `0 < d`. The scratch statement's `ln (2d)` is
not used: the class of layer `0` is the `d` coordinates, without
signs, as in the notes' proof. Not done: a corollary for
`Feedforward.ffnet`, whose last map is affine without an activation, so
its outputs lie in the `ℓ¹` hull of radius `B` of the last hidden layer
(bound `2B` times `urad_layer_class`), given zero biases and the
row-wise `ℓ¹` bound.

**Landed (b1)** 2026-11-01: `Learning/SignBoundedDiff` (`agree_off`,
`IsSignBounded`, `avg_last`, `sign_bounded_mgf`, `signed_sum_agree`,
`signed_point_agree`, `signed_norm_bounded`, `expect_signed_norm`,
`signed_norm_log_mgf`, `grs_tail`). Row (b) is split into (b1) this,
(b2) GRS Lemma 1 and (b3) GRS Theorem 1. The paper's sub-Gaussian step
cites Boucheron, Lugosi and Massart, Theorem 6.2; here it is proved on
`SignAverage.sign_space` by averaging over the last sign
(`expect_sign_succ`) and `cosh_le_exp`, so no measure-theoretic
McDiarmid is needed. `grs_tail` takes eq. (9) as a hypothesis for every
`λ > 0`, in the form `A ≤ (D ln 2 + ln E e^{λ M ‖Σ εᵢ xᵢ‖}) / λ`, with
`0 < D`; the points are `RademacherLinear.signed_point`. For (b2): the
lemma needs a comparison inside a convex increasing `g`, the analogue of
`RademacherContract.urad_compare` with `E sup g(…)` in place of
`E sup (…)`; the expectation of a supremum must exist, so a stand-in
like `IsURad` with `g` applied to each correlation is the likely shape,
and positive homogeneity (`σ(c y) = c σ(y)` for `c ≥ 0`) reduces a
Frobenius-bounded `W` to one row of norm `R`. For (b3): peel `D`
layers with (b2), then Jensen (`exp (λ E sup) ≤ E sup exp`) puts the
Rademacher complexity under eq. (9), and `grs_tail` ends it.

**Landed (b2a)** 2026-11-01: `Learning/RademacherConvex` (`convex_chord_le`,
`two_point_maj`, `two_point_maj_any`, `two_point_pairs`, `two_point_sign`,
`gcorr_set`, `IsGRad`, `gurad_le_of`, `gurad_unique`, `gurad_exists`,
`gurad_coord_step`, `gurad_compare`, `gurad_contract`). Row (b2) is split
into (b2a) this and (b2b) Lemma 1 itself. `IsGRad idmap V r` is
`IsURad V r` by `idpath`. The two-point inequality needs four pairs,
not only the two cross pairs (a random search over convex
nondecreasing `G` finds counterexamples with the cross pairs alone): for `|p| ≤ |x|`, `|q| ≤ |y|`, `|p - q| ≤ |x - y|`,
`G (a + p) + G (b - q)` is at most one of `G (a + x) + G (b - y)`,
`G (a - x) + G (b + y)`, `G (a + x) + G (a - x)`, `G (b + y) + G (b - y)`,
by cases on the signs of `x`, `y`, `x - y` and two-point weak
majorisation; all four pairs are bounded by the suprema of the paired
sign vectors, so `φᵢ(0) = 0` is needed (it gives `|p| ≤ |x|`). The
case proof takes about 15 seconds to check. For (b2b): with
`G = exp (c ·)` (`Young.convex_exp` composed with scaling), the step
`g(|z|) ≤ g(z) + g(-z)` and the sign flip (`RademacherSet.expect_sign_flip`)
give the factor 2, and positive homogeneity reduces `‖W‖_F ≤ R` to one
row; `gurad_contract` then removes `σ`.

**Landed (b2b)** 2026-11-01: `DeepLearning/FrobeniusPeel`, since 2026-11-05
`FrobeniusLayer` for the complexity and the layer class (`gnorm_set`,
`IsGNRad`, `gnrad_le_of`, `gnrad_unique`, `gnrad_single`,
`signed_point_norm_le`, `gnrad_exists`, `frob`, `layer_set`,
`sigma_zero`, `row_norm_zero`, `row_rescale`, `peel_point`, `abs_le_both`,
`gnrad_peel`, `layer_set_bounded`). `IsGNRad g V r` is
`r = E_σ sup_{v ∈ V} g (‖Σ σᵢ vᵢ‖)` for samples `v : Fin n -> fvec d`
(`RademacherLinear.signed_point`); `layer_set σ B V` is
`{i ↦ act_vec σ (matrix_apply W (v i)) : v ∈ V, frob W ≤ B}`, with
`frob W = √(Σ_j ‖W j‖²)` over rows. `gnrad_peel` asks for `g ≥ 0`
convex nondecreasing, `σ (c y) = c σ y` for `c ≥ 0`, `σ` 1-Lipschitz,
`0 ≤ B` and `V` bounded by `M` and inhabited, and gives
`r ≤ 2 r'` with `r'` the complexity of `V` under `t ↦ g (B t)`. The
row choice (`peel_point`) rescales every row to norm `‖W‖_F` and takes
the largest by `FiniteArgmax.fin_argmax`; the case `‖W‖_F = 0` is
separate. For (b3): start from the singleton class of the inputs
(`gnrad_single`), apply `gnrad_peel` once per layer with
`g = exp (λ ∏ M_j ·)`, bounding each class by `layer_set_bounded` and
inhabiting it by `layer_set_zero`; `ffnet_eval` uses
`affine W b = matrix_apply W x + b`, so zero biases must be rewritten
away, and its last layer is affine without `σ` (a 1 × h matrix, whose
Frobenius norm is the row's norm, so Cauchy-Schwarz replaces the peel).

**Landed (b3)** 2026-11-01: `DeepLearning/FrobeniusNetwork`
(`hidden_class`, `frob_outputs`, `mprod`, `mprod_nonneg`,
`hidden_bounded`, `hidden_inhabited`, `convex_exp_scale`,
`sigma_hom_abs_le`, `hidden_peel`, `urad_frob_outputs`). The widths are a
sequence `wd : nat -> nat`, so the class at layer `k` lives in
`Fin n -> fvec (wd k)`; layer `0` is the sample and layer `k + 1` is
`FrobeniusLayer.layer_set` of layer `k`. `frob_outputs k` adds a last
row `w` with `‖w‖ ≤ M_k`; the bound is
`URad ≤ mprod Mf (k + 1) (√(2 ln 2 (k + 1)) + 1) √(Σ ‖xᵢ‖²)`. The
peel gives `2^k`, and `grs_tail` is called with `D = k + 1`, so the
`ln 2` term is `k + 1` where `k` would do. Not done: the statement for
`Feedforward.ffnet` (zero biases, `ffnet_eval` through `affine`), as for
row (a3).

**Checked against.** Bartlett and Mendelson, Theorem 12, p. 469
(rendered), and Theorem 18, p. 474 (text); Telgarsky's notes,
Theorem 14.1 and Lemma 14.1, pp. 99–100 (rendered p. 100); Golowich,
Rakhlin and Shamir, arXiv 1712.06541v5, Lemma 1 (p. 6, text),
Theorem 1 (p. 7, rendered) and its proof, eqs. (9)-(10) (p. 8, rendered), Lemma 2 and Theorem 2 (p. 9, text); Bach,
Exercise 9.2, p. 256 (rendered), for a comparison bound; the
statements typechecked at `05b6a89`.

## Generalisation of norm-bounded networks (a1c)

This continues "Generalisation of norm-bounded networks". The row says
"over (a1b)", but the route below does not need (a1b): Bartlett and
Mendelson's complexity has an absolute value, and with it the convex
hull, the scale `c` and the shift reduce to Quince's present
`RademacherSet`, `RademacherSetOps` and `RademacherContract`. The row is
ready.

**Statements.** Bartlett and Mendelson, JMLR 3 (2002). The empirical
complexity is `R̂_n(F) = E[sup_{f∈F} |(2/n) Σᵢ σᵢ f(Xᵢ)| | X₁, …, Xₙ]`
and `R_n(F) = E R̂_n(F)` (Definition 2, p. 464). Theorem 12, p. 469,
parts used here:

- (2) `R_n(F) = R_n(conv F) = R_n(absconv F)`.
- (3) For every `c ∈ R`, `R_n(cF) = |c| R_n(F)`.
- (5) For uniformly bounded `h`, `R_n(F + h) ≤ R_n(F) + ‖h‖∞/√n`
  (false as printed; see Faults).
- (6) For `1 ≤ q < ∞`, `L_{F,h,q} = {|f − h|^q : f ∈ F}`, `h` uniformly
  bounded; if `‖f − h‖∞ ≤ 1` for every `f ∈ F`, then
  `R_n(L_{F,h,q}) ≤ 2q (R_n(F) + ‖h‖∞/√n)`.
- (7) `R_n(Σᵢ₌₁ᵏ Fᵢ) ≤ Σᵢ₌₁ᵏ R_n(Fᵢ)`.

Their proofs are on p. 470. Part (4), `R_n(φ ∘ F) ≤ 2L_φ R_n(F)` for
`φ(0) = 0`, is cited to Ledoux and Talagrand; (6) uses it.

Here, as in row (a1), a class restricted to the sample is a set
`V ⊆ R`ⁿ, and the unnormalised complexity with the absolute value is
`URad (V ∪ −V)`, since `sup_V |⟨σ, u⟩| = sup_{V ∪ −V} ⟨σ, u⟩`. So
`R̂_n(F) = (2/n) URad(sym_set V)`. The forms below are per sample (for
`R̂_n`), unnormalised; `R_n` follows by averaging over the sample, which
Quince does not state for sets. These are restatements, not the
paper's notation.

- F1 (2, conv). `URad(sym(conv V)) = URad(sym V)`, `V` inhabited.
- F2 (2, absconv). `URad(l1_hull 1 V) = URad(sym V)`: the `ℓ¹` hull of
  radius `1` is `absconv V` and is symmetric.
- F3 (3). `URad(sym(cV)) = |c| URad(sym V)` for every real `c`.
- F4 (5, corrected). `URad(sym(V + a)) ≤ URad(sym V) + √(Σᵢ aᵢ²)`; so
  `R̂_n(F + h) ≤ R̂_n(F) + 2‖h‖∞/√n`. The `√(Σ aᵢ²)` form is the proof's
  (p. 470) and is sharper than `√n ‖h‖∞`.
- F5 (4, absolute form). `URad(sym(φ ∘ V)) ≤ 2ρ URad(sym V)` for
  `ρ`-Lipschitz `φᵢ` with `φᵢ(0) = 0`, `V` bounded and inhabited.
- F6 (6, corrected). With `|uᵢ − aᵢ| ≤ 1` on `V`:
  `URad(sym{|u − a|^q}) ≤ 2q (URad(sym V) + √(Σ aᵢ²))`; so
  `R̂_n(L_{F,h,q}) ≤ 2q (R̂_n(F) + 2‖h‖∞/√n)`. Stated for whole `q ≥ 1`
  through `pow`; real `q` needs `RealPower.power`.
- F7 (7). `URad(sym(V + W)) ≤ URad(sym V) + URad(sym W)` for the
  Minkowski sum; `k` classes by induction.

**Route.**

1. `sym_set V` is `V ∪ −V`. For each sign vector its supremum is
   `sup_V |⟨σ, u⟩| ≥ 0` when `V` is inhabited.
2. F2: `l1_hull 1 V` contains `sym_set V` (weights `±1` on one point),
   and each combination's correlation is
   `Σ wⱼ ⟨σ, uⱼ⟩ ≤ (Σ |wⱼ|) sup |⟨σ, u⟩|`. So the two sets have the same
   least upper bound at each `σ` (`RademacherSetOps.is_lub_same`
   pattern), hence the same `IsURad`. `l1_hull` is symmetric
   (`sym_set_l1_hull`, negate the weights).
3. F1: `sym V ⊆ sym(conv V) ⊆ l1_hull 1 V`; `urad_mono` twice and F2.
4. F3: decide `c` by `Reals/Derived.Rle_lt_dec` (under `ExcludedMiddle`).
   For `c ≠ 0`, `sym(cV) = sym(|c| V)` as sets, then
   `RademacherSetOps.urad_scale` with `|c| > 0`; for `c = 0` the set is
   `{0}` and both sides are `0`.
5. F4: `|⟨σ, u + a⟩| ≤ |⟨σ, u⟩| + |⟨σ, a⟩|` (`AbsTriangle.Rabs_triang`)
   bounds each supremum (`urad_le_of`); then
   `E |⟨σ, a⟩| ≤ √(E ⟨σ, a⟩²) = √(Σ aᵢ²)` by
   `RademacherLinear.expect_sqrt_le` and `sign_square`
   (`expect_abs_signed_sum`).
6. F5: `|t| ≤ max(t, 0) + max(−t, 0)`, so
   `URad(sym A) ≤ 2 URad(A ∪ {0})`, the second half by
   `RademacherSet.expect_sign_flip`. With `A = φ ∘ V` and `φ(0) = 0`,
   `A ∪ {0} = φ ∘ (V ∪ {0})`, and `RademacherContract.urad_contract`
   gives `≤ ρ URad(V ∪ {0}) ≤ ρ URad(sym V)`.
7. F6: F5 with `φᵢ(t) = |clamp(−1, 1, t)|^q`, which is `q`-Lipschitz on
   all of `R` and agrees with `|t|^q` on `[−1, 1]`, applied to
   `V − a`; then F4 with `−a`.
8. F7: `|⟨σ, v + w⟩| ≤ |⟨σ, v⟩| + |⟨σ, w⟩|`, suprema add, expectation is
   linear (`expect_plus`).

**Lemmas in build order.** In a section over `` `{Funext} {n : nat} ``;
names checked against `naming.md` and by `git grep` at `5b0ed38c` (no
clash).

L1 `sym_set`, L2 `conv_hull`, L3 `set_sum`; L4 `sym_set_l1_hull`;
L5 F2; L6 F1; L7 F3; L8 `expect_abs_signed_sum`; L9 F4; L10 F5;
L11 F6; L12 F7.

```coq
Definition sym_set (V : (Fin n -> R) -> HProp) : (Fin n -> R) -> HProp
  := fun u => merely (V u + V (fun i => - u i))%type.
Definition conv_hull (V : (Fin n -> R) -> HProp) : (Fin n -> R) -> HProp
  := fun v => merely {m : nat & {w : Fin m -> R & {us : Fin m -> Fin n -> R &
       prod (prod (prod (forall j, 0 ≤ w j) (sum_fin m w = 1)) (forall j, V (us j)))
         (v = fun i => sum_fin m (fun j => w j * us j i))}}}.
Definition set_sum (V W : (Fin n -> R) -> HProp) : (Fin n -> R) -> HProp
  := fun u => merely {v : Fin n -> R & {w : Fin n -> R &
       prod (prod (V v) (W w)) (u = fun i => v i + w i)}}.
Lemma sym_set_l1_hull (B : R) (V : (Fin n -> R) -> HProp) (u : Fin n -> R)
  : sym_set (l1_hull B V) u <-> l1_hull B V u.
Theorem urad_sym_l1_hull (V : (Fin n -> R) -> HProp) (h0 : merely {u : Fin n -> R & V u})
  (r : R) (hr : IsURad (sym_set V) r)
  : IsURad (l1_hull 1 V) r.
Theorem urad_sym_conv (V : (Fin n -> R) -> HProp) (h0 : merely {u : Fin n -> R & V u})
  (r r' : R) (hr : IsURad (sym_set V) r) (hr' : IsURad (sym_set (conv_hull V)) r')
  : r' = r.
Theorem urad_sym_scale (V : (Fin n -> R) -> HProp) (h0 : merely {u : Fin n -> R & V u})
  (c : R) (r : R) (hr : IsURad (sym_set V) r)
  : IsURad (sym_set (image_set (fun u i => c * u i) V)) (Rabs c * r).
Lemma expect_abs_signed_sum (a : Fin n -> R)
  : expect (sign_space n) (fun s => Rabs (signed_sum s a))
    ≤ sqrt (sum_fin n (fun i => a i * a i)).
Theorem urad_sym_shift (V : (Fin n -> R) -> HProp) (a : Fin n -> R) (r r' : R)
  (hr : IsURad (sym_set V) r) (hr' : IsURad (sym_set (image_set (fun u i => u i + a i) V)) r')
  : r' ≤ r + sqrt (sum_fin n (fun i => a i * a i)).
Theorem urad_sym_contract (V : (Fin n -> R) -> HProp) (M : R)
  (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : Fin n -> R & V u})
  (phi : Fin n -> R -> R) (rho : R) (hrho : 0 ≤ rho) (hphi0 : forall i, phi i 0 = 0)
  (hphi : forall i y z, Rabs (phi i y - phi i z) ≤ rho * Rabs (y - z))
  (r r' : R) (hr : IsURad (sym_set V) r)
  (hr' : IsURad (sym_set (image_set (fun u i => phi i (u i)) V)) r')
  : r' ≤ 2 * rho * r.
Theorem urad_sym_loss (V : (Fin n -> R) -> HProp) (h0 : merely {u : Fin n -> R & V u})
  (a : Fin n -> R) (q : nat) (hq : 0 < INR q)
  (hb : forall u, V u -> forall i, Rabs (u i - a i) ≤ 1)
  (r r' : R) (hr : IsURad (sym_set V) r)
  (hr' : IsURad (sym_set (image_set (fun u i => pow (Rabs (u i - a i)) q) V)) r')
  : r' ≤ 2 * INR q * (r + sqrt (sum_fin n (fun i => a i * a i))).
Theorem urad_sym_set_sum (V W : (Fin n -> R) -> HProp) (r s t : R)
  (hr : IsURad (sym_set V) r) (hs : IsURad (sym_set W) s)
  (ht : IsURad (sym_set (set_sum V W)) t)
  : t ≤ r + s.
```

Tests by hand. F4 at `n = 1`, `V = {0}`, `a = (1)`: `URad(sym{1}) =
E |σ| = 1 = 0 + √1`, so F4 is tight there. F6 at `n = 1`, `V = {0}`,
`a = (1)`, `q = 1`: the loss set is `{1}`, complexity `1 ≤ 2 (0 + 1)`.
F3 at `c = −2`, `V = {(1)}`: `sym(cV) = {±2}`, complexity `2 = |−2| · 1`.

**Already in Quince** (confirmed at `5b0ed38c`).

- `Learning/RademacherSet.v`: `IsURad`, `corr_set`, `urad_le_of`,
  `urad_ge_of`, `urad_exists`, `urad_mono`, `urad_unique`,
  `urad_nonneg`, `expect_sign_flip`, `expect_signed_sum`,
  `rsign_mult_le_abs`.
- `Learning/RademacherSetOps.v`: `image_set`, `is_lub_same`,
  `urad_neg`, `urad_shift`, `urad_scale` (`0 < c` only), `l1_hull`,
  `urad_l1_hull` (`≤ 2B URad V`, needs `0 ∈ V`; F2 is the sharper
  statement for `sym_set V`).
- `Learning/RademacherContract.v`: `urad_contract` (no absolute value,
  factor `ρ`).
- `Learning/RademacherLinear.v`: `sign_square`, `expect_sqrt_le`.
- `Learning/SignAverage.v`: `signed_sum`, `rsign`, `sign_space`.
- `DeepLearning/NetworkRademacher.v`: `add_zero` is `V ∪ {0}`; it is in
  a higher layer, so F5 in `Learning/` needs its own union (or the
  definition moved down).
- `Reals/Derived.v`: `Rle_lt_dec`; `Reals/AbsTriangle.v`: `Rabs_triang`.
- Lacking: L1–L12. Nothing in Quince states a convex hull of a set of
  vectors or a Minkowski sum of sets; row (a1b)'s hint, being drafted
  in another tranche, may also name a convex hull, and the two should
  share one definition.

**Obstacles.**

- Normalisation. Quince's `URad` has no `2/n` and no absolute value;
  Bartlett and Mendelson's `R̂_n` has both. State the unnormalised forms
  and give the normalised constants in the headers, as the (a) rows do.
- `R_n` is an expectation over the sample; the theorems hold for each
  sample, which is what Quince's sets express. No row averages over
  samples.
- F5 needs the intermediate complexities to exist: `V` bounded and
  inhabited, as in `urad_contract`.
- F6 for real `q ≥ 1` needs `|t|^q` through `RealPower.power` and its
  Lipschitz bound on `[0, 1]`; the whole-`q` form avoids it.
- No step is classical; `Rle_lt_dec` decides `c`'s sign.

**Split.**

- (a1cx1) L1–L7: the symmetric set, both hulls, the scale; Theorem 12
  (2), (3), p. 469; proof p. 470. One session, in
  `Learning/RademacherAbs.v`.
- (a1cx2) L8–L12: the shift, the absolute contraction, the loss
  class, sums; Theorem 12 (4)–(7), p. 469; proofs p. 470. One session,
  in `Learning/RademacherAbsOps.v`.

**Faults in the source.**

- Theorem 12 (5), p. 469, misses a factor `2`. With `R̂_n`'s `2/n`
  (Definition 2, p. 464), the proof's last step (p. 470) gives
  `(2/n)(Σ h(xᵢ)²)^{1/2} ≤ 2‖h‖∞/√n`, not `‖h‖∞/√n`. Counterexample:
  `n = 1`, `F = {0}`, `h ≡ 1`: `R̂₁(F + h) = E|2σ₁| = 2` while
  `R̂₁(F) + ‖h‖∞/√1 = 1`. Corrected: `R_n(F + h) ≤ R_n(F) + 2‖h‖∞/√n`.
  Checked by hand against the rendered pp. 464, 469, 470.
- Theorem 12 (6), p. 469, rests on (5), so its proof gives
  `2q (R_n(F) + 2‖h‖∞/√n)`. The printed bound was not refuted (the
  example above is tight for it at `q = 1`), but its proof does not
  give it.
- Proof of (6), p. 470: `φ(x) = |x|^q` is called Lipschitz with constant
  `q`; that holds on `[−1, 1]` only, for `q > 1`. Part (4) needs `φ` on
  all of `R`, so `φ` must be truncated (`|clamp(−1, 1, x)|^q`), which
  agrees with `|x|^q` on the range that `‖f − h‖∞ ≤ 1` allows. Checked
  by hand.

**Checked against.** Bartlett and Mendelson, pp. 464, 469, 470
(rendered); the statements typechecked at `f34319d0`.

**Checked against.** Bartlett and Mendelson, JMLR 3 (2002), pp. 464, 469–470
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Implicit bias

**2026-11-05 (S21-4):** `DeepLearning/LogisticDescent`, `LogisticResidual`,
`ResidualBound`'s section 4 and `ImplicitBias.gd_direction` no longer exist:
the logistic results are instances in `DeepLearning/LogisticTail`. The
"Landed" notes below keep the names those files had.

**Statements.** Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
implicit bias of gradient descent on separable data", *JMLR* 19 (2018)
(arXiv 1710.10345v7):

- Assumptions 1–2, p. 2: the data are linearly separable; the loss is
  positive, differentiable, monotonically decreasing to `0`, with a
  `β`-smooth risk.
- Lemma 1, p. 3 (text): the risk tends to `0`, every margin
  `wᵀ xₙ` tends to `∞`, and the gradients are square-summable.
- Theorem 3, p. 4 (rendered): for any separable dataset, any
  `β`-smooth decreasing loss with an exponential tail (Definition 2
  and Assumption 3, p. 3), any step `η < 2 β⁻¹ σ_max⁻²(X)` and any
  start, `w(t) = ŵ log t + ρ(t)` with `ŵ` the hard-margin SVM solution
  and `‖ρ(t)‖ = O(log log t)`, so `w(t)/‖w(t)‖` tends to `ŵ/‖ŵ‖`; for
  almost every dataset `ρ` is bounded.
- Theorem 9, p. 15 (rendered): Theorem 3's bounded-residual case, for
  almost every separable dataset. Its proof tracks
  `r(t) = w(t) - ŵ log t - w̃`, with `w̃` solving eq. 19 on the support
  set `S`, `η exp(-xₙᵀ w̃) = αₙ`, and `αₙ` the SVM's dual variables;
  Lemma 12 (cited there) gives, for almost every dataset, unique `α`,
  at most `d` support vectors and `αₙ ≠ 0` on `S`. The logistic loss
  is the case used here.

**Route.**

1. The logistic loss `ln (1 + e^{-u})`: positive, derivative
   `-logistic(-u)`, tail `≤ e^{-u}` for `u ≥ 0`. It satisfies
   Assumption 3 with `a = c = 1`.
2. The risk over `Fin N` with labels folded into the points, its
   gradient and its smoothness constant `Σ ‖xᵢ‖² / 4` (`ℓ'' ≤ 1/4`).
   Section 14's gradient descent with step `1/L` is the iteration.
3. Lemma 1: the descent lemma telescopes to square-summable gradients
   (`gd_grad_sum`); separability makes every gradient a strict
   descent direction for `w*` (`emp_grad_descent_dir`), so the
   gradients tend to `0` only as all margins grow, which gives the loss
   to `0` and the margins to `∞`.
4. The maximum-margin separator: the minimum-norm point of the closed
   convex set `{w : wᵀ xᵢ ≥ 1 ∀ i}`, by section 12's nearest point
   (`max_margin_exists`), unique by strict convexity of the norm.
5. Theorem 9 with genericity made explicit: assume the support set
   `S`, positive multipliers `α` with `ŵ = Σ_{i∈S} αᵢ xᵢ`, and `w̃` with
   `/L · exp(-w̃ᵀ xᵢ) = αᵢ` on `S`. The proof bounds
   `‖r(t)‖²` for `r(t) = w(t) - ŵ ln t - w̃` by showing its increments
   are summable (the paper's Lemma 10, p. 17).
6. Direction: a bounded residual and `‖w(t)‖ ≥ ‖ŵ‖ ln t - C` give
   `gd_direction` by dividing through; the general Theorem 3, with an
   `O(log log t)` residual, gives the same limit and is part (c).

**Lemmas in build order.**

```coq
(* proposed shapes; logistic from row (a) *)
Definition logistic_loss (u : R) : R := ln (1 + exp (- u)).
Lemma logistic_loss_pos (u : R) : 0 < logistic_loss u.
Lemma logistic_loss_deriv (u : R) : derivable_pt_lim logistic_loss u (- logistic (- u)).
Lemma logistic_loss_tail (u : R) (hu : 0 ≤ u) : logistic_loss u ≤ exp (- u).

(* in a section over `{Funext} {d N : nat} (X : Fin N -> fvec d), X i = yᵢ xᵢ *)
Definition emp_loss (w : fvec (R := R) d) : R
  := sum_fin N (fun i => logistic_loss (dot w (X i))).
Definition emp_grad (w : fvec (R := R) d) : fvec (R := R) d
  := fun j => sum_fin N (fun i => - logistic (- dot w (X i)) * X i j).
Definition data_sq : R := sum_fin N (fun i => dot (X i) (X i)).

Lemma emp_loss_gradient (w : fvec (R := R) d) : HasGradientAt emp_loss w (emp_grad w).
Lemma emp_loss_smooth : IsSmoothVec (data_sq / 4) emp_loss emp_grad.

Definition IsSeparable : Type := {ws : fvec (R := R) d & forall i, 0 < dot ws (X i)}.
Lemma emp_grad_descent_dir (sep : IsSeparable) (w : fvec (R := R) d)
  : dot sep.1 (emp_grad w) < 0.

(* from here, `{ExcludedMiddle} on each declaration that uses it *)
Theorem gd_grad_sum (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d) (T : nat)
  : sum_range (fun t => dot (emp_grad (gd_iter L emp_grad w0 t)) (emp_grad (gd_iter L emp_grad w0 t))) T
    ≤ 2 * L * emp_loss w0.
Theorem gd_loss_to_zero (sep : IsSeparable) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t, (T <= t)%nat -> emp_loss (gd_iter L emp_grad w0 t) < eps}.
Theorem gd_margins_diverge (sep : IsSeparable) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (M : R)
  : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (gd_iter L emp_grad w0 t) (X i)}.

Definition IsMaxMargin (wh : fvec (R := R) d) : Type
  := (forall i, 1 ≤ dot wh (X i))
     * (forall w, (forall i, 1 ≤ dot w (X i)) -> dot wh wh ≤ dot w w).
Theorem max_margin_exists `{HasTrChoice 0 nat} (sep : IsSeparable)
  : {wh : fvec (R := R) d & IsMaxMargin wh}.
Lemma max_margin_unique (wh wh' : fvec (R := R) d) : IsMaxMargin wh -> IsMaxMargin wh' -> wh = wh'.

Theorem gd_residual_bounded (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d)
  (wh : fvec (R := R) d) (hwh : IsMaxMargin wh) (S : Fin N -> Bool) (alpha : Fin N -> R)
  (hS : forall i, (S i = true -> dot wh (X i) = 1) * (S i = false -> 1 < dot wh (X i)))
  (hKKT : wh = fun j => sum_fin N (fun i => (if S i then alpha i else 0) * X i j))
  (hpos : forall i, S i = true -> 0 < alpha i)
  (wt : fvec (R := R) d) (hwt : forall i, S i = true -> / L * exp (- dot wt (X i)) = alpha i)
  : merely {C : R & forall t : nat, (1 <= t)%nat ->
      norm sqrt (gd_iter L emp_grad w0 t - (scalar (ln (INR t)) wh + wt)) ≤ C}.

Theorem gd_direction (i0 : Fin N) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (wh : fvec (R := R) d) (hwh : IsMaxMargin wh) (C : R)
  (hC : forall t : nat, (1 <= t)%nat -> norm sqrt (gd_iter L emp_grad w0 t - scalar (ln (INR t)) wh) ≤ C)
  (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t, (T <= t)%nat ->
      norm sqrt (scalar (/ norm sqrt (gd_iter L emp_grad w0 t)) (gd_iter L emp_grad w0 t)
            - scalar (/ norm sqrt wh) wh) < eps}.
```

**Already in Quince.**

- `Optimization/GradientDescent.gd_step` (step `1/L`), `gd_iter`,
  `gd_decrease`, `gd_iter_decrease`; `Optimization/Smooth.IsSmoothVec`
  and `descent_lemma` (section 14's gradient descent (a)).
- `Topology/NearestExists.nearest_point` (section 12's Hilbert spaces
  (b)), which needs `ExcludedMiddle` and `HasTrChoice 0 nat`, and
  `Topology/Hilbert.ishilbert_dot` for `R`ᵈ as a Hilbert space.
- `LinearAlgebra/EuclideanNorm.norm` (taking `sqrt` as an argument:
  `norm sqrt v`), `Analysis/Ln`, `Analysis/Exp`.

**Obstacles.**

- "Almost every dataset" in Theorem 9 is a measure-zero exclusion; the
  scratch statement replaces it by its consequences (positive
  multipliers on the support set and a solution `w̃` of eq. 19), which a
  batch states as hypotheses. Proving that they hold generically is out
  of scope.
- `max_margin_exists` inherits `HasTrChoice 0 nat` from `nearest_point`;
  it disappears with that lemma's choice.
- The step is `1/L` (section 14's `gd_step`); Soudry et al. allow any
  `η < 2/β`. The scratch statements keep `1/L` so section 14's lemmas
  apply unchanged.
- `gd_direction` needs at least one data point (`i0`): with `N = 0`,
  `ŵ = 0` and the direction is undefined.
- The row's prerequisites omit section 12's Hilbert spaces (b), which
  steps 4 and 6 use.

**Split.** (a) steps 1–3, Lemma 1, in `DeepLearning/LogisticSeparable`;
(b) steps 4–6, the maximum-margin separator and Theorem 9 with
explicit genericity, in `DeepLearning/ImplicitBias`; (c) a later node
for Theorem 3's general exponential-tailed losses.

**Split again** 2026-11-01: the map splits (a) into (a1) steps 1–2
without smoothness, (a2) the smoothness constant, and (a3) Lemma 1.

**Landed (a1)** 2026-11-01: `DeepLearning/LogisticSeparable` has
`logistic_loss` with `logistic_loss_pos`, `logistic_loss_decreasing`,
`logistic_loss_tail` (for every `u`, from `ln_le_sub1`) and
`logistic_loss_deriv`; in a section over `Funext` and
`X : Fin N -> fvec d`, `emp_loss` and `emp_grad` take `dot (X i) w`
(the point first, as `Gradient.grad_dot` gives the gradient of
`dot a`), and `emp_loss_gradient` is one term:
`GradientProduct.grad_sum_fin` over `Gradient.grad_compose`, the
pointwise `emp_grad` converting with `scalar`. `IsSeparable` takes
`0 < dot (X i) ws`. `emp_grad_descent_dir` needs a point `i0`, since
with `N = 0` the gradient is `0`; `dot_emp_grad` moves `dot v` inside
the sum by `sum_fin_hom_pointwise`. `emp_loss_term_le` bounds each
point's loss by the risk, for (a3)'s margins. (a2) needs `σ`
`1/4`-Lipschitz, which no lemma states yet (`Sigmoidal` has only
`logistic_pos`, `logistic_lt_1`, `logistic_mult`), and a
Cauchy-Schwarz over `sum_fin` for `‖Σᵢ cᵢ xᵢ‖² ≤ (Σᵢ cᵢ²)(Σᵢ ‖xᵢ‖²)`.

**Landed (a2)** 2026-11-01: `DeepLearning/LogisticSmooth` has
`logistic_deriv` (`σ' = σ (1 - σ)`, by `Reciprocal.derivable_pt_lim_inv`),
`logistic_deriv_bound` (`≤ 1/4`, constructive) and, under
`ExcludedMiddle`, `logistic_lipschitz` from
`DerivativeBound.abs_increment_le` and `logistic_lipschitz_sq`, its
square with no `Rabs`. The Cauchy-Schwarz is `sum_scalar_sq_le`, for
the vector `fun j => Σᵢ cᵢ * X i j`: coordinate `j` is `dot c` of the
column, and `FiniteSum.sum_fin_swap` exchanges the sums. `data_sq`
(under `Funext` only) needs no excluded middle, but on the cuts
`data_sq_nonneg` and `emp_grad_sub` do;
`emp_grad_lipschitz` and `emp_loss_smooth` (constant `data_sq / 4`)
do. The numeral `4` unfolds to `(1 + 1) * (1 + 1)` in `field_paths`
side goals; `0 < 4` closes by `pose proof Rlt_0_1; linarith`.
`Smooth.issmoothvec_mono` (added) raises the constant, and
`emp_loss_smooth_le L (hL : data_sq / 4 ≤ L)` gives the
`IsSmoothVec L` that (a3)'s `GradientDescent.gd_decrease` (which
needs `0 < L`) and `Smooth.descent_lemma` take.

**Landed (a3)** 2026-11-01: `DeepLearning/LogisticDescent` proves
Lemma 1 with no limit of the gradients: `gd_grad_small` finds one
iterate with `‖∇L‖² < η` (a search over `T`, `Derived.Rle_lt_dec`
deciding each step, and `Axioms.archimedes` for `T`), and
`gd_loss_to_zero` turns it into a risk below `ε` there by
`logistic_sum_sq_le` (constant `sep_const`, `Σᵢ 1/⟨xᵢ, w*⟩`) and
`emp_loss_le_logistic_sum`, then keeps it by
`GradientDescent.gd_iter_antitone`. The statements are
`merely {T & forall t, (T <= t)%nat -> …}` with the margin
`dot (X i) (gd_iter L (emp_grad X) w0 t)`; `gd_norm_diverges` needs a
point `i0` and bounds the squared norm. The proof's `set` names do
not fold into hypotheses produced later by lemmas (`logistic_sum_sq_le`,
`emp_loss_le_logistic_sum`): restate them with `change`. For (b),
`max_margin_exists` needs section 12's `NearestExists.nearest_point`.

**Split again** 2026-11-01: the map splits (b) into (b1) step 4, the
separator; (b2) step 6, the direction from a bounded residual; (b3)
step 5, Theorem 9's bounded residual.

**Landed (b1)** 2026-11-01: `DeepLearning/MaxMargin` has `margin_set`
(an `HProp` over `Funext`), `convex_margin_set`, `closed_margin_set`
(under `ExcludedMiddle`; the topology is `NearestExists.open_V dot`;
since the S12-16 fix, 2026-11-01, `MetricClosed.closed_forall` over the
`closed_superlevel` sets of `LinearFunctional`'s bounded `dot (X i)`) and `margin_set_inhabited`
(the separator scaled by `Σᵢ 1/⟨xᵢ, w*⟩`). `IsMaxMargin` is the
hint's shape with `dot (X i) wh`, point first; `max_margin_nearest`
turns it into `IsNearest dot margin_set 0`, by `norm_le_iff_dot`.
`max_margin_exists` and `max_margin_unique` follow, the second with no
excluded middle. `max_margin_optimal` gives `γ² ‖ŵ‖² ≤ ‖w‖²` for any
`w` with margins `≥ γ > 0`, and `max_margin_pos` gives `0 < ⟨ŵ, ŵ⟩`
from one point. The file needs `#[local] Existing Instance
isinnerproduct_dot`, as `Topology/Hilbert` does. `0 - v = - v` on
`fvec` is pointwise `Rplus_0_l` through `path_forall`.

**Landed (b2)** 2026-11-01: `DeepLearning/ImplicitBias` proves
`direction_of_bounded_residual` for any sequence `w : nat -> fvec d`
with `inner_norm dot (w t - scalar (ln (INR t)) wh) ≤ C` for
`(1 <= t)%nat` and `0 < inner_norm dot wh`, through
`norm_sub_abs_le` (reverse triangle), `unit_sub_le`
(`‖x‖ ‖x/‖x‖ - y/‖y‖‖ ≤ 2‖x - y‖`) and `unit_scalar`; `T` comes from
`Axioms.archimedes (exp K)` and `Ln.ln_increasing`. `gd_direction` is
the hint's shape without `hL` and `h0`, which it does not use; it
states `norm sqrt`, convertible with `inner_norm dot`. On `fvec`,
`rewrite inner_norm_neg` (and `inner_norm_scalar`) leave an
`IsInnerProduct (fvec d) dot` goal even with the local instance; close
it with `exact isinnerproduct_dot`. A pointwise identity closes by
`apply path_forall; intro j; change (<coordinates>); ring_paths`.
(b3), Theorem 9's bounded residual, goes in a new file; its conclusion
feeds `gd_direction`'s `hC` once `w̃` is absorbed into `C`.

**Split again** 2026-11-01: the map splits (b3) into (b3a), A.2's
assembly (eqs. 30-36), and (b3b), Lemma 11's eq. 27 for the logistic
loss (Appendix A.5, pp. 20-25, five pages of asymptotics).

**Landed (b3a)** 2026-11-01: `DeepLearning/ResidualBound` takes eq. 27
as a hypothesis in summable form, `hin : forall t,
dot (r (S t) - r t) (r t) ≤ f t` with `hf : forall T, sum_range f T ≤ F`,
and needs no genericity: `ŵ` enters only through `IsMaxMargin` and `w̃`
is arbitrary. `gd_residual X L w0 wh wt t` is
`w(t+1) - (ŵ ln (t+1) + w̃)`, shifted so `ln` is at `t + 1 ≥ 1`.
`residual_sq_le` telescopes eq. 30 for any sequence; eq. 31 is
`gd_residual_inc_le`, from `HarmonicSeries.ln_succ_step` and
`ln_succ_lower` and `⟨ŵ, ∇L⟩ ≤ 0` (`dot_wh_grad_nonpos`); eq. 34 is
`gd_residual_inc_sum`, from `gd_grad_sum` at `S T` with
`sum_range_shift` and `InverseSquares.inverse_squares_summable` through
`AbsoluteSeries.sum_range_le_lim`. `gd_residual_bounded` has the
hint's conclusion shape (a `{C & …}`, not `merely`), and
`gd_direction_of_inner` feeds `gd_direction`. For (b3b): Lemma 11's
bound holds only for `t > t₁`, so take `f t` to be the inner product
itself below `t₁`; the exponent `min(θ, 1 + 1.5μ₊, 1 + 0.5μ₋)` needs
partial sums of `t^(-ν)`, `ν > 1` real, bounded, which no lemma in
`Analysis` states yet (`InverseSquares` has only `ν = 2`). For the
logistic loss `-ℓ'(u) = σ(-u) ≤ e^(-u)` and
`σ(-u) ≥ e^(-u) (1 - e^(-u))`, so eqs. 39-40 hold with `μ₋ = 1` and
any `μ₊`.

**Landed (b3b)** 2026-11-01: `DeepLearning/LogisticResidual` proves
Theorem 9 for the logistic loss without A.5's tail analysis or the
projection `P₁`: with `ŵ = Σᵢ βᵢ xᵢ` (`hKKT`, `βᵢ = kkt_mult i`) and
`aᵢ = exp(-⟨xᵢ, w̃⟩) = L αᵢ` on `S`, eq. 41 is a sum over the points
(`gd_inner_sum`), and `exp(-uᵢ) = aᵢ τ^(-⟨xᵢ, ŵ⟩) e^(-zᵢ)`
(`gd_margin_split`). A support point's term is at most `(a + a³)/τ²`
once `τ ≥ 2a`, by the sign of `z` (`support_pos_le` clears
denominators to `t²z² + t + 1 + z ≥ 0`; `support_neg_le` uses
`e^y ≥ 1 + y` and `(y - a)² ≥ 0`); another point's is at most
`a τ^(-m)` since `z e^(-z) ≤ 1` (`nonsupport_term_le`), summable by the
new `Analysis/PSeries.p_series_le`. The time `t₁` with `τ ≥ 2 Σᵢ aᵢ`
comes from `Axioms.archimedes`, so the conclusions are `merely`; the
start is handled by `residual_sq_le_from`, which adds the squares
before `t₁`. The support set is named `supp`: a section variable `S`
shadows the successor. HoTT has no `destruct … eqn:`; use
`recall (supp i) as b eqn:si. rewrite si. destruct b.` (c), Theorem 3
for general exponential tails, remains.

**Split again** 2026-11-01: the map splits (c) into (c1), Lemma 1 for
any loss under Assumption 2; (c2), Theorem 9 for losses whose `-ℓ'`
has a tight exponential tail (Definition 2, Assumption 3), the
genericity still as hypotheses; (c3), Theorem 3 for every separable
dataset, Appendix C's `O(log log t)` residual (pp. 26-43, Theorem 13
and Lemmas 14-15), a far target.

**Landed (c1)** 2026-11-01: `DeepLearning/LossRisk` has
`loss_risk X l` and `loss_grad X dl`, with the logistic risk and
gradient the case `l = logistic_loss`, `dl = fun u => - logistic (- u)`
by `idpath` (`loss_risk_logistic`, `loss_grad_logistic`);
`loss_risk_smooth` gives `IsSmoothVec L` for `L ≥ β data_sq X` when
`dl` is `β`-Lipschitz in the form
`Rabs (dl u - dl v) ≤ beta * Rabs (u - v)`. Assumption 2's
`lim sup ℓ' < 0` is the hypothesis `hsup : merely {u0 & {d0 &
((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}}`, and
`slope_below` extends it to every `(-∞, M]` by
`ExtremeValue.continuity_ab_min` (`Analysis/Continuity`'s
`continuity_pt_of_lipschitz` gives the continuity). `DeepLearning/LossDescent` proves Lemma 1 with
section hypotheses `hd`, `hpos`, `hneg`, `hlim` (`ℓ → 0` as
`merely {M & l M < eps}`) and `hlip`, `hsup`; `ℓ` antitone comes from
`MeanValue.increment_le_of_deriv`. For (c2): `ResidualBound` and
`LogisticResidual` are stated over `emp_grad X`; the general proof
needs them over `loss_grad X dl`, where `emp_grad X` is the case above
by conversion but not by unification (`?dl (dot (X i) w)` is not a
pattern), so pass `dl` explicitly. `gd_residual_inc_le` uses only
`⟨ŵ, ∇L⟩ ≤ 0`, which holds for any `dl ≤ 0`. Definition 2 with
`a = c = 1` (the paper's normalisation, p. 3) gives
`-ℓ'(u) ≤ (1 + e^(-μ₊u)) e^(-u)` above `u₊` and
`≥ (1 - e^(-μ₋u)) e^(-u)` above `u₋`, in place of
`LogisticResidual.logistic_neg_exp`.

**Split again** 2026-11-01: the map splits (c2) into (c2a), Theorem
9's assembly over `loss_grad X dl`, and (c2b), the tight-tail bounds
on each point's term and Theorem 9 itself.

**Landed (c2a)** 2026-11-01: `DeepLearning/ResidualBound` now states
sections 2-3 for any `dl` with `hdl : forall u, dl u ≤ 0`:
`loss_residual X dl L w0 wh wt`, `loss_residual_step`,
`loss_residual_inc_le`, `loss_residual_inc_sum` (for any `f` with
`IsSmoothVec L f (loss_grad X dl)` and `f ≥ 0`, e.g. `loss_risk X l`
through `LossRisk.loss_risk_smooth`), `loss_residual_bounded`,
`loss_direction_of_bounded` (straight from
`direction_of_bounded_residual`), `loss_direction_of_inner`,
`loss_margin_split` and `loss_inner_sum` (eq. 41 for
`ŵ = fvec_rec N X β`, by `DotProduct.dot_fvec_rec_l`; terms
`- / L * dl uᵢ * zᵢ + - c * (βᵢ * zᵢ)`).
`gd_residual` is `loss_residual X (fun u => - logistic (- u))`, and
the logistic lemmas, with `LogisticResidual`'s `gd_margin_split`
and `gd_inner_sum`, are instances; `- - σ` is not
convertible with `σ`, so `gd_inner_sum` rewrites `loss_inner_sum`, then
`change (loss_grad X (fun u => - logistic (- u))) with (emp_grad X)`
before `ring_paths`. For (c2b), with `g = -ℓ'`, `q = e^(-u) =
(a/τ) e^(-z)` on `S` and the tails of eqs. 39-40 (p. 21) as
hypotheses over `u ≥ u₊`, `u ≥ u₋`: a support point with `z ≥ 0` has
`u ≥ ln τ - ln a ≥ u₊` for `τ ≥ a e^(u₊)`, and its term is at most
`a/τ²` (the bound of `support_pos_le` with `1/τ` for `1/(τ + aE)`)
plus `a^(1+μ₊) τ^(-1-μ₊)`; with `z = -y < 0`, take `M` with
`e^(-μ₋M) ≤ 1/2` and `δ` from `LossRisk.slope_below M`: if `u ≤ M`
the term is `≤ 0` once `τ ≥ a/δ`; else, with `p = e^(-μ₋u) ≤ 1/2`,
the term is at most `y q (p - y/(1+y))`, which is `≤ 0` unless
`y < 2p < 1`, and then at most `2 e a K² τ^(-1-2μ₋)`; another point's
term is `≤ 0` for `z ≤ 0` and at most `2 a τ^(-m)` for `z > 0` once
`τ ≥ a e^(max(u₊,0))`. All are summable by `PSeries.p_series_le`.

**Landed (c2b)** 2026-11-01: `DeepLearning/TailResidual`, with its scalar
bounds in `TailBounds` since 2026-11-05, follows that plan. The tails are section hypotheses `htp : forall u, up < u ->
- dl u ≤ (1 + exp (- (mup * u))) * exp (- u)` and `htm` likewise, with
`a = c = 1`; the thresholds are `exp (Rabs up + ln aᵢ) < τ` and
`aᵢ ≤ δ τ`, with `δ` from `slope_below` at `M = Rabs um + / mum`
(then `u > M` gives `e^(-μ₋u) ≤ e^(-1) ≤ 1/2`), and `t₁` from
`Axioms.archimedes` of their sum. The real-number lemmas take
`u = z + ln τ - ln a` additively, so no `ln` of a product is needed
(`Analysis/Ln` has none); `exp_margin` turns it into
`e^(-u) = (a/τ) e^(-z)`. `LogisticResidual.exp_support_pos_le` is the
`a E / τ` bound both files use. `rewrite exp_Ropp` rewrites the first
`exp (- _)` it finds, so name its argument, e.g. `exp_Ropp (ln t)`.

**Split again** 2026-11-01: the map splits (c3) into (c3a), Lemma 15
and Theorem 13's closing step (C.2, eqs. 69 and 73-76; C.6); (c3b),
Lemma 16, the iterated-log series (C.3, p. 29); (c3c), the recursive
decomposition of eqs. 59-67 with the max-margin predictors `ŵ_m` of
the projected zero-coefficient support vectors, `P̄_m` through the
pseudo-inverse (eq. 61), and `w̃_m`, `w̌_{k,m}` (C.4-C.5, Lemmas
17-18, pp. 38-42); (c3d), Lemma 14 (C.3, pp. 30-38) and Theorem 13
(eq. 62, p. 27). (c3c) and (c3d) are far targets: no `Analysis` or
`LinearAlgebra` file has the Moore-Penrose pseudo-inverse or ranks of
`fvec` matrices, and Lemma 14 is nine pages of case analysis over
`τ(t) = Σ_{m≥2} ŵ_m log∘ᵐ t + Σ w̌_{k,m}/∏ log∘ʳ t`.

**Landed (c3a)** 2026-11-01: `Analysis/DiscreteGronwall` proves Lemma
15 as `discrete_gronwall phi h z C`, `φ(T)² ≤ e^C (φ(0)² + C + Σ z)`,
for any real `φ`: the step `hφ ≤ h(1 + φ²)` needs only `h ≥ 0`
(`gronwall_step`), and the paper's product `∏ (1 + h)` is replaced by
`e^{Σ h}` inside the induction (`gronwall_exp`), so no `prod_range`
lemma is needed. `ResidualSequence.residual_sq_le_kappa` is C.2's closing
step with `φ = ‖r‖`, `h = 2κ₁`, `z = ‖r(t+1) - r(t)‖² + 2κ₂`;
`κ₁, κ₂ ≥ 0` are hypotheses (the paper's `κ ∈ L1`, so a caller passes
`|κ|`). `sum_range_mult_l c f n` reads `c * sum_range f n = …`, so
rewrite it right to left. For (c3b): Lemma 16 (p. 29) is proved by the
integral test; `PSeries.p_series_le` already does the case `M = 0`
by telescoping, and the same telescoping with `F(t) = (log∘ᵏ t)^(1-ν)`
needs `log∘ᵏ` and its derivative bound, not integrals.

**Landed (c3b)** 2026-11-01: Lemma 16 without integrals.
`Analysis/IteratedLog` has `iter_ln k x = nat_iter k ln x`,
`iter_ln_prod k x = ∏_{r<k} ln∘ʳ x` and the tower `iter_exp j`; from
`x ≥ exp∘ᴹ(1)` every level `r ≤ M` is `≥ 1` (`iter_ln_threshold`), and
then `ln∘ᵏ(x+1) - ln∘ᵏ(x) ≥ 1/∏_{r<k} ln∘ʳ(x+1)` for `k ≤ M + 1`
(`iter_ln_step_lower`, by `ln b - ln a ≥ (b - a)/b`).
`IteratedLogSeries.iter_ln_series_le` telescopes `(ln∘ᵏ x)^(-ε)` with
`s^(-ε) - y^(-ε) ≥ ε y^(-ε) (ln y - ln s)`, which needs no sign of `s`
or `y` since `Rpower s e = exp (e * ln s)`. `IteratedLogTerm` states
Lemma 16 with `ν` from `0` (`ν₀` on `t`), `m₀` the first index with
`ν ≠ 1` and `L` factors after it, summed along `a + 1, a + 2, …` from
`a ≥ exp∘^(m₀+L)(1)`; the case `L = 0` needs its own branch, as
`ln G > 0` is not available there. For (c3d): Lemma 14's `κ`'s are
sums of such terms, so `iter_log_series` and
`ResidualSequence.residual_sq_le_kappa` are its two ends.

**Split again** 2026-11-01: the map splits (c3c) into (c3c1), Lemma
17 (C.4, pp. 38-40); (c3c2), Lemma 18 (C.5, pp. 41-42); (c3c3), the
recursion of eqs. 59-61 and the solutions of eqs. 63-67 (C.1, pp.
26-27). Lemma 17 needs no pseudo-inverse: its span condition is the
paper's "`zᵀ X = 0 ⇒ w̃ᵀ z = 0`".

**Landed (c3c1)** 2026-11-01: `DeepLearning/ExpSystem` states the
span condition as `InDataSpan X w` (since the S11-16 fix, `span X w`,
with `OrthogonalProjection.span_of_perp` and `perp_of_span` for the
orthogonality form) and proves uniqueness
(`exp_comb_unique`) by pairing the difference of two solutions with
`w₁ - w₂`: each term `βₙ (e^(-aₙ) - e^(-bₙ))(aₙ - bₙ)` is `≤ 0`.
`ExpSystemExists.lemma17` gets existence by minimising
`ExpPotential.exp_pot = Σ βₙ e^(-zₙ) + αₙ zₙ` over the span: `span_quad_lower`
(`Σ zₙ² ≥ c ⟨w, w⟩` on the span, from the compact unit sphere of the
span) and `exp_term_lower` bound the sublevel set, `compact_span_ball`
with `Topology/CompactMin.compact_attains_min` gives the minimum, and
`LineDerivative.line_deriv` with `Rolle.deriv_local_min` along the
gradient makes it vanish. `MetricClosed`'s closed level sets,
`closed_forall`, `closed_imp` and `closed_and`, with `CompactMin`'s
`continuous_of_gradient`, together make any set cut out by
`dot` conditions compact once bounded (`heine_borel_euclid`). For
(c3c2): Lemma 18's system is linear, so the same route works with the
potential `½ ⟨w, A w⟩ - ⟨b, w⟩` on the range of `Q_k`.

**Landed (c3c2)** 2026-11-01: `DeepLearning/QuadSystem` takes the
normal equations instead of the potential: with rows `√βₙ xₙ`,
`LeastSquares.least_squares_exists` solves `Σ βₙ ⟨xₙ, x⟩ xₙ = Σ αₙ xₙ`,
and `orth_proj` of `x` onto the points keeps every `⟨xₙ, x⟩` while
landing in the span (`quad_system`). `lemma18` takes `Q` as a map
with `⟨Q u, v⟩ = ⟨u, Q v⟩` and `Q ∘ Q = Q`, never as a matrix: every
step goes through `dot`, so no linearity of `Q` over sums is needed,
and `eq_of_dot_all` turns equal products into equal vectors. For
(c3c3): the projections `P_m`, `P̄_m`, `Q_k` must be built as such
maps, and eq. 116's rank condition proved for them, before eq. 112 is
summed from the blocks.

**Split again** 2026-11-01: the map splits (c3c3) into (c3c3a), the
projections and blocks (eqs. 61, 113-116); (c3c3b), the recursion of
eqs. 59-60; (c3c3c), the solutions of eqs. 63-67.

**Landed (c3c3a)** 2026-11-01: `DeepLearning/BlockProjection` takes an
index set as `T : Fin N -> Bool` and the points outside it as `0`
(`mask`), so `orth_proj (mask X T)` projects onto the span of
`{xₙ : n ∈ T}` with no reindexing, and `cproj X T x = x - Π_T x` is
`P̄_T`. Every law goes through `dot` and `eq_of_dot_all`, and
`cproj_unique` (`x - p` in the span, `p` orthogonal to it) proves the
rest. Eq. 61 as printed multiplies `P̄_{m-1}` by the projection onto
the span of the raw points `X_{S_m}`; the two need not commute, so the
product need not be a projection. `cproj_step` proves the form eq. 114
uses: `P̄_{T∪S} = P̄_T (I - Π)`, with `Π` onto the span of the
projected points `P̄_T xₙ`. `bproj T T' = P̄_T - P̄_{T'}` is `Q_k`;
`block_lemma18` is `QuadSystem.lemma18` with the rank condition
discharged for the points of any `D` with `T' ⊆ T ∪ D`, and
`block_constraints` is eq. 113. `destruct (b) eqn:e` does not parse
here; split a `Bool` with `bool_cases`. For (c3c3b): `MaxMargin` takes
every point as a constraint, but eq. 59 constrains only `n ∈ S̄_{m-1}`,
and a masked `0` would break `⟨w, 0⟩ ≥ 1`. So either `margin_set`
takes a mask, or the points of `S̄_{m-1}` are reindexed by `Fin k`.
Before stating `ŵ_m`, check whether the projected points
`P̄_{m-1} xₙ`, `n ∈ S̄_{m-1}`, are separable: the paper uses this
without saying so. `S_m` asks for some dual solution with `αₙ > 0`,
which is an `HProp` once truncated, so it becomes a `Bool` only under
`ExcludedMiddle`, as `max_margin_exists` already assumes.

**Split again** 2026-11-01: the map splits (c3c3b) into (c3c3b1), the
KKT multipliers; (c3c3b2), one stage of eq. 60; and (c3c3b3), the
recursion and `M`. `MaxMargin` had no dual solutions, and eq. 60's
`S_m` quantifies over them.

**Landed (c3c3b1)** 2026-11-01: `DeepLearning/MaxMarginKKT.max_margin_kkt`
gives `α ≥ 0`, zero off `{i : ⟨xᵢ, ŵ⟩ = 1}`, with
`ŵ = fvec_rec N X α`. `max_margin_first_order` takes the
explicit step `s = 1/(1 + Σ slack_step + ‖v‖²/(-G))`, with no limit
argument. `Optimization/ConeFarkas.cone_alternative` is Farkas's lemma
for cones, obtained from `Farkas.fm_alternative` by induction on
`in_cone`. The rows live in Quince's `Hierarchy.List`, not HoTT's, so
use `ListLength.equiv_inlist_app` and `ListPairs.for_all_app_split`.
In a statement over `R`, `*` between two `Type`s inside `{_ & _}`
parses as the ring's `*` unless the statement is closed with `%type`
or written with `prod`. `o` is HoTT's composition, so it cannot name a
hypothesis.

For (c3c3b2), separability of the projected `S̄_m` points
(`x̄ = P̄_{m-1} x`):
- For `n ∈ S̄_m`, the program "maximise `αₙ` over the dual solutions"
  has value `0`. Its LP dual (`LPDuality.strong_duality`, or
  `cone_alternative` with `b = ŵ` and an extra row) gives `v` with
  `⟨v, ŵ⟩ = 0`, `⟨v, x̄ₖ⟩ ≥ 0` on `S_m⁼` and `⟨v, x̄ₙ⟩ ≥ 1`.
- `ŵ = Σ αₖ x̄ₖ` with every `αₖ > 0` on `S_m` then forces `⟨v, x̄ₖ⟩ = 0`
  on `S_m`.
- Summing over `n` gives `V`. Then `P̄_m V = P̄_{m-1} V`, since
  `P̄_{m-1} V` is orthogonal to the `x̄ₖ`, `k ∈ S_m`
  (`BlockProjection.cproj_step`). So
  `⟨P̄_m xₙ, P̄_m V⟩ = ⟨x̄ₙ, V⟩ ≥ 1`.

The dual solution positive on all of `S_m` is the average of one
solution for each `k ∈ S_m`.

**Landed (c3c3b2)** 2026-11-01: `DeepLearning/MaxMarginDual` and
`MaxMarginStage`, for points `X : Fin N -> fvec d`, all constrained.
`dual_pos_alternative` decides `S_m` by Farkas's lemma (on the cuts under
`ExcludedMiddle`, through the order of `R`):
`cone_alternative` on the support points other than `n` and `-ŵ`
(`alt_gen : Fin N.+1 -> _`, using `Fin N.+1 = Fin N + Unit`), target
`-xₙ`; the solution branch gives `(α⁰ + eₙ + β)/(1 + s)`, with no case
on `s`. `s_bar_separable` gives `V` with `cproj X s_supp V = V`,
`⟨ŵ, V⟩ = 0` and `⟨P̄ xₙ, V⟩ ≥ 1` on `S̄`. `dual_pos_all` averages over
`Fin N` with weight `1/(1 + Σ 1)`, so `N = 0` needs no case.

In a `Definition` over `R`, `{_ & _ * _}` needs `%type`, and a
`Proof`-built family is easier to use through `(pick i).1` with
`change` than through `set`.

**Landed (c3c3b3)** 2026-11-01: a stage keeps its points as indices
`ι : Fin K -> Fin N` with the spanned set `T`, its points
`MaxMarginStep.stage_pts X ι T k = P̄_T x_{ι k}`. The members of `S̄`
are listed by `Combinatorics/FinSubsetEnum.sub_enum` over
`Fin (sub_count K _)`, and `S` is lifted to `Fin N` with `fin_any`
(`lift_supp`). `next_pts` rests on `orth_proj_same_perp`: two families
with the same orthogonal complement project alike. `MaxMarginStages`
iterates the step (`mm_stage`, a Σ-type state, since the hierarchy
standard allows no new records) under `ExcludedMiddle` and
`HasTrChoice 0 nat`, and `stop_stage` gives the least `M ≤ N` with no
points, by `Combinatorics/BoundedSearch.minimal_n`. Stage `m` holds
`S̄_m`, and its separator is `ŵ_{m+1}`. Avoid `cbn` on a goal with
`_ + _` over `nat`: it unfolds to `nat_iter`; use `change`.

For (c3c3c), `S_m` of stage `m - 1` is `s_supp` over its `Fin K`;
list it with `sub_enum` to apply Lemma 17 (c3c1, points as `Fin N` with
`α > 0`), with `α` from `MaxMarginStage.dual_pos_all`. The blocks of
(c3c3a) take `T = st_T (mm_stage (m-1))` and `T' = st_T (mm_stage m)`.

**Split again** 2026-11-01: the map splits (c3c3c) into (c3c3c1), one
stage of eqs. 63-64 for any positive weights; (c3c3c2), `w̃_m` over all
stages with the weights of eq. 63; (c3c3c3), `w̌_{k,m}` and eq. 67.

**Landed (c3c3c1)** 2026-11-01: `DeepLearning/StageTilde` works in
`MaxMarginStep`'s context (`idx`, `T`, `ŵ`, `hwh`), so `P̄_{m-1}` is
`cproj X T`, `P̄_m` is `cproj X next_T` and `S_m` is `s_supp` of the
stage points. `TildeCond w` is eq. 64, and `tilde_cond_of_span`,
`tilde_span_of` make it equivalent to `span (mask Y S) w`;
`lift_supp_of`, `lift_supp_witness` move between `S` over `Fin K` and
`lift_supp` over `Fin N`. `tilde_comb β w` is eq. 63's left side with
the raw `⟨x_{ι k}, w⟩`; on `TildeCond` it is `exp_comb (mask Y S) β w`
(`tilde_comb_exp_comb`). `stage_tilde` (under `ExcludedMiddle`) and
`stage_tilde_unique` take any `β > 0`. For (c3c3c2): stage `m - 1` is
`mm_stage (m-1)`, and its `β` is `η exp(-Σ_{l<m} ⟨x_{ι k}, w̃_l⟩)`, so
the recursion carries the running sum `Σ_{l<m} w̃_l` in its state; the
stages' `StageState` is a Σ-type, so `stage_tilde`'s arguments come
from its projections (`st_idx`, `st_T`, `st_wh`, and `s.2.2.2.2` for
`hwh`).

**Landed (c3c3c2)** 2026-11-01: `DeepLearning/StageTildes` takes
`η > 0` and the separable data. `tilde_acc m` is `Σ_{l<m} w̃_l` and
`w_tilde m` is stage `m`'s vector (the paper's `w̃_{m+1}`), at the
weights `stage_weights s a = η exp(-⟨x_{ι k}, a⟩)`. `w_tilde_eq63`
states eq. 63 with `tilde_acc m.+1` in the exponent over
`supp_pts s`, the mask `tilde_comb` uses; `w_tilde_cond` is eq. 64,
in `StageTilde.TildeCond`. A stage without points has `w̃ = 0`
(`tilde_step_empty`), so `w_tilde_total = tilde_acc N` equals the sum
up to `stop_stage`'s `M` (`w_tilde_total_stop`). For (c3c3c3), eq. 65's
`exp(-w̃ᵀxₙ)` is `exp(-⟨xₙ, w_tilde_total⟩)`, and the blocks take
`T = st_T (mm_stage (m-1))`. The definitions rest on the opaque
`stage_tilde`, so use the theorems, not unfolding.

**Split again** 2026-11-01: (c3c3c3) becomes (c3c3c3a), the blocks of
the stages; (c3c3c3b), `w̌_{k,m}` by back-substitution; (c3c3c3c),
eq. 67. Appendix C.5 (p. 41) solves eq. 112 block by block, keeping on
the right of `Q_k`'s equation only the term of `S_k`; but for
`n ∈ S_l`, `l > k`, `Q_k xₙ` need not be `0`, so the projected system
is block-triangular (`DeepLearning/StageBlocks`'s header).

**Landed (c3c3c3a)** 2026-11-01: `DeepLearning/StageBlocks`. Stage
`j`'s block `stage_block j` is the paper's `Q_{j+1}`, its support
`stage_supp j` the paper's `S_{j+1}`, and `T_{j+1} = T_j ∪ S_{j+1}`
(`stage_T_succ`, by destructing the state: `mm_stage j.+1` does not
reduce). `blocks_upto m v` is `Σ_{j<m} Q_j v`, and `blocks_decomp` is
eq. 114. For (c3c3c3b), at stage `m` (the paper's `m + 1`) with
`r = Σ_{n ∈ S_{m+1}} βₙ (xₙ - P̄_{T_m} xₙ)`: solve block `j = m - 1`
first, then each `j` with `r - Σ_{j<l<m} quad_comb (mask X (stage_supp
l)) β w̌_l`, by `stage_block_lemma18`; `stage_block_supp` kills the
blocks `l < j`, and `blocks_decomp` with `cproj_stage_block` shows a
vector with every `Q_j` part and its `P̄_{T_m}` part zero is zero.
Uniqueness runs the same order with `stage_block_unique`. Rewriting
with `cproj_minus` needs its vectors given: unification also matches
`cproj T u` itself, which unfolds to `u - orth_proj _ u`.

**Landed (c3c3c3b)** 2026-11-01: `DeepLearning/StageChecks`. At
stage `m`, `check_sum m w` is `Σ_{j<m} quad_comb (mask X (stage_supp
j)) β (w j)` with `w : nat -> fvec d`, and `check_rhs m` is `P_{T_m}
(Σ_{n ∈ S_{m+1}} βₙ xₙ)`. `check_exists` (any `r` with `cproj X (T_m)
r = 0`, any `β > 0`) inducts on `m`: Lemma 18 for the top block, then
`r - A_{m-1} w_{m-1}` lies in the span of `T_{m-1}`, since `P̄_{T_{m-1}}
= Q_{m-1} + P̄_{T_m}`; the new `w` is `w` updated at `m - 1` by `dec`.
`check_unique` applies `Q_{m-1}` (`stage_block_of_cproj` kills
`check_sum (m-1)`, by `cproj_check_sum`). `w_check m` takes `β =
tilde_beta`, `exp(-⟨xₙ, w_tilde_total⟩)`. For (c3c3c3c): eq. 67 needs
`⟨xₙ, w̃⟩ = Σ_{l ≤ m} ⟨xₙ, w̃_l⟩` on `S_{m+1}`, from `w_tilde_cond`
(the later `w̃_l` lie in the range of `P̄_{T_l}`, which kills `xₙ`) and
`w_tilde_total_stop`. `cproj_plus` and `cproj_vzero` live in
`StageChecks`, not `BlockProjection`.

**Landed (c3c3c3c)** 2026-11-01: `DeepLearning/StageDecomp`.
`w_hat_eq67` compares both sides by `eq_of_dot_all`, so the reindexing
is of real sums: `sum_hit` moves `Σ_{k : Fin K} [S k] g (ι k)` to
`Σ_{n : Fin N} [hit n] g n` for an injective `ι` by `sum_fin_single`
twice and `sum_fin_swap`; `hit` is `lift_supp`'s body, so
`stage_supp m` converts to it. `stage_idx_inj` destructs the state
(`step_idx_inj`) and uses `sub_enum_inj`. `dot_tilde_total` uses
`w_tilde_total_stop`; a nonempty stage `m` has `m < M` by
`stage_K_after` and `lift_supp_witness`. `ring_paths` treats `st_idx X
s k` and `s.2.1 k` as different atoms: `unfold st_idx` first.

**Split again** 2026-11-01: the map splits (c3d) into (c3d1), the
discrete calculus of `log∘ᵏ` behind eq. 82 and the `τ` bound before
eq. 69; (c3d2), the reciprocal products of `h_m` (eqs. 81, 84-85) and
`ψ_m` (eqs. 91-92); (c3d3), Lemma 14 itself (eqs. 86-93 and the cases
of pp. 34-38); (c3d4), Theorem 13's assembly (eqs. 62, 68-76) through
`ResidualSequence.residual_bounded_kappa`. The paper states eq. 82, eq. 85
and the `τ` bound without proof.

**Landed (c3d1)** 2026-11-01: `Analysis/IteratedLogStep`, and
`IteratedLogError` since 2026-11-04 (S5-23). Every lemma
takes `hx : forall r, (r <= M)%nat -> 1 ≤ iter_ln r x`, which
`IteratedLog.iter_ln_threshold` gives from `iter_exp M ≤ x`, and
`k ≤ M + 1`. `iter_ln_step_abs` is eq. 82's scalar part for
`ŵ_m log∘ᵐ t`: `q̇`'s first term `ŵ_m / (t ∏_{r=1}^{m-1} log∘ʳ t)` is
`ŵ_m / iter_ln_prod m t` (the product starts at `ln∘⁰ t = t`), with
error `step_const m / t²`. `iter_ln_step_le_ln` is stated at `2 + i`.
For (c3d2): `ḣ_m` appears only in the first term of eq. 87, so take
`ḣ_m(t) := h_m(t+1) - h_m(t)` exactly; eq. 82's error is then only
that of the `ŵ_m log∘ᵐ t` terms, and (c3d2) needs only eq. 85's bound
on `h_m(t+1) - h_m(t)`, which `iter_ln_prod_step`'s argument (each
level grows by at most `1/∏_{r<k} ln∘ʳ x`) adapts to products from
`r = k ≥ 1`.

**Landed (c3d2a)** 2026-11-01: `Analysis/IteratedLogRecip`, and
`IteratedLogRecipStep` since 2026-11-04 (S5-23). The
product `∏_{r=k}^{m-1} log∘ʳ t` of eq. 81 is `iter_ln_seg k (m - k) t`
(factors `ln∘ᵏ⁺ʲ`, `j < n`); `iter_ln_prod_seg` joins it to
`iter_ln_prod k`. `iter_ln_seg_recip_abs` is eq. 85's scalar bound,
stated at `n + 1` factors as `(n+1)/(iter_ln_prod (k + S n) x ·
ln∘ᵏ⁺ⁿ x)`, and `iter_ln_seg_bound_series` bounds its partial sums
along `a + t + 1` by `(n+1)/ln∘ᵏ⁺ⁿ a`. The proof uses
`1 - A/B ≤ ln B - ln A`, not the telescoping of `iter_ln_prod_step`,
and needs no `k ≥ 1`. For (c3d2b), `ψ_m` (eq. 91): each term's product
`∏_{r=k}^{l-1}`, `k ≤ m - 1 < l`, has `ln∘ᵐ⁻¹ t` as a factor, so
`iter_ln_seg_recip_le_factor` bounds the exponent by
`M maxₙ ‖xₙ‖ C_h / log∘ᵐ⁻¹ t` in absolute value. That gives eq. 92's
lower bound, but the upper bound `ψ_m ≤ 1` needs the exponent's sign,
which the paper does not justify on p. 33; check whether eq. 90 needs
it before stating it, and otherwise prove `ψ_m ≤ exp(C/log∘ᵐ⁻¹ t)`.

**Landed (c3d2b)** 2026-11-01: `DeepLearning/StageH`. `h_stage m` is
the paper's `h_{m+1}`; the bounds are proved for `h_comb` over any
vectors and specialised. Eq. 85's majorant is
`C'_h / (iter_ln_prod (S m) t · ln∘ᵐ t)`, summable by
`IteratedLogRecipStep.iter_ln_level_series`. `psi_stage Ms m i t` takes the
number of stages `Ms` as a parameter (the paper's `l ≤ M`); only the
two-sided `exp(∓C/ln∘ᵐ t)` is proved, not `ψ_m ≤ 1`. For (c3d3): eq. 90
multiplies by `ψ_m`, which is positive; check, on pp. 34-38, every
later use of eq. 92 against the two-sided bound.

**Landed (c3d3a)** 2026-11-01: `DeepLearning/StageGamma`; the map
splits (c3d3) into (c3d3a), the scalar core, and (c3d3b), Lemma 14's
assembly. Pp. 34-38 (rendered) use `ψ_m ≤ 1` in eq. 94 and in eq. 97
and case 1(b). Eq. 94 needs only a bound `G` on its nonnegative factor
(`eq94_term_le`). Eq. 97 needs `ψ_m ≤ 1` itself: with only
`ψ_m ≤ 1 + C/log∘ᵐ⁻¹ t` its step (4) fails, since `C₀t^{-μ₊/2}` falls
faster than `C/log∘ᵐ⁻¹ t`. `exp_shift_mul_le` replaces the four cases
of `Γ_{m,n}`: `(a e^{-x} - 1) x ≤ 2ε²` for `a = γₙψ_m ≥ 1/4`,
`a ≤ 1 + ε` when `x = xₙᵀr ≥ 0`, `a ≥ 1 - ε` when `-3 ≤ x ≤ 0`.
`gamma_psi_eps` gives `ε = 3(δ + c)` from `|γₙ - 1| ≤ δ` and
`psi_stage_bounds`' `c`, and `level_sq_series` sums
`(C/ln∘ᴷ)²/∏_{r≤K} ln∘ʳ`. For (c3d3b): bound `δ` by
`exp(-μ (w(t)ᵀxₙ))`. When `x ≥ 0`, `wᵀxₙ ≥ qᵀxₙ`; when `-3 ≤ x`,
`wᵀxₙ ≥ qᵀxₙ - 3`. For `n ∈ S_m`, `qᵀxₙ ≥ Σ_{l≤m} log∘ˡ t - C`, so
`δ = O(t^{-μ})`. `a ≥ 1/4` follows from `γₙ, ψ_m ≥ 1/2` for large `t`,
as on p. 37. `δ²/t` is summable by Analysis/PSeries.

**Landed (c3d3b1)** 2026-11-01: `DeepLearning/StagePoint`; the map
splits (c3d3b) into (c3d3b1), one point's term, and (c3d3b2), Lemma
14's assembly. For `n ∈ S_m` (Quince stage `m - 1`), `stage_point_le`
takes reals tied by hypotheses: `e^{-u} = Kψ e^{-s} e^{-z}`,
`z = xₙᵀr(t)`, `u = xₙᵀw(t)`, `K = e^{-xₙᵀw̃}/∏_{r<m} ln∘ʳ t`. It
bounds `g z - K(1 - s) z` by `K(4s² + 3ε²)`, `ε = 3(δ + c)`.
Below the tail threshold `M` it needs `-ℓ' ≥ δ ≥ (3/2)K`, the
`tail_support_low` route; the paper uses `w(t)ᵀxₙ → ∞` there.
`plus_point_le` is eq. 88's `g z ≤ 2e^{-v}`, with `v = xₙᵀq(t) ≥ 0`.
For (c3d3b2): sum eq. 41's form of `⟨r(t+1) - r(t), r(t)⟩` over the
stages. On `S_m`, use eq. 67 (`StageDecomp.w_hat_eq67`) to split
`ŵ_mᵀr` into the points' `-K(1 - s)z`. Then sum the bounds with
`StageGamma.level_sq_series` and Lemma 16. Eq. 82's `q` step is
`IteratedLogError.iter_ln_step_abs`; eq. 85's is `StageH.h_stage_step`.

**Landed (c3d3b2a)** 2026-11-01: `DeepLearning/StageResidual`; the map
splits (c3d3b2) into (c3d3b2a), Lemma 14's frame, (c3d3b2b), the
margins of the stages at the data, and (c3d3b2c), Lemma 14. Quince
stage `m` carries `ŵ_m ln∘ᵐ⁺¹ τ` and `/iter_ln_prod (S m) τ`.
`stage_res t = w t - q_stage (INR t)` with `w = gd_iter L (loss_grad X
dl) w0`; `stage_res_inner_le` needs the levels `r ≤ Ms` at least `1` at
`INR t`, and leaves `grad_part t = ⟨-∇L(w t)/L - q_lin (INR t),
r t⟩`. `kappa1_series` sums `κ₁` along `a + INR (S t)`, as
`StageH.h_stage_step_series` does, so (c3d4) runs Lemma 15 on
`t ↦ stage_res (T₀ + S t)` with `a = INR T₀`. For (c3d3b2c): expand
`grad_part` by `LossRisk.dot_loss_grad` into `Σᵢ -ℓ'(xᵢᵀw) xᵢᵀr / L`
and `q_lin` by eq. 67 (`StageDecomp.w_hat_eq67`), which needs
`η = 1/L` in `w̃`; then per point (c3d3b1) with `u = xᵢᵀw(t)`,
`z = xᵢᵀr(t)`, `u - z = xᵢᵀq(t)`, whose value on `S_m` is (c3d3b2b)'s.

**Landed (c3d3b2b)** 2026-11-01: `DeepLearning/StageMargins`. A data
point `i` is listed at stage `m` (`Alive m i`, a `k` with `st_idx k =
i`) or leaves there (`Leaves m i b`: `stage_supp m i` for `b = true`,
`stage_plus m i` for `false`). `wh_orth` comes from eq. 63 at `η = 1`;
`dot_point_wh` turns a data margin into the stage point's.
`leave_exists` takes the stopping stage `M` with `st_K = 0`
(`MaxMarginStages.stop_stage`); `leave_unique` uses
`StageDecomp.stage_idx_inj`. For (c3d3b2c): `⟨xₙ, w̌_{k,l}⟩ = 0` on
`S_m` for `m < k` should follow from `StageChecks.w_check_cond` as
`wh_orth` does from eq. 63; rewrite `Σᵢ` over the data as
`Σ_{m<M} Σᵢ [Leaves m i b]` by `leave_exists` and `leave_unique`.

**Checked against.** Soudry et al., arXiv 1710.10345v7, Assumptions
1–2 (p. 2, text), Lemma 1, Definition 2 and Assumption 3 (p. 3, text),
Theorem 3 and eq. 4 (p. 4, rendered), Theorem 9 with eq. 19 and Lemma 12's
genericity (p. 15, rendered), Lemma 10 (p. 17, text), A.1-A.2 with
eqs. 21-36 (pp. 16-18, rendered), A.5's opening with eqs. 39-42
(pp. 20-21, rendered), Appendix C's opening, eqs. 59-67 and Theorem 13
(pp. 26-28, text; pp. 26-28 rendered), C.2 with Lemmas 14-16 (pp. 28-29, rendered), eqs. 79-87 and 90-93 (pp. 31, 33, rendered), eqs. 88-100 (pp. 32-38, rendered), C.3's proof of
Lemma 16 (p. 30, rendered), C.4-C.5 with Lemmas 17-18 (pp. 38-42,
rendered), C.6
(pp. 42-43, rendered); the statements
typechecked at `05b6a89`.

## Implicit bias (c1b)

This continues "Implicit bias", after its "(c1)" material. The row is
ready: it needs only (c1)'s present files.

**Statements.** Soudry et al., arXiv 1710.10345v7, footnote 2, p. 3:
the exponential loss has no global smoothness parameter `β`, but with
`η < 1/L(w(0))` the iterates "maintain bounded local smoothness"; the
footnote gives no proof. Lemma 1, p. 3, is the conclusion it serves:
`L(w(t)) → 0`, `‖w(t)‖ → ∞`, `w(t)ᵀxₙ → ∞`. The paper writes `L` for
the risk `Σₙ ℓ(w ᵀ xₙ)` (eq. 1, p. 2, as cited by `LossRisk`'s header; p. 2 not reread here) and the step as eq. (2), p. 3.

As printed, the footnote is false without a scale on the data (see
Faults). The forms here assume a bound in terms of `D = Σₙ ‖xₙ‖²`
(Quince's `data_sq`), and use the step `1/K` of
`GradientDescent.gd_step`:

- F1. Exponential loss `ℓ(u) = e^{−u}`, `ℓ'(u) = −e^{−u}`.
- F2 (one step). If `0 < K` and `D L(w) ≤ K`, then
  `L(w − ∇L(w)/K) ≤ L(w) − ‖∇L(w)‖²/(4K)`.
- F3 (telescoped). If `D L(w(0)) ≤ K`, the risk never increases and
  `Σ_{t<T} ‖∇L(w(t))‖² + 4K L(w(T)) ≤ 4K L(w(0))`.
- F4 (Lemma 1 (1), (3)). On separable data, `L(w(t)) → 0` and every
  margin `w(t)ᵀxₙ → ∞`.

`D L(w(0)) ≤ K` is `η D L(w(0)) ≤ 1`: the footnote's condition when
`D ≤ 1`, with `≤` for `<`. `max ‖xₙ‖²` in place of `D` also works
(the proof uses only `Σ eₙ ‖xₙ‖² ≤ L max ‖xₙ‖²` and `‖∇L‖ ≤ L √D`); `D` is
used because Quince has it.

**Route.**

1. Write `eₙ = e^{−⟨xₙ, w⟩}`, `g = ∇L(w) = −Σ eₙ xₙ`, `bₙ = ⟨g, xₙ⟩`.
   After the step, `eₙ` becomes `eₙ e^{bₙ/K}`.
2. `‖g‖ ≤ Σ eₙ ‖xₙ‖ ≤ L √D` (Cauchy–Schwarz), so
   `|bₙ/K| ≤ ‖g‖ ‖xₙ‖/K ≤ L D/K ≤ 1`.
3. `Analysis/ExpBernsteinBound.exp_bernstein_bound` at `|z| ≤ 1` gives
   `e^z ≤ 1 + z + (3/4) z²`.
4. Sum: `Σ eₙ bₙ = −‖g‖²`, and
   `Σ eₙ bₙ² ≤ ‖g‖² Σ eₙ ‖xₙ‖² ≤ ‖g‖² L D`. So
   `L⁺ ≤ L − ‖g‖²/K + (3/4) ‖g‖² L D/K² ≤ L − ‖g‖²/(4K)`: F2.
5. F2 keeps `L` from growing, so `D L(w(t)) ≤ K` for every `t`
   (induction), and the decreases telescope: F3. This replaces
   `GradientDescent.gd_grad_sum`, with `4K` for `2L`.
6. F4: run `LossDescent`'s arguments with F3 in place of
   `gd_grad_sum` and F2 in place of `gd_iter_antitone`. The slope bound
   `slope_below` is immediate for `e^{−u}`: `−ℓ' ≥ e^{−M}` on `(−∞, M]`.

**Lemmas in build order.** L1 `exp_loss`, `exp_loss_deriv`; L2
derivative; L3 F2; L4 antitone; L5 F3; L6, L7 F4. In a section over
`` `{Funext} {d N : nat} (X : Fin N -> fvec d) ``, then
`(K : R) (hK : 0 < K) (w0 : fvec d) (h0 : data_sq X * loss_risk X
exp_loss w0 ≤ K)`; L6 and L7 bind `` `{ExcludedMiddle} `` themselves, as in
`LossDescent`.

```coq
Definition exp_loss (u : R) : R := exp (- u).
Definition exp_loss_deriv (u : R) : R := - exp (- u).
Example exp_loss_0 : exp_loss 0 = exp (- 0) := idpath.

Lemma exp_loss_has_deriv (u : R) : derivable_pt_lim exp_loss u (exp_loss_deriv u).
Lemma exp_step_decrease (K : R) (hK : 0 < K) (w : fvec (R := R) d)
  (hw : data_sq X * loss_risk X exp_loss w ≤ K)
  : loss_risk X exp_loss (gd_step K (loss_grad X exp_loss_deriv) w)
    ≤ loss_risk X exp_loss w
      - / K / 4 * dot (loss_grad X exp_loss_deriv w) (loss_grad X exp_loss_deriv w).

(* with Local Notation wt t := (gd_iter K (loss_grad X exp_loss_deriv) w0 t) *)
Lemma exp_gd_antitone (t : nat)
  : loss_risk X exp_loss (wt t.+1) ≤ loss_risk X exp_loss (wt t).
Theorem exp_gd_grad_sum (T : nat)
  : sum_range (fun t => dot (loss_grad X exp_loss_deriv (wt t))
                            (loss_grad X exp_loss_deriv (wt t))) T
    + 4 * K * loss_risk X exp_loss (wt T) ≤ 4 * K * loss_risk X exp_loss w0.
Theorem exp_gd_risk_to_zero (sep : IsSeparable X) (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t, (T <= t)%nat -> loss_risk X exp_loss (wt t) < eps}.
Theorem exp_gd_margins_diverge (sep : IsSeparable X) (M : R)
  : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (X i) (wt t)}.
```

Tests. F2 was tested numerically (floating point, not exact): 2,000
random separable data sets in `R²` with `‖xₙ‖ ≤ 1`, 2 to 6 points,
random `w(0)`, `η = 0.99/L(w(0))`, 100 steps each; the risk never
increased. Step 4's arithmetic was checked by hand: `1 − (3/4) η L D ≥
1/4` when `η L D ≤ 1`.

**Already in Quince** (confirmed at `5b0ed38c`).

- `DeepLearning/LossRisk.v`: `loss_risk`, `loss_grad`,
  `loss_risk_gradient`, `dot_loss_grad`; `slope_below` (not needed for
  `e^{−u}`).
- `DeepLearning/LossDescent.v`: `sep_const`, `loss_antitone`,
  `loss_risk_term_le`, `slope_sq_le`, `loss_gd_grad_small`,
  `loss_gd_risk_to_zero`, `loss_gd_margins_diverge`,
  `loss_gd_norm_diverges`. Their section assumes `hlip` (a global
  `β`) and derives `IsSmoothVec` from it (`hsm`); `loss_gd_grad_small`
  uses only `gd_grad_sum`, and by the file's header the later theorems use descent (`gd_iter_antitone`); their proofs were not read.
- `DeepLearning/LogisticSmooth.v`: `data_sq`.
- `DeepLearning/LogisticSeparable.v`: `IsSeparable`.
- `Optimization/GradientDescent.v`: `gd_step`, `gd_iter`,
  `gd_grad_sum` (the form F3 imitates).
- `Analysis/ExpBernsteinBound.v`: `exp_bernstein_bound`
  (`|z| < 3 → e^z ≤ 1 + z + (z²/2)/(1 − |z|/3)`); `Analysis/Exp.v`:
  `exp_plus`, `exp_pos`.
- `LinearAlgebra/EuclideanNorm.v`: `cauchy_schwarz`.
- Lacking: L1–L7.

**Obstacles.**

- `LossDescent`'s theorems take `hlip`. Either copy their arguments
  (lines 74–230 of the file) with F2 and F3, or, better, restate them in a
  section over two hypotheses, "the risk is antitone along the
  iterates" and "F3 for some constant", and derive both the present
  instance and this one. The second changes a present file; a session
  should decide and say so in the commit.
- F4 under `ExcludedMiddle` only because `LossDescent` uses it; the
  exponential case itself needs no classical step.
- The paper's "bounded local smoothness" is not stated here as a
  Lipschitz bound on `∇L` along the path; F2 is what Lemma 1's proof
  uses from smoothness, and is the honest form.

**Split.**

- (c1bx1) L1–L5, in `DeepLearning/ExpLossDescent.v`: footnote 2, p. 3;
  eq. (2), p. 3. One session.
- (c1bx2) L6, L7 (and `exp_gd_norm_diverges` if wanted), by the
  refactor or the copy above: Lemma 1, p. 3. One session.

**Faults in the source.** Footnote 2, p. 3: `η < 1/L(w(0))` alone does
not keep gradient descent stable on the exponential loss, because the
condition does not scale with the data. With `x₁ = (3, 0.1)`,
`x₂ = (−3, 0.1)` (separable by `(0, 1)`), `w(0) = (0.3, 0)` and
`η = 0.99/L(w(0))`: `L(w(0)) ≈ 2.866`, `η ≈ 0.345`, and one step gives
`w(1) ≈ (−1.83, 0.099)` with `L(w(1)) ≈ 238`; the run then diverges.
Checked by hand for the first step (`L(w(1)) ≥ e^{3 · 1.82} > 200`) and
in floating point. With `‖xₙ‖ ≤ 1` (or `η L(w(0)) Σ ‖xₙ‖² ≤ 1`) the
statement holds, by Route steps 1–4.

**Checked against.** Soudry et al., p. 3 (rendered), for footnote 2,
Lemma 1 and eq. (2); the statements typechecked at `f34319d0`.

**Checked against.** Soudry, Hoffer, Nacson, Gunasekar and Srebro, arXiv
1710.10345v7, p. 3 (rendered pages). Not read: Soudry, Hoffer, Nacson,
Gunasekar and Srebro, arXiv 1710.10345v7, eq. (1). The Quince declarations
named were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Attention and gradient descent

**Statements.**

- Irie, Csordás and Schmidhuber, arXiv 2202.05798v2 (ICML 2022),
  pp. 2–3, counting PDF pages, since the paper prints none.
  Definition 2.1 and Lemma 2.2, p. 2: unnormalised linear attention
  over keys `k_t`, values `v_t` and a query `q` is `Σ_t v_t k_tᵀ q`. Proposition 1, p. 3: for
  `W = Σ_t v_t ⊗ k_t`, `W q` is that attention. Corollary 1, p. 3: a
  linear layer trained by gradient descent has
  `W = W_0 + Σ_t e_t ⊗ x_t`, with `e_t = -η_t (∇_y L)_t` the scaled
  error at the output (footnote 3), so `W q = W_0 q + Σ_t e_t x_tᵀ q`,
  attention over the training inputs and errors.
- Wang, Shi and Fox, arXiv 2501.12352v3, (26)–(29), pp. 12–13. One step
  of single-example gradient descent from `M` is
  `M + β (v_t - M k_t) k_tᵀ = M (I - β k_t k_tᵀ) + β v_t k_tᵀ`; taken
  once per token from `M_{t-1}` it is the DeltaNet recurrence (29),
  which they identify with the delta rule. The gradient in (27) is that
  of `½ ‖M k_t - v_t‖²`, the factor `½` from their loss (8), p. 6.
- Sun et al., arXiv 2407.04620v4, Theorem 1, p. 10. A test-time
  training layer with model `f(x) = W x`, loss
  `ℓ(W; x_t) = ‖W θ_K x_t - θ_V x_t‖²`, batch gradient descent
  `W_t = W_{t-1} - η ∇ℓ(W_0; x_t)` with every gradient taken at `W_0`,
  `η = 1/2` and `W_0 = 0` outputs
  `z_t = W_t θ_Q x_t = Σ_{s ≤ t} (θ_V x_s)(θ_K x_s)ᵀ(θ_Q x_t)`, linear
  attention. The proof computes `∇ℓ(W_0; x_t) = -2 (θ_V x_t)(θ_K x_t)ᵀ`.

**Route.**

1. `outer_sum_attn`: entrywise, swap the two finite sums.
2. `layer_gd_attn`: induction on `T`; `matrix_apply` is additive and
   homogeneous; then step 1. The errors `δ_t` are an arbitrary
   sequence, so the identity needs no gradient. For the squared loss
   the error at step `t` is `W_t x_t - y_t`, by `sq_loss_grad`.
3. `sq_loss_grad`: `affine_grad_weights` with `b := -v` and
   `l z := ½ ⟨z, z⟩`, whose gradient is `z`; then
   `array_of_matrix_outer`, entrywise by `array_outer_fvec`.
4. `delta_rule_step`: entrywise, with `matrix_mult_identity_r`.
5. (b), `ttt_linear_attn`: at `W0 = 0` each summand of `ttt_weight` is
   `2 (0 - θ_V x_s)(θ_K x_s)ᵀ`, so the weight is
   `Σ_{s ≤ t} (θ_V x_s)(θ_K x_s)ᵀ`; then step 1. The first `t + 1`
   tokens are `s < S t`.

**Lemmas in build order.**

```coq
Section Attention.
  Context `{Funext}.

  (** Unnormalised linear attention over the first [T] tokens: [Σ_{t<T} ⟨k t, q⟩ v t]. *)
  Definition lin_attn {dk dv : nat} (k : nat -> fvec (R := R) dk) (v : nat -> fvec (R := R) dv)
    (T : nat) (q : fvec dk) : fvec dv
    := sum_range (fun t => scalar (dot (k t) q) (v t)) T.

  Definition outer {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n) : matrix m n
    := fun i j => a i * b j.

  (** The outer product as an array is Tensor/TensorArray's [array_outer]. *)
  Lemma array_of_matrix_outer {m n : nat} (a : fvec (R := R) m) (b : fvec (R := R) n)
    : array_of_matrix (outer a b) = array_outer (array_of_fvec a) (array_of_fvec b).

  (** The gradient of [½ ‖W k - v‖²] in [W] is [(W k - v) kᵀ]. *)
  Lemma sq_loss_grad {m n : nat} (W : tensor_array (R := R) (m :: n :: nil)) (k : fvec (R := R) n)
    (v : fvec (R := R) m)
    : HasArrayGradientAt
        (fun V => / 2 * dot (matrix_apply (matrix_of_array V) k - v)
                            (matrix_apply (matrix_of_array V) k - v)) W
        (array_of_matrix (outer (matrix_apply (matrix_of_array W) k - v) k)).

  (** Irie et al., Proposition 1. *)
  Theorem outer_sum_attn {dk dv : nat} (k : nat -> fvec dk) (v : nat -> fvec dv) (T : nat)
    (q : fvec dk)
    : matrix_apply (sum_range (fun t => outer (v t) (k t)) T) q = lin_attn k v T q.

  (** A linear layer [y = W x] after [T] gradient steps, the step at [t] being
      [W ← W - η_t δ_t x_tᵀ] for the loss's gradient [δ_t] in the output. *)
  Fixpoint layer_gd {m n : nat} (W0 : matrix m n) (eta : nat -> R) (delta : nat -> fvec m)
    (x : nat -> fvec n) (t : nat) : matrix m n
    := match t with
       | 0%nat => W0
       | S t => layer_gd W0 eta delta x t - scalar (eta t) (outer (delta t) (x t))
       end.

  (** Irie et al., Corollary 1. *)
  Theorem layer_gd_attn {m n : nat} (W0 : matrix m n) (eta : nat -> R) (delta : nat -> fvec m)
    (x : nat -> fvec n) (T : nat) (q : fvec n)
    : matrix_apply (layer_gd W0 eta delta x T) q
      = matrix_apply W0 q + lin_attn x (fun t => scalar (- eta t) (delta t)) T q.

  (** Sun et al., Theorem 1: the gradient of [‖W k - v‖²] is [2 (W k - v) kᵀ]; batch
      gradient descent takes every gradient at [W0]. *)
  Definition ttt_weight {d dk dv : nat} (thK : matrix dk d) (thV : matrix dv d)
    (W0 : matrix dv dk) (eta : R) (x : nat -> fvec d) (t : nat) : matrix dv dk
    := W0 - scalar eta (sum_range (fun s => scalar 2
         (outer (matrix_apply W0 (matrix_apply thK (x s)) - matrix_apply thV (x s))
                (matrix_apply thK (x s)))) t).

  Theorem ttt_linear_attn {d dk dv : nat} (thK : matrix dk d) (thQ : matrix dk d)
    (thV : matrix dv d) (x : nat -> fvec d) (t : nat)
    : matrix_apply (ttt_weight thK thV 0 (/ 2) x (S t)) (matrix_apply thQ (x t))
      = lin_attn (fun s => matrix_apply thK (x s)) (fun s => matrix_apply thV (x s)) (S t)
          (matrix_apply thQ (x t)).

  (** Wang, Shi and Fox, (26)-(29): one gradient step on [½ ‖M k - v‖²] is the delta rule. *)
  Lemma delta_rule_step {dk dv : nat} (M : matrix (R := R) dv dk) (k : fvec dk) (v : fvec dv) (beta : R)
    : M - scalar beta (outer (matrix_apply M k - v) k)
      = matrix_mult M (identity_matrix dk - scalar beta (outer k k)) + scalar beta (outer v k).
End Attention.
```

**Already in Quince.**

- `Algebra/Matrix` (`matrix`, `matrix_mult`, `identity_matrix`,
  `matrix_mult_identity_r`, and `Plus`, `Zero`, `Neg` and `Scalar` on
  `matrix m n`); `Algebra/MatrixRing` (`matrix_apply`,
  `matrix_apply_plus`, `ismodulehom_matrix_apply`).
- `Tensor/AffineLayer.affine_grad_weights`: the gradient of a loss of
  `W x + b` in `W` is `δ xᵀ`, as an array.
  `DeepLearning/FeedforwardGradient.ffnet_grad_weights` is the same for
  a network's first layer.
- `Tensor/ArrayGradient.HasArrayGradientAt`; `Tensor/TensorArray`
  (`array_outer`, `array_outer_fvec`, `array_of_matrix`,
  `matrix_of_array`, `matrix_of_array_of_matrix`, `array_of_fvec`).
- `Hierarchy/RangeSum.sum_range` sums matrices and vectors through
  their `Plus` and `Zero`.
- Nothing in `theories/` defines attention (`grep -ri attention`,
  2026-11-14).

**Obstacles.**

- `matrix` takes its scalars implicitly. A definition with no `fvec`
  argument to fix them needs `matrix (R := R)`; the scratch file failed
  without it.
- The shape `m :: n :: nil` needs `Hierarchy/List` and
  `Local Open Scope list_scope`.

**Split.** (a) is one batch, `DeepLearning/LinearAttention`: the
definitions, steps 1–4. (b) is a short batch over it, or part of the
same one.

**Landed (2026-11-20), (a).** `DeepLearning/LinearAttention` follows
steps 1–4 with these differences:

- Steps 1 and 2 go by induction on `T`, through
  `matrix_apply_mat_plus`, `_scalar`, `_neg`, `_zero` (`W ↦ W q` is
  linear in the matrix) and `matrix_apply_outer`
  (`(a bᵀ) q = ⟨b, q⟩ a`), not by swapping sums. These and `outer`
  are `LinearAlgebra/MatrixApplyLinear`'s since 2026-11-21 (S21-11).
- The real numbers' ring instances need `Univalence` in the section's
  context; without it `sum_fin_plus` finds no `IsCommutativeMonoid`.
- `sq_loss_grad` is `grad_scal (/ 2)` of `grad_sq`, then
  `affine_grad_weights` with `b := - v`, then `array_of_matrix_outer`.
- (26)–(29) are all on p. 12 of Wang, Shi and Fox; the `½` is from
  their loss (8), p. 6.

For (b), `ttt_weight` at `W0 = 0` reduces each summand by
`matrix_apply_mat_zero`; then `outer_sum_attn`.

**Landed (2026-11-20), (b).** `DeepLearning/TestTimeTraining` defines
the loss `ttt_loss` of Equation 4 and its gradient `ttt_grad`, which
`ttt_loss_grad` proves from `sq_loss_grad` and `grad_scal 2`. Batch
gradient descent `ttt_weight` is the recursion of Equation 6 (every
gradient at `W0`), not the closed sum. `ttt_weight_zero` gives the
weight as a sum of outer products, and `ttt_linear_attn` follows by
`outer_sum_attn`. `/ 2` needs `ExcludedMiddle` for the reals' inverse.

**Checked against.** Irie et al. pp. 2–3, Sun et al. p. 10, Wang, Shi
and Fox pp. 12–13 (text extracted from the PDFs); the statements
typechecked at `1d100d5`, with proofs `Admitted`.

## In-context learning

**Statements.** von Oswald et al., *Transformers Learn In-Context by
Gradient Descent*, arXiv 2212.07677v2 (ICML 2023):

- Section 2, p. 3: the linear self-attention layer, softmax omitted,
  `e_j ← e_j + Σ_h P_h V_h K_hᵀ q_{h,j}`; one head here.
- (2) and (3), p. 3: the loss `L(W) = (1/2N) Σ_i ‖W x_i - y_i‖²` and
  the step `ΔW = -η ∇L(W) = -(η/N) Σ_i (W x_i - y_i) x_iᵀ`.
- Proposition 1, p. 4: for context tokens `e_i = (x_i, y_i)`,
  `i = 1, …, N`, there are `W_K, W_Q, W_V, P` with `e_j ← (x_j, y_j) + (0, -ΔW x_j)`, which is
  `e_j + P V Kᵀ q_j`; the same holds for the test token. Keys and
  values come from the context tokens only (p. 4, "Full
  self-attention").
- Appendix A.1, p. 13: `W_K = W_Q = [[I_x, 0], [0, 0]]`,
  `W_V = [[0, 0], [W_0, -I_y]]`, `P = (η/N) I`.
- p. 4, "Reading out predictions": with the test token's `y` set to
  `-W_0 x_test`, minus its updated `y` is `(W_0 + ΔW) x_test`.

**Route.**

1. `block_apply`: entrywise, splitting the sum over `Fin (a + b)`
   (`sum_fin_split`) and evaluating `fin_app` on `fin_l` and `fin_r`.
2. With the construction, `W_K e_i = (x_i, 0)` and `W_Q z = (x_z, 0)`,
   so `⟨W_K e_i, W_Q z⟩ = ⟨x_i, x_z⟩` (`dot_app`); and
   `W_V e_i = (0, W_0 x_i - y_i)`.
3. The attention is `(0, Σ_i ⟨x_i, x_z⟩ (W_0 x_i - y_i))`, scaled by
   `η/N`; `outer_sum_attn` rewrites the sum as
   `(Σ_i (W_0 x_i - y_i) x_iᵀ) x_z`.
4. `lsa_readout`: put `y_z = -W_0 x_z` and negate.

The theorem states `ΔW` in closed form. That it is `-η` times the
gradient of `L` at `W_0` follows from `sq_loss_grad`, summed and
scaled; a corollary may say so. `N = 0` makes `η/N` a division by zero,
and the identity holds there too.

**Lemmas in build order.**

```coq
Section InContext.
  Context `{Funext}.
  (* lin_attn and outer as in Attention and gradient descent (a). *)

  (** Block matrices on [Fin (a + b)]. *)
  Definition block {a b : nat} (A : matrix (R := R) a a) (B : matrix a b) (C : matrix b a) (D : matrix b b)
    : matrix (a + b) (a + b)
    := fin_app a b (fun i => fin_app a b (A i) (B i)) (fun i => fin_app a b (C i) (D i)).

  (** A block matrix against a vector in two blocks. *)
  Lemma block_apply {a b : nat} (A : matrix (R := R) a a) (B : matrix (R := R) a b)
    (C : matrix (R := R) b a) (D : matrix (R := R) b b) (u : fvec (R := R) a)
    (v : fvec (R := R) b)
    : matrix_apply (block A B C D) (fin_app a b u v)
      = fin_app a b (matrix_apply A u + matrix_apply B v) (matrix_apply C u + matrix_apply D v).

  (** One linear self-attention layer over [N] context tokens, query [z]. *)
  Definition lsa {d : nat} (WK WQ WV P : matrix (R := R) d d) (e : nat -> fvec d) (N : nat) (z : fvec d)
    : fvec d
    := z + matrix_apply P (lin_attn (fun i => matrix_apply WK (e i))
                             (fun i => matrix_apply WV (e i)) N (matrix_apply WQ z)).

  (** von Oswald et al., Proposition 1 and Appendix A.1. *)
  Theorem lsa_gd_step {nx ny : nat} (x : nat -> fvec nx) (y : nat -> fvec ny) (N : nat)
    (W0 : matrix ny nx) (eta : R) (xz : fvec nx) (yz : fvec ny)
    : lsa (block (identity_matrix nx) 0 0 0) (block (identity_matrix nx) 0 0 0)
          (block 0 0 W0 (- identity_matrix ny))
          (scalar (eta / INR N) (identity_matrix (nx + ny)))
          (fun i => fin_app nx ny (x i) (y i)) N (fin_app nx ny xz yz)
      = fin_app nx ny xz
          (yz - matrix_apply (scalar (- (eta / INR N))
                  (sum_range (fun i => outer (matrix_apply W0 (x i) - y i) (x i)) N)) xz).

  (** Reading out at [y = -W0 x]: minus the updated [y] is [(W0 + ΔW) x]. *)
  Corollary lsa_readout {nx ny : nat} (x : nat -> fvec nx) (y : nat -> fvec ny) (N : nat)
    (W0 : matrix ny nx) (eta : R) (xz : fvec nx)
    : (fun j => - lsa (block (identity_matrix nx) 0 0 0) (block (identity_matrix nx) 0 0 0)
                     (block 0 0 W0 (- identity_matrix ny))
                     (scalar (eta / INR N) (identity_matrix (nx + ny)))
                     (fun i => fin_app nx ny (x i) (y i)) N
                     (fin_app nx ny xz (- matrix_apply W0 xz)) (fin_r nx ny j))
      = matrix_apply (W0 + scalar (- (eta / INR N))
                       (sum_range (fun i => outer (matrix_apply W0 (x i) - y i) (x i)) N)) xz.
End InContext.
```

**Already in Quince.**

- `Hierarchy/FinBlocks` (`fin_app`, `fin_l`, `fin_r`, `fin_app_l`,
  `fin_app_r`); `LinearAlgebra/BlockVector` (`sum_fin_split`,
  `dot_split`, `dot_app`, `dot_app_l`).
- Attention and gradient descent (a): `lin_attn`, `outer`,
  `outer_sum_attn`, `sq_loss_grad`.

**Obstacles.**

- `block` builds a square matrix of side `a + b` from its four blocks;
  `LinearAlgebra/BlockCorner.block_corner` covers only a `1 × 1`
  bottom-right corner with zero off-diagonal blocks.

**Split.** One batch, `DeepLearning/InContextGD`. Ahn et al.,
arXiv 2306.00297v2, Lemma 1 (p. 5), extends this to `L` layers and `L`
steps of preconditioned gradient descent, for their parameterisation
(8); its proof (their
Subsection C.1) has not been read, and it is not part of this row.

**Landed (2026-11-20).** `DeepLearning/InContextGD` follows the route
with these departures. The weights are named `icl_key` and
`icl_value`. `lsa_step` proves the step for every `P = c I`;
`lsa_gd_step` takes `c = η/N` and states `ΔW` as `icl_delta`, which is
`-η` times `icl_grad`, the gradient of `icl_loss` at `W₀`
(`icl_loss_grad`, from `sq_loss_grad` summed by
`array_grad_sum_range`). `icl_loss` is `(1/N) Σ ½ ‖·‖²`, the paper's
`(1/2N) Σ ‖·‖²` with the half inside the sum. `fin_app_plus`,
`fin_app_scalar` and `fin_app_zero` carry the vector operations
through the blocks. They, `block` and `block_apply` are
`LinearAlgebra/BlockVector`'s since 2026-11-21 (S21-12).

**Checked against.** von Oswald et al. pp. 3–4 and 13 (rendered
pages); the statements typechecked at `1d100d5`, with proofs
`Admitted`, before the batch that proved them.

## In-context learning (b)

**Statements.** Ahn, Cheng, Daneshmand and Sra, *Transformers learn to
implement preconditioned gradient descent for in-context learning*, arXiv
2306.00297v2 (NeurIPS 2023); printed pages equal the PDF's:

- Section 2, p. 3: tokens `z_i = (x_i, y_i)`, `i = 1, …, n`, and a query
  `(x_{n+1}, 0)`; the layer `Attn_{P,Q}(Z) = P Z M (Zᵀ Q Z)`, (3), with
  the mask `M` keeping keys and values from the first `n` tokens, and
  `Z_{ℓ+1} = Z_ℓ + (1/n) Attn_{P_ℓ, Q_ℓ}(Z_ℓ)`, (4).
- (8), p. 5: `P_ℓ = [[0, 0], [0, 1]]`, `Q_ℓ = -[[A_ℓ, 0], [0, 0]]`.
- Lemma 1, p. 5: the query's last entry after `ℓ` layers is
  `-⟨x_{n+1}, w_ℓ⟩`, where `w_0 = 0`,
  `w_{ℓ+1} = w_ℓ - A_ℓ ∇R(w_ℓ)` and
  `R(w) = (1/2n) Σ_i (wᵀ x_i - w⋆ᵀ x_i)²`, (9). Proof in Appendix C.1,
  pp. 33–34.

Column `j` of `P Z M (Zᵀ Q Z)` is `Σ_{i≤n} P z_i (z_iᵀ Q z_j)`. So the
layer is In-context learning (a)'s `lsa` with keys `z_i`, query `Q z_j`,
values `P z_i` and the scale `1/n`, and `ahn_layer` writes it so.
Working the product out, token `j`'s label moves by
`-(1/n) Σ_i y_i x_iᵀ A x_j = -(1/n) ⟨Aᵀ Σ_i y_i x_i, x_j⟩`. So the step
is preconditioned by `A_ℓᵀ`, and Lemma 1 as printed holds when each
`A_ℓ` is symmetric, as in Theorem 2's setting (p. 5). `ahn_forward_gd`
states the `Aᵀ` form for every token. `ahn_lemma1` is the printed form
for symmetric `A_ℓ`.

**Route.**

1. The `x` block of every token is fixed: `P z_i` is `0` there
   (`block_apply` with the zero blocks).
2. Induction on `l`, for all tokens at once: if token `i` is
   `(x_i, y_i - ⟨w, x_i⟩)`, then with `y_i = ⟨w⋆, x_i⟩` for `i < N`
   the current labels of the context are `⟨w⋆ - w, x_i⟩`. The layer
   moves token `j`'s label by
   `-(1/N) Σ_{i<N} ⟨w⋆ - w, x_i⟩ ⟨x_i, A x_j⟩ = ⟨Aᵀ ∇R(w), x_j⟩`,
   with `∇R(w) = (1/N) Σ_i ⟨w - w⋆, x_i⟩ x_i` (`ahn_grad`). So the new
   label is `y_j - ⟨w - Aᵀ ∇R(w), x_j⟩`.
3. `ahn_lemma1`: rewrite `matrix_transpose (A l)` to `A l` under `hA`
   (`path_forall` inside `ahn_gd`), take `i = N` with `y N = 0`, and read
   the last entry with `fin_app_r`.

`N = 0` makes `/ INR N` a division by zero, and the identity holds
there too: both sums are empty.

**Lemmas in build order.**

```coq
Section InContextPreconditioned.
  Context `{Funext}.

  (* From Attention and gradient descent (a) and In-context learning (a). *)
  Definition lin_attn {dk dv : nat} (k : nat -> fvec (R := R) dk) (v : nat -> fvec (R := R) dv)
    (T : nat) (q : fvec dk) : fvec dv
    := sum_range (fun t => scalar (dot (k t) q) (v t)) T.

  Definition block {a b : nat} (A : matrix (R := R) a a) (B : matrix a b) (C : matrix b a)
    (D : matrix b b) : matrix (a + b) (a + b)
    := fin_app a b (fun i => fin_app a b (A i) (B i)) (fun i => fin_app a b (C i) (D i)).

  Definition lsa {d : nat} (WK WQ WV P : matrix (R := R) d d) (e : nat -> fvec d) (N : nat)
    (z : fvec d) : fvec d
    := z + matrix_apply P (lin_attn (fun i => matrix_apply WK (e i))
                             (fun i => matrix_apply WV (e i)) N (matrix_apply WQ z)).

  Context {dx : nat}.

  (** Ahn et al.'s layer (3)-(4) with the parameters (8): [P = block 0 0 0 I₁],
      [Q = -block A 0 0 0], scaled by [1/N]; keys and values come from the first [N] tokens. *)
  Definition ahn_layer (A : matrix (R := R) dx dx) (N : nat) (e : nat -> fvec (dx + 1))
    (z : fvec (dx + 1)) : fvec (dx + 1)
    := lsa (identity_matrix (dx + 1)) (- block A 0 0 0) (block 0 0 0 (identity_matrix 1))
         (scalar (/ INR N) (identity_matrix (dx + 1))) e N z.

  (** The tokens after [l] layers; every token, the query included, is updated. *)
  Fixpoint ahn_tokens (A : nat -> matrix (R := R) dx dx) (N : nat) (e0 : nat -> fvec (dx + 1))
    (l : nat) : nat -> fvec (dx + 1)
    := match l with
       | 0%nat => e0
       | S l => fun i => ahn_layer (A l) N (ahn_tokens A N e0 l) (ahn_tokens A N e0 l i)
       end.

  (** The gradient of [R(w) = (1/2N) Σ_{i<N} (⟨w, x_i⟩ - ⟨wstar, x_i⟩)²]. *)
  Definition ahn_grad (x : nat -> fvec (R := R) dx) (N : nat) (wstar w : fvec dx) : fvec dx
    := scalar (/ INR N) (sum_range (fun i => scalar (dot w (x i) - dot wstar (x i)) (x i)) N).

  (** Ahn et al. (9): preconditioned gradient descent from [0], the step at [l]
      preconditioned by [B l]. *)
  Fixpoint ahn_gd (B : nat -> matrix (R := R) dx dx) (x : nat -> fvec dx) (N : nat)
    (wstar : fvec dx) (l : nat) : fvec dx
    := match l with
       | 0%nat => 0
       | S l => ahn_gd B x N wstar l
                - matrix_apply (B l) (ahn_grad x N wstar (ahn_gd B x N wstar l))
       end.

  (** Ahn et al., Lemma 1, with [A_lᵀ]: after [l] layers every token [(x_i, y_i)] is
      [(x_i, y_i - ⟨w_l, x_i⟩)], when the first [N] labels are [⟨wstar, x_i⟩]. *)
  Theorem ahn_forward_gd (A : nat -> matrix (R := R) dx dx) (x : nat -> fvec dx) (y : nat -> R)
    (N : nat) (wstar : fvec dx) (hy : forall i, (i < N)%nat -> y i = dot wstar (x i))
    (l i : nat)
    : ahn_tokens A N (fun j => fin_app dx 1 (x j) (fun _ => y j)) l i
      = fin_app dx 1 (x i)
          (fun _ => y i - dot (ahn_gd (fun k => matrix_transpose (A k)) x N wstar l) (x i)).
  Admitted.

  (** Ahn et al.'s statement, for symmetric [A_l]: the query [N], its label [0], reads
      [-⟨x_N, w_l⟩] in its last entry. *)
  Corollary ahn_lemma1 (A : nat -> matrix (R := R) dx dx)
    (hA : forall l, matrix_transpose (A l) = A l) (x : nat -> fvec dx) (y : nat -> R) (N : nat)
    (wstar : fvec dx) (hy : forall i, (i < N)%nat -> y i = dot wstar (x i)) (hN : y N = 0)
    (l : nat)
    : ahn_tokens A N (fun j => fin_app dx 1 (x j) (fun _ => y j)) l N (fin_r dx 1 (inr tt))
      = - dot (x N) (ahn_gd A x N wstar l).
  Admitted.
End InContextPreconditioned.
```

**Already in Quince.**

- In-context learning (a), when present: `lin_attn`, `block`,
  `block_apply`, `lsa`.
- `Algebra/MatrixTranspose` (`matrix_transpose`), `Algebra/MatrixRing`
  (`matrix_apply`, `ismodulehom_matrix_apply`);
  `Hierarchy/FinBlocks` (`fin_app`, `fin_r`, `fin_app_l`, `fin_app_r`);
  `LinearAlgebra/BlockVector` (`dot_app`, `sum_fin_split`).

**Obstacles.**

- Lemma 1 has `A_ℓ` where the layer applies `A_ℓᵀ`. The proof in C.1
  (p. 33) writes the label update as `Σ_j x_iᵀ A_k x_j y_j`, with the
  indices of `x_iᵀ A x_j` exchanged, which is where the transpose is
  lost.
- Lemma 1 defines `w_{ℓ+1}` for `ℓ = 1, …, L - 1`, leaving `w_1`
  undefined; the recursion here starts at `ℓ = 0`.
- C.1's last steps (p. 34) carry an extra factor `1/n` in
  `w_{k+1} = w_k - (1/n) A_k ∇R(w_k)` and a sign slip in the read-out;
  the lemma's statement has neither.

**Split.** One batch, in `DeepLearning/InContextGD` or beside it; needs
(a).

**Landed (2026-11-20).** `DeepLearning/InContextPrecond`, beside
`InContextGD`, follows the route. Tokens are `ahn_token x c`; one
layer is `ahn_layer_step` (the label moves by
`-(1/N) Σ_i c_i ⟨x_i, A x⟩`), from `lin_attn_values` (values
`(0, v_i)` under any keys) and `vec_sum_range_at` (a vector sum read at a
coordinate). `ahn_forward_gd` uses `dot_transpose_apply` and
`dot_sum_range`; both sum lemmas are `LinearAlgebra/VectorRangeSum`'s. `(i < N)%nat` needs
`Spaces.Nat.Core`.

**Checked against.** Ahn et al., arXiv 2306.00297v2, pp. 3–5 and 33–34,
and the LaTeX source of Lemma 1 and C.1; the transpose worked out here
from (3), (4) and (8); the statements typechecked at `25c3dc2`, with
proofs `Admitted`.

## Far targets

**Statements.**

- Du, Zhai, Póczos and Singh, "Gradient descent provably optimizes
  over-parameterized neural networks", ICLR 2019 (arXiv 1810.02054v2):
  model (1), p. 2, is `f(W, a, x) = m^{-1/2} Σ_r a_r relu(w_rᵀ x)` with only
  `W` trained on the square loss (2), update (3) and gradient (4).
  Assumption 3.1 (p. 4, text) asks the limiting Gram matrix `H^∞` to
  have least eigenvalue `λ₀ > 0`. Theorem 4.1 (p. 8, rendered): with
  `m = Ω(n⁶ / (λ₀⁴ δ³))`, `wᵣ(0)` Gaussian, `aᵣ` uniform signs and
  `η = O(λ₀ / n²)`, with probability at least `1 - δ`,
  `‖u(k) - y‖² ≤ (1 - ηλ₀/2)ᵏ ‖u(0) - y‖²`.
- Jacot, Gabriel and Hongler, "Neural tangent kernel" (arXiv
  1806.07572v4), Theorem 1 (p. 5, text): at initialisation the tangent
  kernel tends to a deterministic limit as the widths grow; Theorem 2
  (p. 6, text): it stays constant during training in that limit.

**Route.** The node is a far target; the deterministic core of Du et
al.'s proof is reachable now, the rest is not.

1. The two-layer model, its update with `1{w_rᵀ x ≥ 0}` as ReLU's
   derivative, and the Gram matrix `H(W)` as a sum of feature outer
   products (`gram_feature`), hence positive semidefinite (`gram_psd`).
2. A neuron whose weight moved less than its distance to the kink keeps
   its activation pattern (`active_stable`), the event `A_ir` of
   section 4.
3. The prediction step: neurons whose pattern does not flip give
   exactly the kernel step `-η H(W)(u - y)` (`du_pred_step_no_flip`),
   and each flipped neuron adds an error bounded by its weight change
   along `xᵢ` (`du_pred_step_flips`).
4. A kernel step with `H ≥ λ/2`, a bounded step size and a small error
   contracts the squared residual by `1 - ηλ/2`
   (`kernel_step_contract`). This abstract lemma is this hint's own
   suggestion, not a statement of the paper; its arithmetic was checked
   by hand (with `c = ηλ/4 ≤ 1/4`), not against Du et al.'s constants.
5. Iterating gives the linear rate (`du_linear_rate`).
6. Blocked: the random initialisation (Gaussian `wᵣ(0)`, the
   concentration of `H(0)` around `H^∞`, and the anti-concentration
   that few neurons are near the kink) needs Gaussian vectors in `R`ᵈ
   (section 22's normal family row) and matrix concentration, which no
   row supplies; the map row names it as a gap.
7. Blocked: Jacot et al.'s infinite-width limit needs Gaussian process
   limits; a separate far target.

**Lemmas in build order.**

```coq
(* proposed shapes; in a section over `{Funext} {d n m : nat}
   (X : Fin n -> fvec d) (y : fvec n) (a : fvec m) *)
Definition two_layer (W : matrix (R := R) m d) (x : fvec (R := R) d) : R
  := / sqrt (INR m) * sum_fin m (fun r => a r * relu (dot (W r) x)).
Definition preds (W : matrix (R := R) m d) : fvec (R := R) n := fun i => two_layer W (X i).
Definition active (W : matrix (R := R) m d) (r : Fin m) (x : fvec (R := R) d) : R
  := if dec (0 ≤ dot (W r) x) then 1 else 0.

Definition du_step (eta : R) (W : matrix (R := R) m d) : matrix (R := R) m d
  := fun r j => W r j - eta * (/ sqrt (INR m) * a r
       * sum_fin n (fun i => (preds W i - y i) * active W r (X i) * X i j)).
Fixpoint du_iter (eta : R) (W0 : matrix (R := R) m d) (k : nat) : matrix (R := R) m d
  := match k with
     | O => W0
     | S k' => du_step eta (du_iter eta W0 k')
     end.

Definition gram (W : matrix (R := R) m d) (i j : Fin n) : R
  := dot (X i) (X j) / INR m * sum_fin m (fun r => active W r (X i) * active W r (X j)).
Definition feature (W : matrix (R := R) m d) (x : fvec (R := R) d) (r : Fin m) (j : Fin d) : R
  := / sqrt (INR m) * a r * active W r x * x j.

Lemma gram_feature (ha : forall r, a r * a r = 1) (W : matrix (R := R) m d) (i j : Fin n)
  : gram W i j = sum_fin m (fun r => sum_fin d (fun l => feature W (X i) r l * feature W (X j) r l)).
Lemma gram_psd (W : matrix (R := R) m d) (v : fvec (R := R) n)
  : 0 ≤ sum_fin n (fun i => sum_fin n (fun j => v i * gram W i j * v j)).
Lemma active_stable (W W0 : matrix (R := R) m d) (r : Fin m) (x : fvec (R := R) d)
  (hx : dot x x = 1)
  (hfar : dot (fun j => W r j - W0 r j) (fun j => W r j - W0 r j) < dot (W0 r) x * dot (W0 r) x)
  : active W r x = active W0 r x.

Definition kernel_step (eta : R) (W : matrix (R := R) m d) (i : Fin n) : R
  := - eta * sum_fin n (fun j => gram W i j * (preds W j - y j)).

Theorem du_pred_step_no_flip (ha : forall r, a r * a r = 1) (eta : R) (W : matrix (R := R) m d)
  (i : Fin n) (hflip : forall r, active (du_step eta W) r (X i) = active W r (X i))
  : preds (du_step eta W) i - preds W i = kernel_step eta W i.
Theorem du_pred_step_flips (ha : forall r, a r * a r = 1) (eta : R) (W : matrix (R := R) m d)
  (i : Fin n)
  : Rabs (preds (du_step eta W) i - preds W i - kernel_step eta W i)
    ≤ / sqrt (INR m) * sum_fin m (fun r =>
        Rabs (active (du_step eta W) r (X i) - active W r (X i)) * 2
        * Rabs (dot (fun j => du_step eta W r j - W r j) (X i))).

(* this hint's own suggestion, not a statement of Du et al. *)
Theorem kernel_step_contract (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (hc : eta * lam ≤ 1)
  (Hk : Fin n -> Fin n -> R) (u u' e : fvec (R := R) n)
  (hH : forall v, lam / 2 * dot v v ≤ sum_fin n (fun i => sum_fin n (fun j => v i * Hk i j * v j)))
  (hnorm : forall v, eta * eta * sum_fin n (fun i => sum_fin n (fun j => Hk i j * v j)
                                                    * sum_fin n (fun j => Hk i j * v j))
                     ≤ eta * lam / 4 * dot v v)
  (hstep : forall i, u' i - u i = - eta * sum_fin n (fun j => Hk i j * (u j - y j)) + e i)
  (hsmall : dot e e ≤ eta * eta * lam * lam / (4 * 4 * 4 * 4) * dot (u - y) (u - y))
  : dot (u' - y) (u' - y) ≤ (1 - eta * lam / 2) * dot (u - y) (u - y).

Theorem du_linear_rate (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (W0 : matrix (R := R) m d)
  (hstep : forall k, dot (preds (du_iter eta W0 (S k)) - y) (preds (du_iter eta W0 (S k)) - y)
                     ≤ (1 - eta * lam / 2)
                       * dot (preds (du_iter eta W0 k) - y) (preds (du_iter eta W0 k) - y))
  (k : nat)
  : dot (preds (du_iter eta W0 k) - y) (preds (du_iter eta W0 k) - y)
    ≤ pow (1 - eta * lam / 2) k * dot (preds W0 - y) (preds W0 - y).
```

**Already in Quince.**

- `Optimization/GradientDescentLinearStep` (section 14's gradient
  descent (b) and (b2)) proves linear rates under the Polyak-Łojasiewicz inequality; a
  batch should check whether `du_linear_rate` is an instance of its
  iteration lemma before proving it.
- `Probability/NormalDensity` and the section 6 rows on the normal
  density (differential entropy (b)) give the one-dimensional normal
  law; concentration (a) gives Hoeffding's inequality. Neither gives
  Gaussian vectors, the least eigenvalue of `H^∞`, or matrix
  concentration.
- `LinearAlgebra/DotProduct.dot`, `Analysis/Sqrt.sqrt`.

**Obstacles.**

- Du et al.'s probability statement needs absent rows: Gaussian
  vectors in `R`ᵈ, positive-definiteness of `H^∞` (their Theorem 3.1
  needs the data to be non-parallel), and concentration of `H(0)`. The
  node should be split into the deterministic core now and the random
  part later.
- `kernel_step_contract` is not from the paper; a batch may prefer to
  follow Du et al.'s own inequality chain in section 4, which bounds
  the flip error through the event `A_ir`.
- Jacot et al.'s limit theorems (infinite width, Gaussian process
  initialisation) are beyond any row at `05b6a89` and should stay a
  far target.
- Telgarsky's notes treat the NTK in section 8 (p. 63) and gradient
  flow in section 10.2 (p. 80); those sections were not read in detail
  for this hint.
- The row named no prerequisites; the new row names the feedforward
  row and section 14's gradient descent (b). The random part's
  prerequisites (Gaussian vectors, matrix concentration) are not rows
  yet, which is a scope gap for the lead.
- `H` as a variable name clashes with `Funext`'s instance name in the
  section; the scratch file uses `Hk`.

**Split.** (a) steps 1–5, the deterministic core, in
`DeepLearning/OverparamCore`; (b) the random initialisation of Theorem
4.1, after Gaussian vectors and matrix concentration exist; (c) the
neural tangent kernel limit of Jacot et al., a far target.

**Landed (a), 2026-11-20.** The split is in the map: (a) present in
`DeepLearning/OverparamCore`, `OverparamStep` and `OverparamRate`; (b)
and the kernel limit absent. Departures from the shapes above:
- Names carry `du_`: `relu_gate` is the indicator, `du_gram W` an
  `n × n` matrix with factor `du_scale * du_scale`, which is `1/m` for
  `m > 0` (`du_scale_sq`). `gram_psd` is taken by
  `LinearAlgebra/Semidefinite`; the theorem is `du_gram_psd`, through
  `du_gram_quad` (a sum over neurons of `quad_form_gram` of the gated
  inputs `du_gated`) in place of `gram_feature`.
- `du_pred_step_flips` has no factor `2`: linearizing ReLU at `z` errs
  by `(𝕀{z' ≥ 0} - 𝕀{z ≥ 0}) z'` (`relu_linear_error`).
- `kernel_step_contract` takes `H` as a matrix with `quad_form` and
  `matrix_apply`, the step as `r' = r - η H r + e`, and
  `‖e‖² ≤ (ηλ/16)² ‖r‖²`; `du_linear_rate` assumes the three bounds at
  every step and needs no `aᵣ² = 1`.
- (b) still needs Gaussian vectors in `R`ᵈ, Lemma 3.2's
  `λ_min(H(k)) ≥ λ₀/2` near initialisation, Lemma 4.1 and Corollary
  4.1; from them, `du_gate_stable` and `du_pred_step_flips` give the
  flip error that `du_linear_rate` asks for.

**Checked against.** Du et al., arXiv 1810.02054v2, model (1)–(4)
(p. 2, text), Assumption 3.1 (p. 4, text), Theorems 3.1–3.2 (p. 5,
text), Theorem 4.1, Condition 4.1, Corollary 4.1 and Lemma 4.1 (p. 8,
rendered); Jacot et al., arXiv 1806.07572v4, Theorems 1 and 2
(pp. 5–6, text); the statements typechecked at `05b6a89`.
