# Hints: 6. Probability and statistics

Hints for the absent original nodes of section 6 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `ade90e2`; the variance-bound form of `bernstein`
against `5e55066`.

## Concentration (c): Bernstein's inequality

**Statements.** Vershynin, *High-Dimensional Probability*, 1st ed.
(Cambridge University Press, 2018), section 2.8, p. 38, read in the
author's PDF of the first edition (dated 2024-05-20):

- Theorem 2.8.4: for independent mean-zero `X₁, …, X_N` with
  `|Xᵢ| ≤ K`, and every `t ≥ 0`,
  `P(|Σ Xᵢ| ≥ t) ≤ 2 exp(-(t²/2) / (σ² + K t / 3))`, where
  `σ² = Σ E Xᵢ²`.
- Exercise 2.8.5: for mean-zero `X` with `|X| ≤ K` and `|λ| < 3 / K`,
  `E exp(λ X) ≤ exp(g(λ) E X²)` with `g(λ) = (λ²/2) / (1 - |λ| K / 3)`.
  The book's hint is the numeric inequality
  `e^z ≤ 1 + z + (z²/2) / (1 - |z|/3)` for `|z| < 3`.
- Exercise 2.8.6: the theorem follows from the exercise as Hoeffding's
  inequality follows from its lemma.

**Route.**

1. `k! ≥ 2 · 3^(k-2)` for `k ≥ 2`, by induction.
2. The numeric inequality. Write `e^z - 1 - z` as the tail
   `Σ_{k≥2} z^k / k!` of the series, bound each term by
   `|z|^k / (2 · 3^(k-2))`, and sum the geometric series in `|z| / 3`.
   This needs `exp` to be the series: known defect S5-8 makes it so,
   and defects come before nodes, so it will have landed.
3. One variable's moment generating function. Apply step 2 at
   `z = λ X(x)`, where `|z| ≤ |λ| K < 3`, and use
   `1 - |z|/3 ≥ 1 - |λ| K/3`. Taking expectations gives
   `E e^{λX} ≤ 1 + g(λ) E X²` (the linear term vanishes), and
   `1 + y ≤ e^y` finishes.
4. The sum. Independence turns the expectation of the product into the
   product of expectations, exactly as `Hoeffding.subgaussian_sum` does
   with `expectation_block_prod`; the bounds multiply to
   `exp(g(λ) σ²)`.
5. Chernoff at `λ = t / (v + K t/3)`, for any `v > 0` with `σ² ≤ v`.
   Then `1 - λK/3 = v / (v + Kt/3)`, so `λ K < 3`; since `g(λ) ≥ 0`,
   `g(λ) σ² ≤ g(λ) v`, and the exponent `-λ t + g(λ) v` simplifies to
   `-(t²/2) / (v + K t/3)`. State it for such a `v`, not only for
   `v = σ²`: section 15's sample-complexity node applies it with an
   upper bound on the variance, and `v = σ²` is the case `σ² > 0`.
6. The two-sided bound applies step 5 to `-X` and adds, as
   `subgaussian_tail_abs` does.

**Lemmas in build order.**

```coq
Lemma fact_geometric (k : nat) : 2 * pow 3 k ≤ Rfact (S (S k)).
Lemma exp_bernstein_bound (z : R) (hz : Rabs z < 3)
  : exp z ≤ 1 + z + (z * z / 2) / (1 - Rabs z / 3).

(* in a section over P : (X -> HProp) -> R, IsProbabilityMeasure P *)
Definition bernstein_g (K lam : R) : R := (lam * lam / 2) / (1 - Rabs lam * K / 3).
Theorem bernstein_mgf (f : X -> R) `{!IsMeasurableMap f} (K : R) (hK : 0 < K)
  (hf : forall x, Rabs (f x) ≤ K) (h0 : expectation P f = 0)
  (lam : R) (hl : Rabs lam * K < 3)
  : IsIntegrable (pmeasure P) (fun x => exp (lam * f x))
    * (expectation P (fun x => exp (lam * f x))
       ≤ exp (bernstein_g K lam * expectation P (fun x => f x * f x))).

(* with f : nat -> X -> R measurable, independent, |f k x| ≤ K, mean 0 *)
Definition bernstein_variance (n : nat) : R
  := sum_range (fun k => expectation P (fun x => f k x * f k x)) n.
Theorem bernstein_mgf_sum (n : nat) (lam : R) (hl : Rabs lam * K < 3)
  : IsIntegrable (pmeasure P) (fun x => exp (lam * sum_range (fun k => f k x) n))
    * (expectation P (fun x => exp (lam * sum_range (fun k => f k x) n))
       ≤ exp (bernstein_g K lam * bernstein_variance n)).
Theorem bernstein (n : nat) (v : R) (hv : 0 < v) (hs : bernstein_variance n ≤ v)
  (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => sum_range (fun k => f k x) n) t)
    ≤ exp (- (t * t / 2) / (v + K * t / 3)).
Theorem bernstein_abs (n : nat) (v : R) (hv : 0 < v) (hs : bernstein_variance n ≤ v)
  (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (fun x => sum_range (fun k => f k x) n) t)
    ≤ 2 * exp (- (t * t / 2) / (v + K * t / 3)).
```

**Already in Quince.**

- `SubGaussian.chernoff` is step 5's Markov step.
- `SubGaussian.integrable_between` and `integrable_bounded` give the
  integrability of `e^{λX}` and `X²`.
- `IndependentBlock.expectation_block_prod` and
  `Independence.independent_seq_compose` do step 4; `subgaussian_sum` is
  the model.
- `ExpSeries.exps_sum` and `exp_term` give the series, and
  `GeometricSeries.GP_infinite` its geometric sum.
- `ExpModel.exps_ineq1_le` (or `Exp.exp_upper` and the tangent line
  `exp_tangent`) gives `1 + y ≤ e^y`.
- `TaylorPoly.Rfact` is the factorial.

**Obstacles.**

- The file cannot be `Probability/Bernstein`: that name holds Bernstein
  polynomials. `Probability/BernsteinInequality` is free.
- Numerals: `k + 2` at `nat` does not parse in `hierarchy_scope` ("Could
  not find an instance for Plus nat"); write `S (S k)` or `(k + 2)%nat`
  outside the scope. Numerals above `4` are not available
  (`pitfalls.md`, Notations); `3` is.
- Like `Hoeffding`, the section takes `ExcludedMiddle`; since S6-16 was
  fixed (2026-10-21) it needs no `HasTrChoice 0 nat`.
- The measurability of `fun y => exp (lam * y)` is built where it is
  used, by `measurable_exp_scal`, not shared between an independence
  and an integrability (`pitfalls.md`, Universes).

**Split.** One batch: steps 1–2 in `Analysis/` (they are real analysis,
reusable by Bennett's inequality later) and steps 3–6 in
`Probability/BernsteinInequality`.

**Checked against.** Vershynin, 1st ed., p. 38, its text and the
rendered page; the statements typechecked at `ade90e2`.

## Concentration (b2): McDiarmid's inequality

**Statements.** Vershynin, 1st ed. (2018), section 2.9, p. 39,
Theorem 2.9.1 (stated there without proof): for independent
`X₁, …, X_N` and measurable `f` whose value changes by at most `cᵢ`
when coordinate `i` alone changes, and `t > 0`,
`P(f(X) - E f(X) ≥ t) ≤ exp(-2t² / Σ cᵢ²)`. The book's footnote 10
says the variables may take values in any set. The route is van
Handel, *Probability in High Dimension*, APC 550 lecture notes
(Princeton, version of 2016-12-21), section 3.2: Lemma 3.7 (Azuma),
Corollary 3.9 (Azuma–Hoeffding with predictable bounds `A_k ≤ Δ_k ≤
B_k`), p. 51, and Theorem 3.11 (McDiarmid), p. 52. There the bounds are
the conditional expectations of the infimum and supremum of `f` over
the `k`-th coordinate, minus `f`, and `B_k - A_k ≤ c_k`.

**Route.**

1. Freeze the past. Define the Doob martingale by an explicit
   representative instead of a conditional expectation class:
   `Z_k(x) = E_w g(x₀, …, x_{k-1}, w_k, w_{k+1}, …)`, the first `k`
   coordinates taken from `x` and the rest integrated out.
2. Endpoints: `Z_0` is the constant `E g(X)`, and `Z_n = g(X)` when
   `g` reads only the first `n` coordinates.
3. Increments: `Z_{k+1}(x) - Z_k(x)` is the expectation over `w` of
   `g` at two points that differ only at coordinate `k`, so it is at
   most `c_k` in absolute value. No martingale theory is needed here.
4. The hard step is the martingale property: `Z_k` is measurable for
   the first `k` variables, and integrating `Z_{k+1}` over a set of
   that σ-algebra gives the integral of `Z_k`. This is the freezing
   lemma: the first `k` variables are independent of the rest, so
   their joint law is a product, and `Measure/Fubini` splits the
   integral.
5. `Azuma.azuma` with `c` then gives McDiarmid with Azuma's constant,
   `exp(-t² / (2 Σ cᵢ²))`, four times weaker in the exponent than the
   theorem.
6. The theorem's constant needs van Handel's predictable bounds:
   each increment lies in an interval of length `c_k` whose ends depend
   only on the past. `cond_hoeffding` and `azuma_mgf` take constant
   bounds today. Taken literally, the bounds are infima over a real
   coordinate, whose measurability is not automatic. A way around it,
   suggested here and not taken from a text: in the frozen form, fix
   the past `y`; the map `z ↦ E_w g(y, z, w_{>k}) - Z_k` has mean zero
   under the law of `X_k` and oscillation at most `c_k`, so the
   unconditional `hoeffding_lemma`, with `a` its infimum (a constant for
   that `y`, by completeness), bounds its moment generating function by
   `e^{λ² c_k² / 8}`; the freezing lemma then integrates over the past.

**Lemmas in build order.**

```coq
Definition splice (y y' : nat -> R) (k : nat) : nat -> R
  := fun j => if dec (j < k)%nat then y j else y' j.

(* f : nat -> X -> R measurable and independent; g : (nat -> R) -> R
   reads only coordinates below n; |g y - g y'| ≤ c i when y and y'
   agree off i *)
Definition sample (x : X) : nat -> R := fun k => f k x.
Definition doob_filtration (k : nat) : (X -> HProp) -> Type
  := measurable_generated (block_event f k).
Global Instance isfiltration_doob : IsFiltration doob_filtration.
Definition doob (k : nat) (x : X) : R
  := expectation P (fun w => g (splice (sample x) (sample w) k)).
Lemma doob_0 (x : X) : doob 0 x = expectation P (fun w => g (sample w)).
Lemma doob_n (x : X) : doob n x = g (sample x).
Lemma doob_increment (k : nat) (x : X) : Rabs (doob (S k) x - doob k x) ≤ c k.
Global Instance ismartingale_doob
  (mg : @IsMeasurableMap (nat -> R) R (measurable_seq (A := R)) _ g)
  : IsMartingale (pmeasure P) doob_filtration doob.
Theorem mcdiarmid_azuma (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => g (sample x) - expectation P (fun w => g (sample w))) t)
    ≤ exp (- (t * t) / (2 * sum_range (fun k => c k * c k) n)).
Theorem mcdiarmid (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => g (sample x) - expectation P (fun w => g (sample w))) t)
    ≤ exp (- (2 * (t * t)) / sum_range (fun k => c k * c k) n).
```

**Already in Quince.**

- `IndependentSelection.select_event` (with the selection
  `fun _ => true`) and `measurable_generated` give the filtration of
  the first `k` variables, and `generated_block_independent` the
  independence of the past from the next variable, under
  `HasTrChoice 0 nat`; `generated_select_independent` takes any
  selection that leaves the variable out.
- `Measure/SequenceSigma`'s `measurable_seq`, `measurable_coord` and
  `measurable_into_seq` give the σ-algebra on `nat -> R`, for `g`'s
  measurability and `sample`'s.
- `Measure/Fubini`, `Tonelli` and `IteratedIntegral` are for step 4.
- `Probability/CondExpIndependent` does the finite-valued case of the
  freezing lemma without a product space.
- `Azuma.azuma` is step 5; `Azuma.azuma_mgf` and
  `MartingaleDifference.cond_hoeffding` are what step 6 generalises.

**Obstacles.**

- `IndependentSelection.generated_block_independent` takes
  `HasTrChoice 0 nat` (Dynkin's theorem at every universe); the
  product route needs only the choice-free
  `IndependentBlock.expectation_block_prod` (S6-16, fixed 2026-10-21).
  An induction over a sequence's functions must fix the sequence and
  vary the maps (`pitfalls.md`, Universes).
- `Measure/Tonelli` and `Fubini` take both orders from
  `IteratedIntegral` along a pairing with no swap, because
  `swap_pair` raises a universe (the same backlog line). State the
  freezing lemma in the order that needs no swap: the past's variables
  first.
- `splice` uses `dec` on `lt`, which is `not@{Set}` on the false
  branch; eta-expand as `pitfalls.md` (Universes, `stop_le`) says if a
  rewrite fails to match.

- State it for variables in any measurable space `A`, not only `R`:
  `f : nat -> X -> A` and `g : (nat -> A) -> R`, with `measurable_seq
  (A := A)`, which takes any `A`. Section 20's Rademacher complexity (a)
  applies it to samples of feature and label pairs. The statements
  above are written at `A = R`; only the types change.

**Split.** (b2a) the Doob martingale and McDiarmid with Azuma's
constant, steps 1–5; (b2b) the sharp constant, step 6. On 2026-10-23
(b2a) was split again in the map: (b2a1) the freezing lemma, landed
2026-10-23 in `Measure/MeasureAgree` and `Probability/Freezing`, and
(b2a2) the Doob martingale and `mcdiarmid_azuma`, steps 1–3 and 5 over
it.

**The freezing lemma as landed.** `Freezing.freeze` takes an
independent `f`, a selection `s` of the first `n` terms leaving out
`f j`, and `W : X -> Y` measurable for
`measurable_generated (select_event f s n)`, and gives
`integral mu (fun x => φ (W x, f j x))
= integral mu (fun x => integral mu (fun w => φ (W x, f j w)))` for
measurable `φ` on `Y * R` with `φ (W, f j)` integrable. For (b2a2)
it applies twice. For adaptedness and the martingale property, take
`s` the first `k` terms, `W` the past `x ↦ (j ↦ f j x for j < k)`, and
`f k`. For `Z_k(y) = E_w Z_{k+1}(y[k := f k w])`, take `s` the terms
strictly between `k` and `n`, and `f k`; the order of the two integrals
there is the reverse of `freeze`'s, so it also needs `fubini_r`, which
takes `HasTrChoice 0 nat`, as `freeze` already does. A set of the
past's σ-algebra is a preimage under `W` of a measurable set of
`nat -> R`: the sets of that form are a σ-algebra containing the
selected events. `g` is bounded, by `Σ cᵢ` around `g 0`, so every
`φ` built from it is integrable.

**(b2a2) as left on 2026-10-23 (partial).** `Probability/DoobMartingale`
has sections 1 to 4: splices, bounded differences, `doob_at k y` and
`doob k x = doob_at k (sample x)` with `doob_zero`, `doob_end`,
`doob_increment`, `doob_at_bounded`, `doob_at_agree`;
`measurable_doob_at` (by `measurable_param_integral`, Fubini on the
product of `law` and `mu`), the filtration `isfiltration_doob` of
`past_sigma k`, `measurable_past`, `doob_past`, `measurable_doob_sigma`,
and the ambient `measurable_doob` and `integrable_doob`. `Freezing` has
`freeze_swap` and `freeze_r`.

The hang of the first attempt at `integrable_doob` was a universe
clash, not a slow proof (2026-10-23, second session): `g`'s
measurability `mg` is a section variable at one universe instance, and
`g` after a map from `X` itself sets the universe of `mg`'s sequence
σ-algebra equal to `X`'s, while `g` after a map from a product
(`measurable_doob_at`) needs it above. `integrable_doob` mixed the two
through `doob_at_bounded`. Measuring every composite of `g` on a
product (`measurable_g_splice_prod`, with `measurable_g_splice` its
section at `y`) fixed it; the instances then check in milliseconds,
given by name.

**S6-22, fixed 2026-10-23.** Section 5 needs `freeze` with `W`
sequence-valued (`others`, `(rind A, first_terms k)`), which put `Y`'s
σ-algebra above `X`'s. `Freezing` now takes it: the law of a pair runs
on the product sets with measurable preimage
(`ProductUnique.prod_measure_unique_sub`, no choice), and `freeze_r`
goes through the swapped pair and `fubini_l`. Section 5 of
`DoobMartingale` now holds the draft through `doob_at_step` (landed
2026-10-23; its integrability is `integrable_g_splice` moved along
`frozen_at`).

**`doob_step` is stuck on universes (2026-10-23).** What was tried:
- The draft's `refine (measurable_real_mult _ _ ...)` for `mphi` times
  out (instance search); giving both factors' instances by name, as
  `pose proof (measurable_real_mult _ _ (IsMeasurableMap0 := m1)
  (IsMeasurableMap1 := m2))`, checks at once. `abs_mult_rind_le` does
  not exist; `IntegrableSets.integrable_mult_rind mu (doob (S k)) A mAX`,
  moved along `e1`, gives `i`. In `e1` the last case is
  `destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | l']; [exact l' | destruct (e l')]`.
- `freeze` with `W := (rind A, first_terms k)` and with
  `W := past_mark A` (the first [k] terms with [rind A] put at [k], so
  `Y` is `nat -> R`, defined as `seq_update (first_terms k x) k (rind A x)`)
  both fail on `mphi`: its domain's σ-algebra is pinned to a section
  universe. `doob_next`'s measurability goes through
  `measurable_doob_at`, whose sequence σ-algebra is read below `g`'s
  (`mg`), and `measurable_update` lands in it, so the product the
  frozen pair lives on sits below the one `freeze` needs above the
  past. `frozen` in `doob_at_step` avoids this by composing with `g`
  directly.
- Lowering `mg` two readings (`measurable_g_low`, the identity
  `measurable_into_seq (fun h => h) measurable_coord` twice before `mg`)
  and using it in `measurable_g_splice_prod` and `measurable_frozen` then
  breaks `past_mark`'s measurability: the past σ-algebra is pinned by the
  section-level `measurable_past`, `measurable_doob_sigma` and
  `isfiltration_doob`.
- Likely route: measure `phi` without `doob_at`, as `frozen` does,
  by `measurable_param_integral` over `X` of
  `fun (p, w) => g (splice (seq_update (fst p) k (snd p)) (sample w) (S k)) * fst p k`
  on `((nat -> R) * R) * X`, proved inside `doob_step`; or state
  `doob_step` for `A` measurable for one fixed reading of the past and
  give every measurability there by name.

The draft of section 5, below, compiles in the file through
`frozen_next` (checked 2026-10-23); `doob_at_step` is landed, `doob_step` and
`ismartingale_doob` are not. It needs `Martingale`, `Freezing`
and `IndependentComplements` imported again, and uses
`measurable_const_any` from section 1.

```coq
  (** * 5. The martingale property *)

  Section Step.

    Context (k : nat).

    (** The value at [S k] of the past [y] with [u] as its [k]-th term. *)
    Definition doob_next (p : (nat -> R) * R) : R := doob_at (S k) (seq_update (fst p) k (snd p)).

    Local Instance measurable_update
      : IsMeasurableMap (fun p : (nat -> R) * R => seq_update (fst p) k (snd p)).
    Proof.
      apply measurable_into_seq. intros j. unfold seq_update. destruct (dec (j = k)).
      - exact measurable_snd.
      - exact (measurable_compose fst (fun h : nat -> R => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
    Qed.

    Local Instance measurable_doob_next : IsMeasurableMap doob_next
      := measurable_compose (fun p : (nat -> R) * R => seq_update (fst p) k (snd p)) (doob_at (S k)).

    (** The terms below [n] other than the [k]-th, then zeros. *)
    Definition others (w : X) : nat -> R
      := fun j => if dec (j < n)%nat then (if dec (j = k) then 0 else f j w) else 0.

    Lemma drop_at : sel_drop (fun _ => true) k k = false.
    Proof. unfold sel_drop. destruct (dec (k = k)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

    Lemma measurable_others
      : @IsMeasurableMap X (nat -> R) (measurable_generated (select_event f (sel_drop (fun _ => true) k) n))
          _ others.
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (sel_drop (fun _ => true) k) n)) as sG.
      refine (@measurable_into_seq R _ X _ sG others _). intros j.
      unfold others. destruct (dec (j < n)%nat) as [l | _]; [destruct (dec (j = k)) as [_ | q] |].
      - exact (@measurable_const_at _ _ X _ sG 0).
      - exact (measurable_select_term f _ n j l (sel_drop_ne _ k j q)).
      - exact (@measurable_const_at _ _ X _ sG 0).
    Qed.

    (** [g] with [y] below [k], [u] at [k] and [z] above. *)
    Definition frozen (y : nat -> R) (p : (nat -> R) * R) : R
      := g (splice (seq_update y k (snd p)) (fst p) (S k)).

    Local Instance measurable_frozen (y : nat -> R) : IsMeasurableMap (frozen y).
    Proof.
      assert (ms : IsMeasurableMap
                     (fun p : (nat -> R) * R => splice (seq_update y k (snd p)) (fst p) (S k))).
      { apply measurable_into_seq. intros j. unfold splice, seq_update.
        destruct (dec (j < S k)%nat); [destruct (dec (j = k)) |].
        - exact measurable_snd.
        - exact (measurable_const_any (y j)).
        - exact (measurable_compose fst (fun h : nat -> R => h j)
                   (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)). }
      exact (measurable_compose _ g (IsMeasurableMap0 := ms) (IsMeasurableMap1 := mg)).
    Qed.

    Lemma seq_update_here (y : nat -> R) (u : R) : seq_update y k u k = u.
    Proof. unfold seq_update. destruct (dec (k = k)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

    Lemma seq_update_ne (y : nat -> R) (u : R) (j : nat) (q : j <> k) : seq_update y k u j = y j.
    Proof. unfold seq_update. destruct (dec (j = k)) as [e | _]; [destruct (q e) | reflexivity]. Qed.

    Lemma others_ne (w : X) (j : nat) (l : (j < n)%nat) (q : j <> k) : others w j = f j w.
    Proof.
      unfold others. destruct (dec (j < n)%nat) as [_ | q']; [| destruct (q' l)].
      destruct (dec (j = k)) as [e | _]; [destruct (q e) | reflexivity].
    Qed.

    Lemma frozen_at (y : nat -> R) (w : X) : frozen y (others w, f k w) = g (splice y (sample w) k).
    Proof.
      apply gn. intros j l. unfold frozen; cbn.
      destruct (nat_trichotomy j k) as [[lt | e] | gt].
      - rewrite (splice_below _ _ k j lt), (splice_below _ _ (S k) j (leq_succ_r lt)).
        apply seq_update_ne. intros e. destruct e. exact (lt_irrefl _ lt).
      - destruct e^.
        rewrite (splice_below _ _ (S k) k (leq_refl _)), (splice_above _ _ k k (leq_refl _)).
        exact (seq_update_here y _).
      - rewrite (splice_above _ _ (S k) j gt), (splice_above _ _ k j (leq_succ_l gt)).
        apply others_ne; [exact l |]. intros e. destruct e. exact (lt_irrefl _ gt).
    Qed.

    Lemma frozen_next (y : nat -> R) (u : R)
      : integral mu (fun w => frozen y (others w, u)) = doob_next (y, u).
    Proof.
      unfold doob_next, doob_at, expectation. apply ap. apply path_forall. intros w.
      apply gn. intros j l. unfold frozen; cbn.
      destruct (dec (j < S k)%nat) as [l1 | l1].
      - rewrite (splice_below _ _ _ j l1), (splice_below _ _ _ j l1). reflexivity.
      - pose proof (fst geq_iff_not_lt l1) as l2.
        rewrite (splice_above _ _ _ j l2), (splice_above _ _ _ j l2).
        apply others_ne; [exact l |]. intros e. destruct e. exact (lt_irrefl _ l2).
    Qed.

    (** [Z_k] is the average of [Z_{k+1}] over the [k]-th variable. *)
    Lemma doob_at_step (y : nat -> R)
      : doob_at k y = integral mu (fun v => doob_next (y, f k v)).
    Proof.
      pose proof (integrable_bounded P (fun w => frozen y (others w, f k w)) gB
                    (fun w => bounded_abs n c g gn gc _)) as i.
      unfold doob_at, expectation.
      rewrite <- (path_forall _ _ (frozen_at y)).
      refine (freeze_r P f hm hi (sel_drop (fun _ => true) k) n k
                (leaves_out_false _ n k drop_at) others measurable_others (frozen y) _ i @ _).
      apply ap. apply path_forall. intros v. exact (frozen_next y (f k v)).
    Qed.

    (** The step of the martingale property over a set of the past. *)
    Lemma doob_step (A : X -> HProp) (a : past_sigma k A)
      : sint mu A (doob (S k)) = sint mu A (doob k).
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
      pose proof (@measurable_rind _ _ X (past_sigma k) sG A a) as mA.
      pose proof (@measurable_pair _ _ X R (nat -> R) (past_sigma k) sG _ _ (rind A) (first_terms k)
                    mA (measurable_past k)) as mW.
      set (phi := fun q : (R * (nat -> R)) * R => doob_next (snd (fst q), snd q) * fst (fst q)).
      assert (mphi : IsMeasurableMap phi).
      { refine (measurable_real_mult _ _ (IsMeasurableMap0 := _) (IsMeasurableMap1 := _)).
        - exact (measurable_compose (fun q : (R * (nat -> R)) * R => (snd (fst q), snd q)) doob_next
                   (IsMeasurableMap0 := measurable_pair _ _)).
        - exact (measurable_compose fst fst). }
      assert (e1 : forall x, doob (S k) x * rind A x = phi ((rind A x, first_terms k x), f k x)).
      { intros x. unfold phi, doob_next; cbn. apply (ap (fun t => t * rind A x)).
        apply doob_at_agree. intros j l. unfold sample, seq_update.
        destruct (dec (j = k)) as [e | e]; [destruct e; reflexivity |].
        unfold first_terms. rewrite splice_below; [reflexivity |].
        destruct (equiv_leq_lt_or_eq l) as [l' | l']; [exact l' |].
        destruct (e (ap pred l'))^. }
      pose proof (integrable_bounded P (fun x => phi ((rind A x, first_terms k x), f k x)) gB
                    (fun x => Rle_trans _ _ _ (abs_mult_rind_le mu _ A x)
                                (doob_at_bounded (S k) _))) as i.
      unfold sint. rewrite (path_forall _ _ e1).
      refine (freeze P f hm hi (fun _ => true) k k (leaves_out_ge _ k k (leq_refl k))
                (fun x => (rind A x, first_terms k x)) mW phi mphi i @ _).
      apply ap. apply path_forall. intros x. unfold phi; cbn.
      rewrite (doob_past k x), (doob_at_step (first_terms k x)).
      rewrite <- (integral_scal mu (rind A x) (fun v => doob_next (first_terms k x, f k v))).
      rewrite Rmult_comm. apply ap. apply path_forall. intros v. exact (Rmult_comm _ _).
    Qed.

  End Step.

  Global Instance ismartingale_doob : IsMartingale mu (fun k => past_sigma k) doob.
  Proof.
    constructor.
    - constructor; [exact measurable_doob_sigma | exact _].
    - exact doob_step.
  Qed.
```

**Checked against.** Vershynin, 1st ed., p. 38, its text and the
rendered page; the statements typechecked at `ade90e2`.

## Concentration (b2): McDiarmid's inequality

**Statements.** Vershynin, 1st ed. (2018), section 2.9, p. 39,
Theorem 2.9.1 (stated there without proof): for independent
`X₁, …, X_N` and measurable `f` whose value changes by at most `cᵢ`
when coordinate `i` alone changes, and `t > 0`,
`P(f(X) - E f(X) ≥ t) ≤ exp(-2t² / Σ cᵢ²)`. The book's footnote 10
says the variables may take values in any set. The route is van
Handel, *Probability in High Dimension*, APC 550 lecture notes
(Princeton, version of 2016-12-21), section 3.2: Lemma 3.7 (Azuma),
Corollary 3.9 (Azuma–Hoeffding with predictable bounds `A_k ≤ Δ_k ≤
B_k`), p. 51, and Theorem 3.11 (McDiarmid), p. 52. There the bounds are
the conditional expectations of the infimum and supremum of `f` over
the `k`-th coordinate, minus `f`, and `B_k - A_k ≤ c_k`.

**Route.**

1. Freeze the past. Define the Doob martingale by an explicit
   representative instead of a conditional expectation class:
   `Z_k(x) = E_w g(x₀, …, x_{k-1}, w_k, w_{k+1}, …)`, the first `k`
   coordinates taken from `x` and the rest integrated out.
2. Endpoints: `Z_0` is the constant `E g(X)`, and `Z_n = g(X)` when
   `g` reads only the first `n` coordinates.
3. Increments: `Z_{k+1}(x) - Z_k(x)` is the expectation over `w` of
   `g` at two points that differ only at coordinate `k`, so it is at
   most `c_k` in absolute value. No martingale theory is needed here.
4. The hard step is the martingale property: `Z_k` is measurable for
   the first `k` variables, and integrating `Z_{k+1}` over a set of
   that σ-algebra gives the integral of `Z_k`. This is the freezing
   lemma: the first `k` variables are independent of the rest, so
   their joint law is a product, and `Measure/Fubini` splits the
   integral.
5. `Azuma.azuma` with `c` then gives McDiarmid with Azuma's constant,
   `exp(-t² / (2 Σ cᵢ²))`, four times weaker in the exponent than the
   theorem.
6. The theorem's constant needs van Handel's predictable bounds:
   each increment lies in an interval of length `c_k` whose ends depend
   only on the past. `cond_hoeffding` and `azuma_mgf` take constant
   bounds today. Taken literally, the bounds are infima over a real
   coordinate, whose measurability is not automatic. A way around it,
   suggested here and not taken from a text: in the frozen form, fix
   the past `y`; the map `z ↦ E_w g(y, z, w_{>k}) - Z_k` has mean zero
   under the law of `X_k` and oscillation at most `c_k`, so the
   unconditional `hoeffding_lemma`, with `a` its infimum (a constant for
   that `y`, by completeness), bounds its moment generating function by
   `e^{λ² c_k² / 8}`; the freezing lemma then integrates over the past.

**Lemmas in build order.**

```coq
Definition splice (y y' : nat -> R) (k : nat) : nat -> R
  := fun j => if dec (j < k)%nat then y j else y' j.

(* f : nat -> X -> R measurable and independent; g : (nat -> R) -> R
   reads only coordinates below n; |g y - g y'| ≤ c i when y and y'
   agree off i *)
Definition sample (x : X) : nat -> R := fun k => f k x.
Definition doob_filtration (k : nat) : (X -> HProp) -> Type
  := measurable_generated (block_event f k).
Global Instance isfiltration_doob : IsFiltration doob_filtration.
Definition doob (k : nat) (x : X) : R
  := expectation P (fun w => g (splice (sample x) (sample w) k)).
Lemma doob_0 (x : X) : doob 0 x = expectation P (fun w => g (sample w)).
Lemma doob_n (x : X) : doob n x = g (sample x).
Lemma doob_increment (k : nat) (x : X) : Rabs (doob (S k) x - doob k x) ≤ c k.
Global Instance ismartingale_doob
  (mg : @IsMeasurableMap (nat -> R) R (measurable_seq (A := R)) _ g)
  : IsMartingale (pmeasure P) doob_filtration doob.
Theorem mcdiarmid_azuma (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => g (sample x) - expectation P (fun w => g (sample w))) t)
    ≤ exp (- (t * t) / (2 * sum_range (fun k => c k * c k) n)).
Theorem mcdiarmid (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => g (sample x) - expectation P (fun w => g (sample w))) t)
    ≤ exp (- (2 * (t * t)) / sum_range (fun k => c k * c k) n).
```

**Already in Quince.**

- `IndependentSelection.select_event` (with the selection
  `fun _ => true`) and `measurable_generated` give the filtration of
  the first `k` variables, and `generated_block_independent` the
  independence of the past from the next variable, under
  `HasTrChoice 0 nat`; `generated_select_independent` takes any
  selection that leaves the variable out.
- `Measure/SequenceSigma`'s `measurable_seq`, `measurable_coord` and
  `measurable_into_seq` give the σ-algebra on `nat -> R`, for `g`'s
  measurability and `sample`'s.
- `Measure/Fubini`, `Tonelli` and `IteratedIntegral` are for step 4.
- `Probability/CondExpIndependent` does the finite-valued case of the
  freezing lemma without a product space.
- `Azuma.azuma` is step 5; `Azuma.azuma_mgf` and
  `MartingaleDifference.cond_hoeffding` are what step 6 generalises.

**Obstacles.**

- `IndependentSelection.generated_block_independent` takes
  `HasTrChoice 0 nat` (Dynkin's theorem at every universe); the
  product route needs only the choice-free
  `IndependentBlock.expectation_block_prod` (S6-16, fixed 2026-10-21).
  An induction over a sequence's functions must fix the sequence and
  vary the maps (`pitfalls.md`, Universes).
- `Measure/Tonelli` and `Fubini` take both orders from
  `IteratedIntegral` along a pairing with no swap, because
  `swap_pair` raises a universe (the same backlog line). State the
  freezing lemma in the order that needs no swap: the past's variables
  first.
- `splice` uses `dec` on `lt`, which is `not@{Set}` on the false
  branch; eta-expand as `pitfalls.md` (Universes, `stop_le`) says if a
  rewrite fails to match.

- State it for variables in any measurable space `A`, not only `R`:
  `f : nat -> X -> A` and `g : (nat -> A) -> R`, with `measurable_seq
  (A := A)`, which takes any `A`. Section 20's Rademacher complexity (a)
  applies it to samples of feature and label pairs. The statements
  above are written at `A = R`; only the types change.

**Split.** (b2a) the Doob martingale and McDiarmid with Azuma's
constant, steps 1–5; (b2b) the sharp constant, step 6. On 2026-10-23
(b2a) was split again in the map: (b2a1) the freezing lemma, landed
2026-10-23 in `Measure/MeasureAgree` and `Probability/Freezing`, and
(b2a2) the Doob martingale and `mcdiarmid_azuma`, steps 1–3 and 5 over
it.

**The freezing lemma as landed.** `Freezing.freeze` takes an
independent `f`, a selection `s` of the first `n` terms leaving out
`f j`, and `W : X -> Y` measurable for
`measurable_generated (select_event f s n)`, and gives
`integral mu (fun x => φ (W x, f j x))
= integral mu (fun x => integral mu (fun w => φ (W x, f j w)))` for
measurable `φ` on `Y * R` with `φ (W, f j)` integrable. For (b2a2)
it applies twice. For adaptedness and the martingale property, take
`s` the first `k` terms, `W` the past `x ↦ (j ↦ f j x for j < k)`, and
`f k`. For `Z_k(y) = E_w Z_{k+1}(y[k := f k w])`, take `s` the terms
strictly between `k` and `n`, and `f k`; the order of the two integrals
there is the reverse of `freeze`'s, so it also needs `fubini_r`, which
takes `HasTrChoice 0 nat`, as `freeze` already does. A set of the
past's σ-algebra is a preimage under `W` of a measurable set of
`nat -> R`: the sets of that form are a σ-algebra containing the
selected events. `g` is bounded, by `Σ cᵢ` around `g 0`, so every
`φ` built from it is integrable.

**(b2a2) as left on 2026-10-23 (partial).** `Probability/DoobMartingale`
has sections 1 to 4: splices, bounded differences, `doob_at k y` and
`doob k x = doob_at k (sample x)` with `doob_zero`, `doob_end`,
`doob_increment`, `doob_at_bounded`, `doob_at_agree`;
`measurable_doob_at` (by `measurable_param_integral`, Fubini on the
product of `law` and `mu`), the filtration `isfiltration_doob` of
`past_sigma k`, `measurable_past`, `doob_past`, `measurable_doob_sigma`.
`Freezing` gained `freeze_swap` and `freeze_r`. Still to do: the
ambient instances below, which made the file's compile hang (over two
minutes; the hang was not located inside them), section 5 (drafted below,
never compiled, since the hang came first; it needs `Martingale`,
`Freezing` and `IndependentComplements` imported again), and
`Probability/McDiarmid` (`mcdiarmid_azuma` from `Azuma.azuma` with
`doob_zero`, `doob_end`, `doob_increment`). Universes found on the way:
a measurable map from `nat -> R` with `measurable_seq` into itself
cannot be stated (the generated σ-algebra on the target must sit a
universe above the source's, and `Measurable` is invariant), so every
map into sequences here starts from `X` or from `(nat -> R) * X`. A
constant into `R` for a generated σ-algebra takes `measurable_const_at`,
not `measurable_real_const`, whose Borel universes clash with
`measurable_select_term`'s. Inclusion of `past_sigma k` in
`past_sigma (S k)` goes through the generated σ-algebra's definition,
not `generated_least`. For `measurable_doob`, try
`measurable_compose sample (doob_at k)` with both instances given by
name, or a measurability proof built from `measurable_doob_sigma` at
the ambient universe.

```coq
  Local Instance measurable_doob (k : nat) : IsMeasurableMap (doob k)
    := measurable_compose sample (doob_at k).

  Local Instance integrable_doob (k : nat) : IsIntegrable mu (doob k)
    := integrable_bounded P _ gB (fun x => doob_at_bounded k _).

  (** * 5. The martingale property *)

  Section Step.

    Context (k : nat).

    (** The value at [S k] of the past [y] with [u] as its [k]-th term. *)
    Definition doob_next (p : (nat -> R) * R) : R := doob_at (S k) (seq_update (fst p) k (snd p)).

    Local Instance measurable_update
      : IsMeasurableMap (fun p : (nat -> R) * R => seq_update (fst p) k (snd p)).
    Proof.
      apply measurable_into_seq. intros j. unfold seq_update. destruct (dec (j = k)).
      - exact measurable_snd.
      - exact (measurable_compose fst (fun h : nat -> R => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
    Qed.

    Local Instance measurable_doob_next : IsMeasurableMap doob_next
      := measurable_compose (fun p : (nat -> R) * R => seq_update (fst p) k (snd p)) (doob_at (S k)).

    (** The terms below [n] other than the [k]-th, then zeros. *)
    Definition others (w : X) : nat -> R
      := fun j => if dec (j < n)%nat then (if dec (j = k) then 0 else f j w) else 0.

    Lemma drop_at : sel_drop (fun _ => true) k k = false.
    Proof. unfold sel_drop. destruct (dec (k = k)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

    Lemma measurable_others
      : @IsMeasurableMap X (nat -> R) (measurable_generated (select_event f (sel_drop (fun _ => true) k) n))
          _ others.
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (sel_drop (fun _ => true) k) n)) as sG.
      refine (@measurable_into_seq R _ X _ sG others _). intros j.
      unfold others. destruct (dec (j < n)%nat) as [l | _]; [destruct (dec (j = k)) as [_ | q] |].
      - exact (@measurable_const_at _ _ X _ sG 0).
      - exact (measurable_select_term f _ n j l (sel_drop_ne _ k j q)).
      - exact (@measurable_const_at _ _ X _ sG 0).
    Qed.

    (** [g] with [y] below [k], [u] at [k] and [z] above. *)
    Definition frozen (y : nat -> R) (p : (nat -> R) * R) : R
      := g (splice (seq_update y k (snd p)) (fst p) (S k)).

    Local Instance measurable_frozen (y : nat -> R) : IsMeasurableMap (frozen y).
    Proof.
      refine (measurable_compose (fun p : (nat -> R) * R => splice (seq_update y k (snd p)) (fst p) (S k))
                g (IsMeasurableMap0 := _)).
      apply measurable_into_seq. intros j. unfold splice, seq_update.
      destruct (dec (j < S k)%nat); [destruct (dec (j = k)) |].
      - exact measurable_snd.
      - exact (measurable_real_const _).
      - exact (measurable_compose fst (fun h : nat -> R => h j)
                 (IsMeasurableMap0 := measurable_fst) (IsMeasurableMap1 := measurable_coord j)).
    Qed.

    Lemma frozen_at (y : nat -> R) (w : X) : frozen y (others w, f k w) = g (splice y (sample w) k).
    Proof.
      apply gn. intros j l. unfold splice, seq_update, others, sample; cbn.
      destruct (dec (j < S k)%nat) as [l1 | l1]; destruct (dec (j = k)) as [e | e].
      - destruct e. destruct (dec (k < k)%nat) as [q | _]; [destruct (lt_irrefl k q) | reflexivity].
      - destruct (dec (j < k)%nat) as [_ | q]; [reflexivity |].
        destruct (equiv_leq_lt_or_eq (fst geq_iff_not_lt q)) as [q' | q'].
        + destruct (lt_irrefl j (leq_trans l1 q')).
        + destruct (e q'^).
      - destruct e. destruct (l1 (leq_refl _)).
      - destruct (dec (j < k)%nat) as [q | _]; [destruct (l1 (leq_succ_r q)) |].
        destruct (dec (j < n)%nat) as [_ | q]; [reflexivity | destruct (q l)].
    Qed.

    Lemma frozen_next (y : nat -> R) (u : R)
      : integral mu (fun w => frozen y (others w, u)) = doob_next (y, u).
    Proof.
      unfold doob_next, doob_at, expectation. apply ap. apply path_forall. intros w.
      apply gn. intros j l. unfold frozen, splice, others, sample; cbn.
      destruct (dec (j < S k)%nat) as [_ | l1]; [reflexivity |].
      destruct (dec (j < n)%nat) as [_ | q]; [| destruct (q l)].
      destruct (dec (j = k)) as [e | _]; [| reflexivity].
      destruct e. destruct (l1 (leq_refl _)).
    Qed.

    (** [Z_k] is the average of [Z_{k+1}] over the [k]-th variable. *)
    Lemma doob_at_step (y : nat -> R)
      : doob_at k y = integral mu (fun v => doob_next (y, f k v)).
    Proof.
      pose proof (integrable_bounded P (fun w => frozen y (others w, f k w)) gB
                    (fun w => bounded_abs n c g gn gc _)) as i.
      unfold doob_at, expectation.
      rewrite <- (path_forall _ _ (frozen_at y)).
      refine (freeze_r P f hm hi (sel_drop (fun _ => true) k) n k
                (leaves_out_false _ n k drop_at) others measurable_others (frozen y) _ i @ _).
      apply ap. apply path_forall. intros v. exact (frozen_next y (f k v)).
    Qed.

    (** The step of the martingale property over a set of the past. *)
    Lemma doob_step (A : X -> HProp) (a : past_sigma k A)
      : sint mu A (doob (S k)) = sint mu A (doob k).
    Proof.
      pose proof (issigmaalgebra_generated (select_event f (fun _ => true) k)) as sG.
      pose proof (@measurable_rind _ _ X (past_sigma k) sG A a) as mA.
      pose proof (@measurable_pair _ _ X R (nat -> R) (past_sigma k) sG _ _ (rind A) (first_terms k)
                    mA (measurable_past k)) as mW.
      set (phi := fun q : (R * (nat -> R)) * R => doob_next (snd (fst q), snd q) * fst (fst q)).
      assert (mphi : IsMeasurableMap phi).
      { refine (measurable_real_mult _ _ (IsMeasurableMap0 := _) (IsMeasurableMap1 := _)).
        - exact (measurable_compose (fun q : (R * (nat -> R)) * R => (snd (fst q), snd q)) doob_next
                   (IsMeasurableMap0 := measurable_pair _ _)).
        - exact (measurable_compose fst fst). }
      assert (e1 : forall x, doob (S k) x * rind A x = phi ((rind A x, first_terms k x), f k x)).
      { intros x. unfold phi, doob_next; cbn. apply (ap (fun t => t * rind A x)).
        apply doob_at_agree. intros j l. unfold sample, seq_update.
        destruct (dec (j = k)) as [e | e]; [destruct e; reflexivity |].
        unfold first_terms. rewrite splice_below; [reflexivity |].
        destruct (equiv_leq_lt_or_eq l) as [l' | l']; [exact l' |].
        destruct (e (ap pred l'))^. }
      pose proof (integrable_bounded P (fun x => phi ((rind A x, first_terms k x), f k x)) gB
                    (fun x => Rle_trans _ _ _ (abs_mult_rind_le mu _ A x)
                                (doob_at_bounded (S k) _))) as i.
      unfold sint. rewrite (path_forall _ _ e1).
      refine (freeze P f hm hi (fun _ => true) k k (leaves_out_ge _ k k (leq_refl k))
                (fun x => (rind A x, first_terms k x)) mW phi mphi i @ _).
      apply ap. apply path_forall. intros x. unfold phi; cbn.
      rewrite (doob_past k x), (doob_at_step (first_terms k x)).
      rewrite <- (integral_scal mu (rind A x) (fun v => doob_next (first_terms k x, f k v))).
      rewrite Rmult_comm. apply ap. apply path_forall. intros v. exact (Rmult_comm _ _).
    Qed.

  End Step.

  Global Instance ismartingale_doob : IsMartingale mu (fun k => past_sigma k) doob.
  Proof.
    constructor.
    - constructor; [exact measurable_doob_sigma | exact _].
    - exact doob_step.
  Qed.
```

**Checked against.** Vershynin, 1st ed., p. 39 (text); van Handel,
APC 550 notes, pp. 51–52 (text); step 6's way around the infima is this
hint's suggestion; the statements typechecked at `ade90e2`.
