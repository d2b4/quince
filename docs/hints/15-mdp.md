# Hints: 15. Markov decision processes and reinforcement learning

Hints for the absent original nodes of section 15 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

## The total-variance lemma

**Statements.** Azar, Munos and Kappen, "Minimax PAC bounds on the
sample complexity of reinforcement learning with a generative model",
*Machine Learning* 91(3), 2013, read in the authors' manuscript on HAL
(hal-00831875v1), section 4.1, whose page numbers are the manuscript's:

- Definitions, pp. 7–8: `Σ^π(z) = E[|Σ_{t≥0} γ^t r(Z_t) - Q^π(z)|² | Z_0 = z]`,
  the variance of the discounted return from the state-action pair `z`,
  and `σ_{Q^π}(z) = γ² V_{y∼P(·|z)}[Q^π(y, π(y))]`, the discounted
  one-step variance. Rewards are deterministic in `[0, 1]` and
  `β = 1/(1 - γ)`.
- Lemma 6, p. 12: `Σ^π = σ_{Q^π} + γ² P^π Σ^π`.
- Lemma 7, p. 13: (16) `‖(I - γ² P^π)^{-1} σ_{Q^π}‖ = ‖Σ^π‖ ≤ β²`, and
  (17) `‖(I - γ P^π)^{-1} √σ_{Q^π}‖ ≤ 2 log(2) ‖√(β Σ^π)‖ ≤ 2 log(2) β^{1.5}`.
  (17) is the form Sample complexity (b) uses.

**Route.** In Quince the states carry the variance, not the pairs: for a
decision rule `σ`, write `target(s, y) = r(s, σ s, y) + γ V(y)` and
`σ_V(s) = Var_{y ∼ t(s, σ s)} target(s, ·)`. With a reward that does
not depend on `y` this is Azar et al.'s `σ`. The node splits in two.

(a) The discounted variance and its bounds, with no return distribution:

1. Define `Σ` as the long-term value, at discount `γ²`, of the reward
   `σ_V(s)` (constant in the action and the next state). Then `ltv_corec`
   is lemma 6's equation, and `ltv_disc_expect` writes `Σ` as
   `disc_expect` at discount `γ²`.
2. `σ_V(s) = E_y[target²] - V(s)²`, by `pmf_variance_eq` and the
   Bellman equation `E_y target = V(s)`.
3. A telescoping lemma: `disc_expect` at discount `γ` of
   `W - γ P W` is `W`. It follows from `bellman_residual`,
   `ltv_disc_expect` and linearity.
4. Bound (16), by a route suggested here and not taken from the paper:
   expand `target² = r² + 2γ r V(y) + γ² V(y)²`; step 3 at discount `γ²`
   removes `γ² P V² - V²`, leaving
   `Σ = D_{γ²}(E_y[r² + 2γ r V(y)]) - V²`. With `|r| ≤ ρ` and
   `|V| ≤ B = ρ/(1 - γ)`, the integrand is at most `ρ² + 2γρB`, and
   `(ρ² + 2γρB)/(1 - γ²) = B²`. So `Σ ≤ B² - V² ≤ B²`.
5. `D_γ σ_V ≤ (1 + γ) B²`: write `σ_V = (Σ - γ PΣ) + γ(1 - γ) PΣ`
   by step 1; step 3 sends the first part to `Σ`, and the second is at
   most `γ B²` after discounting.
6. Bound (17), again by this hint's own route: the occupancy expectation
   `occ_expect = (1 - γ) disc_expect` is linear, monotone and keeps
   constants, so `0 ≤ occ((g - occ g)²)` gives `(occ g)² ≤ occ(g²)`.
   With `g = √σ_V` and step 5,
   `D_γ √σ_V ≤ √((1 + γ)/(1 - γ)) · B`, which is at most `√2 β^{1.5}`
   for `ρ = 1`. This route needs neither the paper's blocks of `t` steps
   nor its choice of `t`. Its constant `√2` is close to the paper's
   `2 log 2`, which this hint did not re-derive.

(b) `Σ` is the variance of the discounted return (lemma 6 proper):

7. The law of the `n`-step return from `s` is a mass function on `R`:
   `return_pmf (S n) s` binds the transition and maps
   `g ↦ r(s, σ s, y) + γ g` over `return_pmf n y`.
8. The law of total variance for `pmf_bind`:
   `Var_{bind p k} f = E_p[Var_{k a} f] + Var_p(a ↦ E_{k a} f)`. Prove
   it from `pmf_variance_eq`, `pmf_expect_bind` and linearity.
   `StatsBook/VarTot` states the law on numbers, but `MDP/` does not
   import `StatsBook/`, and its CC BY-SA proof is not adapted here.
9. Step 8 and `pmf_variance_map` with `pmf_variance_shift` and
   `pmf_variance_scal` give the finite-horizon recursion
   `Var_{n+1}(s) = σ_{m_n}(s) + γ² P Var_n(s)`, where `m_n` is the
   `n`-step mean, which is `Σ_{k<n} γ^k expt_reward s k`.
10. `m_n → V` uniformly at a geometric rate (the tail of `ltv`'s
    series, or `bellman_iter_ltv`), so `|σ_{m_n} - σ_V| ≤ C γ^n` at
    every state. The error `e_n = max_s |Var_n(s) - Σ(s)|` then
    satisfies `e_{n+1} ≤ γ² e_n + C γ^n`, and
    `recursion_lim_0_le_1` with factor `(1 + γ²)/2`, which is positive
    even at `γ = 0`, gives `e_n → 0`.

**Lemmas in build order.**

```coq
(* (a), in MDP/TotalVariance; context X finite, t, reward, 0 ≤ γ < 1, σ *)
Lemma disc_sq_nonneg (γ : R) : 0 ≤ γ * γ.
Lemma disc_sq_lt_1 (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : γ * γ < 1.
Lemma disc_expect_telescope (s : X) (W : X -> R)
  : disc_expect t γ hγ0 hγ1 σ s (fun x => W x - γ * pmf_expect (t x (σ x)) W) = W s.
Lemma occ_expect_sq (s : X) (g : X -> R)
  : occ_expect t γ hγ0 hγ1 σ s g * occ_expect t γ hγ0 hγ1 σ s g
    ≤ occ_expect t γ hγ0 hγ1 σ s (fun x => g x * g x).
Lemma disc_expect_sqrt (s : X) (f : X -> R) (hf : forall x, 0 ≤ f x)
  : disc_expect t γ hγ0 hγ1 σ s (fun x => sqrt (f x))
    ≤ sqrt (disc_expect t γ hγ0 hγ1 σ s f * / (1 - γ)).

Local Notation V := (ltv t reward σ γ hγ0 hγ1).
Definition step_var (s : X) : R
  := pmf_variance (t s (σ s)) (fun y => reward s (σ s) y + γ * V y).
Lemma step_var_nonneg (s : X) : 0 ≤ step_var s.
Lemma step_var_eq (s : X)
  : step_var s = pmf_expect (t s (σ s)) (fun y => (reward s (σ s) y + γ * V y)
                                                * (reward s (σ s) y + γ * V y))
                 - V s * V s.
Definition total_var : X -> R
  := ltv t (fun s _ _ => step_var s) σ (γ * γ) (disc_sq_nonneg γ) (disc_sq_lt_1 γ hγ0 hγ1).
Theorem total_var_bellman (s : X)                                    (* lemma 6 *)
  : total_var s = step_var s + γ * γ * pmf_expect (t s (σ s)) total_var.
Lemma total_var_disc (s : X)
  : total_var s = disc_expect t (γ * γ) (disc_sq_nonneg γ) (disc_sq_lt_1 γ hγ0 hγ1) σ s step_var.
Lemma total_var_nonneg (s : X) : 0 ≤ total_var s.
Lemma total_var_eq (s : X)
  : total_var s
    = disc_expect t (γ * γ) (disc_sq_nonneg γ) (disc_sq_lt_1 γ hγ0 hγ1) σ s
        (fun x => pmf_expect (t x (σ x))
                    (fun y => reward x (σ x) y * reward x (σ x) y
                              + 2 * γ * (reward x (σ x) y * V y)))
      - V s * V s.
(* with ρ and hρ : forall s a y, Rabs (reward s a y) ≤ ρ; B := ρ * / (1 - γ) *)
Theorem total_var_bound (s : X) : total_var s ≤ B * B - V s * V s.       (* (16) *)
Theorem disc_step_var_bound (s : X)
  : disc_expect t γ hγ0 hγ1 σ s step_var ≤ (1 + γ) * (B * B).
Theorem disc_sqrt_step_var (s : X)                                       (* (17) *)
  : disc_expect t γ hγ0 hγ1 σ s (fun x => sqrt (step_var x))
    ≤ sqrt ((1 + γ) * / (1 - γ)) * B.

(* (b): PmfVariance additions, then MDP/ReturnVariance *)
Theorem pmf_variance_map {A B : Type} (h : A -> B) (p : Pmf A) (f : B -> R)
  : pmf_variance (pmf_map h p) f = pmf_variance p (fun a => f (h a)).
Theorem pmf_variance_bind {A B : Type} (p : Pmf A) (k : A -> Pmf B) (f : B -> R)
  : pmf_variance (pmf_bind p k) f
    = pmf_expect p (fun a => pmf_variance (k a) f)
      + pmf_variance p (fun a => pmf_expect (k a) f).

Fixpoint return_pmf (n : nat) (s : X) : Pmf R
  := match n with
     | O => pmf_ret 0
     | S n => pmf_bind (t s (σ s))
                (fun y => pmf_map (fun g => reward s (σ s) y + γ * g) (return_pmf n y))
     end.
Definition return_mean (n : nat) (s : X) : R := pmf_expect (return_pmf n s) idmap.
Definition return_var (n : nat) (s : X) : R := pmf_variance (return_pmf n s) idmap.
Definition step_var_of (W : X -> R) (s : X) : R
  := pmf_variance (t s (σ s)) (fun y => reward s (σ s) y + γ * W y).
Lemma return_mean_succ (n : nat) (s : X)
  : return_mean (S n) s
    = pmf_expect (t s (σ s)) (fun y => reward s (σ s) y + γ * return_mean n y).
Lemma return_mean_sum (n : nat) (s : X)
  : return_mean n s = sum_range (fun k => pow γ k * expt_reward t reward σ s k) n.
Theorem return_var_succ (n : nat) (s : X)
  : return_var (S n) s
    = step_var_of (return_mean n) s + γ * γ * pmf_expect (t s (σ s)) (return_var n).
(* X finite, 0 ≤ γ < 1 *)
Lemma return_mean_ltv (s : X) : Un_cv (fun n => return_mean n s) (ltv t reward σ γ hγ0 hγ1 s).
Lemma return_mean_uniform (e : R) (he : 0 < e)
  : {N : nat & forall n, (N <= n)%nat -> forall s,
       Rabs (return_mean n s - ltv t reward σ γ hγ0 hγ1 s) < e}.
Theorem return_var_limit (s : X)                                         (* lemma 6 *)
  : Un_cv (fun n => return_var n s) (total_var t reward γ hγ0 hγ1 σ s).
```

**Already in Quince.**

- `Mdp.ltv`, `ltv_corec`, `expt_reward_succ`; `BellmanResidual`'s
  `disc_expect` with `disc_expect_plus`, `_scal`, `_minus`, `_le`,
  `_const`, `_abs_bound`, `occ_expect`, `occ_expect_const`,
  `ltv_disc_expect` and `bellman_residual`. These are all stated at a
  discount given as an argument, so discount `γ * γ` needs only the two
  bounds `disc_sq_nonneg` and `disc_sq_lt_1`.
- `PmfVariance`: `pmf_variance`, `_nonneg`, `_eq`, `_shift`, `_scal`,
  `_ret`. `PmfExpectation`: `pmf_expect_bind`, `pmf_expect_map`.
- `PerformanceDifference.ltv_abs_bound` and `backup_target_bound` give
  `|V| ≤ B` and `|target| ≤ B`. `SampleComplexity.target` is this
  hint's `target`, so the two files can share it.
- `Analysis/Sqrt` (`sqrt_le_mono`, `sqrt_sqrt`, `abs_le_sqrt`,
  `sqrt_mult_nonneg`); `BellmanPolicy.bellman_iter_ltv`;
  `RecursionBound.recursion_lim_0_le_1`.
- Nothing in `theories/` defines a variance along an MDP or the law of
  the return, as a search for `variance` under `MDP/` shows.
  `StatsBook/VarTot` is the law of total variance on numbers only.

**Obstacles.**

- The row's prerequisite "the discounted return's moments" names no
  node of the map. Part (a) needs none of it, and part (b) builds the
  return's law and moments itself. The row now names the real
  prerequisites.
- Azar et al. index variances by state-action pairs with `Q^π`; Quince
  rules are deterministic and values live on states. Sample complexity
  (b) for an optimal policy needs the pair form at `(x, a)`: one step
  under `a`, then `σ`. That form follows from the state form through
  `total_var_bellman`; it is left to that node.
- Quince's reward depends on the next state, so `σ_V` includes the
  reward's variance. The paper's footnote 3 says its results extend to
  stochastic rewards.
- `ltv` takes the bound proofs as arguments: use the lemma terms
  `disc_sq_nonneg γ` and `disc_sq_lt_1 γ hγ0 hγ1` everywhere, so that
  statements match syntactically.
- No `ExcludedMiddle` or choice is needed in either part.
- Numerals: `2 * γ` is fine; nothing above `4` occurs.

**Split.** (a) one batch: `MDP/TotalVariance`, steps 1–6, the
telescoping and occupancy lemmas in its first section. (b) one batch
after (a): `pmf_variance_map` and `pmf_variance_bind` in
`MDP/PmfVariance`, and `MDP/ReturnVariance`, steps 7–10. Sample
complexity (b) needs only (a).

**Checked against.** Azar, Munos and Kappen (2013), authors' manuscript
(hal-00831875v1), pp. 7–8 (definitions, text) and pp. 12–13 (lemmas 6
and 7, text and rendered pages). Steps 4–6 are this hint's own route,
not the paper's. The statements typechecked at `05b6a89`.

**Landed (a)** (2026-10-24). Steps 1–6 as planned, with two changes.
The telescoping and square-root lemmas, with `disc_sq_nonneg`,
`disc_sq_lt_1` and a new `disc_expect_nonneg`, are their own file,
`MDP/DiscountedTelescope`, so that `MDP/TotalVariance` stays under the
line guideline; `disc_sq_lt_1` takes `hγ0` and `hγ1` explicitly, so
the discount `γ * γ` is written `disc_sq_nonneg γ` and
`disc_sq_lt_1 γ hγ0 hγ1`. `TotalVariance`
adds `step_reward_step_var`, `value_abs_bound` (the bound
`PerformanceDifference.ltv_abs_bound` states inside a section that also
takes a second model), and the examples `step_var_ret` and
`total_var_ret`. Part (b) starts from `total_var_disc` and
`total_var_bellman`.

**Landed (b)** (2026-10-24). Steps 7–10 as planned, in two files by
subject: `MDP/ReturnLaw` has the law, `return_mean_sum` and
`return_var_succ`, and `MDP/ReturnVariance` the limit.
`PmfVariance` gained `pmf_variance_ext`, `_map` and `_bind`. Step 10
needs neither `bellman_iter_ltv` nor a reward bound:
`return_mean_close` shows `|m_n - V| ≤ γⁿ K0` by induction, with
`K0 = fmax |V|`, since `m_{n+1} - V = γ P(m_n - V)`. Then
`step_var_of_close` bounds the change in the one-step variance by
`2δ(2K1 + δ)`, with `K1` the `fmax` of the backup target. The error
`return_var_err n = fmax_s |Var_n(s) - Σ(s)|` then goes to 0 by
`recursion_lim_0_le_1`, with factor `(1 + γ²)/2`. The hint's
`return_mean_uniform` is replaced by the stronger `return_mean_close`.

## Sample complexity (b)

**Statements.** Azar, Munos and Kappen (2013), authors' manuscript
(hal-00831875v1), with rewards in `[0, 1]`, `N` state-action pairs,
`n` samples of each, and `T = nN`:

- Theorem 1, pp. 6–7: there are constants `c, c₀, d, d₀` such that for
  `ε, δ ∈ (0, 1)` a budget `T = ⌈c β³ N log(c₀ N/δ) / ε²⌉` gives
  `‖Q* - Q_k‖ ≤ ε` with probability at least `1 - δ`, after
  `k = ⌈d log(d₀ β/ε) / log(1/γ)⌉` iterations of model-based Q-value
  iteration or policy iteration.
- Theorem 2, p. 7: the same order of budget bounds `‖Q* - Q^{π_k}‖` for
  the greedy policy, for small `ε`.
- Theorem 3, p. 7: a matching lower bound `T ≥ ⌈β³ N log(N/(c₂ δ)) / (c₁ ε²)⌉`
  for every `(ε, δ)`-correct algorithm on a class of MDPs.
- The upper bounds go through lemma 2 (two-sided bounds on `Q* - Q̂*`
  through `(I - γ P̂^π)^{-1}`), lemma 3 (Hoeffding), lemma 4 (`σ_{V*}`
  against the empirical variance of `Q̂^{π*}`), lemma 5 (Bernstein,
  "Cesa-Bianchi and Lugosi, 2006, appendix, pg. 361"), lemma 7 and
  lemma 8 (`‖Q* - Q̂*‖ ≤ ε'`), pp. 9–14. The leading term of `ε'` is
  `√(4 β³ log(4N/δ) / n)`.

**Route.** Start with one decision rule, as Sample complexity (a) does,
since there the true value is a fixed function and Bernstein applies to
each backup directly.

1. `V̂ - V` is the plug-in model's discounted expectation of
   `deviation`. This is `PerformanceDifference.simulation` with the
   plug-in kernel, and `deviation_centred` makes each deviation a
   centred mean of `N` draws.
2. Bernstein per state: the draws lie in `[-B, B]`, so the centred
   draws are bounded by `2B`, and their variance is the total-variance
   hint's `step_var s`. Inverting Bernstein's tail at level `L` gives
   `|deviation s| ≤ √(2 σ_V(s) L / N) + 4BL/(3N)` off an event of
   probability `2e^{-L}`.
3. The variance is the true model's, but step 1 discounts under the
   plug-in model. This hint replaces Azar et al.'s lemma 4 with three
   comparisons, each simple in Quince:
   `√σ_V ≤ √Var_{P̂}(target_V) + √e₁`, where `e₁` bounds the two models'
   difference in variance by Hoeffding on `target²` and `target`;
   `√Var_{P̂}(target_V) ≤ √Var_{P̂}(target_{V̂}) + γ e₂`, where `e₂`
   bounds `‖V̂ - V‖` (Sample complexity (a));
   and the total-variance lemma's `disc_sqrt_step_var` applied to the
   plug-in model itself.
4. Together:
   `|V̂ - V| ≤ √(2L/N) (√((1 + γ)/(1 - γ)) B + (√e₁ + γ e₂)/(1 - γ)) + 4BL/(3N(1 - γ))`.
   At `ρ = 1` the leading term is at most `2 β^{1.5} √(L/N)`, the
   leading term of the paper's `ε'`. A budget of order `β³ L / ε²` per state follows,
   against the order `β⁴` of (a)'s Hoeffding route.
5. The union bound over the states and the three event families, as
   `prob_bad_event` does for one.
6. Theorem 1 itself works with the optimal value. Lemma 2 squeezes
   `Q* - Q̂*` between the discounted expectations, under the plug-in
   model, of `γ(P - P̂)V*` along `π*` and along the plug-in optimal
   `π̂*`. Bernstein applies to the fixed `V*`; the total-variance
   bound is used along both policies on the plug-in model. Then
   `‖Q̂* - Q_k‖ ≤ γ^k β` (lemma 1) gives the iteration count.
7. Theorem 3 needs a change-of-measure argument over a class of MDPs
   (lemmas 16 and 17), with nothing in Quince to build on.

**Lemmas in build order.** For (b1), in a section with the context of
`MDP/SampleComplexity`. `step_var` is the total-variance hint's
proposed definition.

```coq
(* PmfVariance additions *)
Lemma pmf_sd_triangle {A : Type} (p : Pmf A) (f g : A -> R) (D : R)
  (h : forall a, Rabs (f a - g a) ≤ D)
  : sqrt (pmf_variance p f) ≤ sqrt (pmf_variance p g) + D.
Lemma pmf_variance_model {A : Type} (p q : Pmf A) (f : A -> R) (D : R)
  (hf : forall a, Rabs (f a) ≤ D)
  : Rabs (pmf_variance p f - pmf_variance q f)
    ≤ Rabs (pmf_expect p (fun a => f a * f a) - pmf_expect q (fun a => f a * f a))
      + 2 * D * Rabs (pmf_expect p f - pmf_expect q f).

(* MDP/SampleComplexityBernstein; N := INR (S n), B := ρ * / (1 - γ),
   dev := deviation t reward γ hγ0 hγ1 σ n Y, sv := step_var t reward γ hγ0 hγ1 σ,
   Vh ω := ltv (plugin n Y ω) reward σ γ hγ0 hγ1 *)
Definition bernstein_radius (v L : R) : R := sqrt (2 * v * L / N) + 4 * B * L / (3 * N).
Lemma prob_dev_bernstein (s : X) (v L : R) (hv : sv s ≤ v) (hv0 : 0 < v) (hL : 0 ≤ L)
  : P (abs_ge_event (dev s) (bernstein_radius v L)) ≤ 2 * exp (- L).
Theorem plugin_value_variance_bound (ω : Ω) (L e1 e2 : R) (hL : 0 ≤ L)
  (hdev : forall x, Rabs (dev x ω) ≤ bernstein_radius (sv x) L)
  (he1 : forall x, Rabs (sv x - pmf_variance (plugin n Y ω x (σ x))
                                   (target t reward γ hγ0 hγ1 σ x)) ≤ e1)
  (he2 : forall x, Rabs (Vh ω x - V x) ≤ e2) (s : X)
  : Rabs (Vh ω s - V s)
    ≤ sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B + (sqrt e1 + γ * e2) * / (1 - γ))
      + 4 * B * L / (3 * N) * / (1 - γ).
```

The probabilistic theorem joins `prob_dev_bernstein`, two Hoeffding
events for `e₁` and (a)'s `prob_bad_event` for `e₂`. Its exact constant
is the batch's choice, so it is not stated here.

**Already in Quince.**

- `MDP/SampleComplexity`: `plugin`, `target`, `draw`, `deviation`,
  `deviation_centred`, `draw_between`, `bad_event`, `prob_bad_event`,
  `plugin_value_accurate` (this is `e₂`).
- `PerformanceDifference.simulation`, `backup`, `ltv_abs_bound`;
  `BellmanResidual.disc_expect_abs_bound`.
- `Probability/Hoeffding` (`hoeffding_abs`, `centred_sum`),
  `FiniteUnion`, `measurable_sup_finite`.
- `MDP/OptimalPolicy`, `BellmanOptimal.opt_value`, `MDP/QValues` for
  step 6.

**Obstacles.**

- Bernstein's inequality is absent: section 6's Concentration (c) has a
  hint in [06-probability.md](06-probability.md). Its proposed
  `bernstein` takes the exact variance sum and requires it positive.
  Here the variance can be 0, as at a deterministic transition, so
  this node wants Bernstein with any `v ≥ Σ E Xᵢ²`, `v > 0`. The
  exponent is monotone in `v`, so the section 6 batch should state it
  that way.
- The row says "minimax bound": that covers theorems 1 and 2 (upper)
  and theorem 3 (lower). The row's prerequisites cover only the upper
  bounds. Theorem 3 is a separate far target with no prerequisite in
  the map.
- Theorem 1 needs Markov decision processes (b1) and (b3), which are
  present, for `Q*` and the plug-in optimal rule, which merely exists.
  It also needs the pair form of the total-variance lemma. The row now
  names (b1) and (b3).
- As in Sample complexity (a): `Univalence` and `ExcludedMiddle`, and the plug-in value
  need not be measurable, so bounds hold pointwise off a measurable
  event.
- Numerals: `3` and `4` are available; write a `5` as `4 + 1`.

**Split.** (b1) the one-rule Bernstein bound, steps 1–5, one batch
after Bernstein and the total-variance lemma (a). (b2) `‖Q* - Q̂*‖ ≤ ε'`
(lemmas 2–8), with the pair form of the total-variance lemma. (b3)
theorem 1 with lemma 1's iteration count. (b4) theorem 2 (lemmas 9–14).
(b5) theorem 3, the lower bound.

**Checked against.** Azar, Munos and Kappen (2013), authors'
manuscript, pp. 6–14 (theorems 1–3 and lemmas 1–8, text; pp. 12–13
rendered). Steps 3–4 replace the paper's lemma 4 and are this hint's
suggestion. The statements typechecked at `05b6a89`.

**Landed (b1a)** (2026-10-24). Steps 1–4, in
`MDP/SampleComplexityBernstein`. `PmfVariance` gained `pmf_sd_triangle`
(with `0 ≤ D` as a hypothesis), `pmf_variance_model` and
`pmf_expect_abs_dev_le`. `prob_dev_bernstein` centres the draws as
`g (Y k)` for one `g`, so that `hYi` gives independence, with `K = 2B`
and `v' = N v`. The exponent works because `L D = T²/2 - a·cc/2`, with
`T = a + cc`, `a = √(2LNv)` and `cc = 4BL/3`.
`plugin_value_variance_bound` takes `e₁` and `e₂` as pointwise
hypotheses; their signs follow from the hypotheses at `s`. Next is
(b1b), step 5: the union bound joining `prob_dev_bernstein` at
`v = σ_V(s) + η` with `η > 0`, since Bernstein needs `v > 0`, and so
`plugin_value_variance_bound` restated with the radius at `σ_V + η`,
two Hoeffding events for `e₁` through `pmf_variance_model` (the draws of
`target²` in `[0, B²]` and of `target` in `[-B, B]`), and (a)'s
`prob_bad_event` for `e₂`.

**Landed (b1b)** (2026-10-24). Step 5, in
`MDP/SampleComplexityBernsteinUnion`. `SampleComplexityBernstein` gained
`plugin_value_variance_bound_at`, the bound for any nonnegative `w` in
place of `σ_V`; `plugin_value_variance_bound` is its instance at `σ_V`.
New `MDP/PluginMean`: `mean_dev g s` is the plug-in mean of `g s` less
the true one, with Hoeffding for it (`prob_abs_ge_mean_dev`, values in
`[lo, hi]`). The
union `union_event η L τ₁ τ₂` joins `bern_event` (radius at `σ_V + η`),
`sq_event` (`mean_dev` of the squared target, in `[0, B²]`) and (a)'s
`bad_event`. The second Hoeffding event of the plan was not needed: the
plug-in mean of the target less the true one is the deviation itself,
so (a)'s `bad_event` at `τ₂` bounds both `e₂ = τ₂/(1 - γ)` and the mean
term of `pmf_variance_model`, giving `e₁ = τ₁ + 2Bτ₂ + η`. Next is (b2),
step 6, with the optimal value: check first whether lemma 2's two
policies, `π*` and the plug-in optimal `π̂*`, are both decision rules,
so that this file's per-rule bounds apply along each without the pair
form of the total-variance lemma.

**Landed (b2a)** (2026-10-24). Step 6 without probability, for any two
models `t` and `u`, in `MDP/OptimalSimulation` and
`OptimalVarianceBound`. The pair form of the total-variance lemma is
not needed: lemma 2 in value form compares `V*_u - V*_t` with the
discounted sums, under `u`, of `pair_dev V*_t x a` (the difference of
the two models' `act_value` at the fixed `V*_t`) along a rule `σt`
greedy for `V*_t` (below, `ltv_greedy_sim`) and a rule `σu` greedy for
`V*_u` (above). Both come from `bellman_residual` at `W = V*_t`; the
greedy rules merely exist, and `≤` is an HProp. `rule_dev_variance_bound` is
(b1a)'s argument for any rule, model and fixed `W`, ending in bound
(17) for `u` along that rule. `opt_value_variance_bound` takes, at every
pair, the deviation within the radius at `w x a`, `w x a` within `e₁`
of `u`'s variance of `r + γ V*_t`, and the deviation at most `τ`, which
gives `e₂ = τ/(1 - γ)` through `opt_value_close`. Next is (b2b), the
probability with `u` the plug-in model: the per-pair events at the
fixed `V*_t`, which needs `PluginMean.mean_dev` and Bernstein
(`prob_dev_bernstein`'s proof) at a pair `(x, a)` rather than at
`(x, σ x)`, the identity of `pair_dev` with the plug-in mean of
`r(x, a, ·) + γ V*_t` less the true one (by linearity of `pmf_expect`),
`e₁ = τ₁ + 2Bτ` through `pmf_variance_model`, and the union over the
pairs, finite by Coq-HoTT's `finite_sigma`.

**Landed (b2b)** (2026-10-24). The probability with `u` the plug-in
model, in `MDP/PluginMean`, `PairBernstein`, `OptimalTarget` and
`OptimalSampleComplexity`. `PluginMean` now states its lemmas at a pair
(`pair_mean_dev g x a`, Hoeffding as `prob_abs_ge_pair_mean_dev`), and
`mean_dev`'s are their instances at `(s, σ s)`. `PairBernstein`'s
`prob_pair_mean_dev_bernstein` is Bernstein for `|g| ≤ K` and variance at
most `v`; `prob_dev_bernstein` is its instance, which took 80 lines out
of `SampleComplexityBernstein`. `opt_target_bound` bounds
`r + γ V*_t` by `B` through `greedy_ltv` and `ltv_abs_bound`, and
`pair_dev_target` writes `pair_dev` at `V*_t` as the difference of the
two models' means of that target (`pmf_expect_plus`, `pmf_expect_scal`),
which `pair_dev_plugin` reads as the plug-in mean. The union `opt_union_event`
runs over `{x : X & A x}`, a local instance by `finite_sigma`, and
`plugin_opt_value_bernstein` applies `opt_value_variance_bound` off it
with `e₁ = τ₁ + 2Bτ + η`. Next for (b): theorem 1's parameters, as
plain real arithmetic. With `M` pairs, set each of the three sums to
`δ/3`, so that `L = log(6M/δ)`. The Hoeffding exponents give
`τ₁ = B²√(L/(2N))` and `τ = B√(2L/N)`. Take any `η > 0`, then show the
bound is at most `c β^{3/2} √(L/N)` for `N ≥ c' β L` (the paper's
lemma 8, p. 14). Then `‖Q̂* - Q_k‖ ≤ γ^k β` (lemma 1, p. 8) gives the
iteration count.

**Landed (b3a)** (2026-10-24). The parameters, in `MDP/SampleBudgetBound`
(the real arithmetic), `SampleBudgetLevel` (`budget_level`, `sq_radius`,
`dev_radius`, `var_slack`) and `OptimalSampleBudget`. The Hoeffding
exponents at the radii are `-L` (`sq_exponent_radius`,
`hoeffding_exponent_radius`) and `fsum_level` makes each sum `δ/3`, so
`prob_budget_event` bounds the union by `δ`; `budget_level_pos` needs one
state, which gives a pair through `inh`. The paper's `ε'` keeps two
lower-order terms for every `n`; `budget_bound_le` instead assumes
`β³L ≤ N` and bounds the four terms through `k = β^{3/2}√(L/N) ≤ 1`,
with the constant 10 for the paper's 2. `opt_value_budget` packages the
event, its probability `≥ 1 - δ` and `‖V*_u - V*_t‖ ≤ ε`. Next for (b):
the iterates. `Topology/Contraction` has no a-priori bound
`d(fᵏx, x*) ≤ γᵏ d(x, x*)` (only `iter_tail_le` and `banach_iter_lim`);
add it, apply it to `bellman_max_op` (`MDP/BellmanOptimal`) or
`bellman_q` (`MDP/QValues`) on the plug-in model from `0`, where
`‖V̂*‖ ≤ B`, and take `k` with `γᵏ B ≤ ε/2`.

**Landed (b3b)** (2026-10-24). `Topology/Contraction`'s `iter_fixed_dist`
is the a-priori bound, and `MDP/SampleBudgetIterates` applies it to
`bellman_max_op` from `0` (`value_iterate_dist`, with
`opt_value_abs_bound` from `greedy_ltv` and `ltv_abs_bound`).
`pow_le_of_count` turns `k ≥ ln(1/c)/ln(1/γ)` into `γᵏ ≤ c` through
`ln_pow`, and `value_iterate_budget_count` gives `2ε` on (b3a)'s event.
What remains of (b): theorem 1 in the action values (`MDP/QValues`'
`bellman_q` and `opt_q`, where `Q̂* - Q*` adds `pair_dev` at `V*_t` to
`γ P̂ (V̂* - V*)`), policy iteration (lemma 1's second half, p. 8),
theorem 2 (lemmas 9 and 10, p. 15) and theorem 3.

**Landed (b3c)** (2026-10-24). `MDP/SampleBudgetQIterates`, with
`opt_q_close` in `OptimalSimulation` and `dev_radius_le` in
`SampleBudgetLevel`, so that no file passes the line guideline.
`opt_q_close` writes `Q*_u - Q*_t` through `opt_q_act_value` as
`act_value_dist` at `V*_u, V*_t` plus `pair_dev` at `V*_t`;
`pair_dev_off_budget` reads the pair deviation off (b3a)'s event, and
`dev_radius_le` bounds the radius by `ε` from `100ρ²β³L ≤ ε²N` and
`β ≥ 1`. `q_iterate_dist` is `iter_fixed_dist` for `bellman_q` with
`opt_q_abs_bound`; `q_iterate_budget(_count)` gives `3ε`, and the
count of iterations is `SampleBudgetIterates.iterate_count_le`, shared
with `value_iterate_budget_count`. What remains of (b): policy
iteration (lemma 1's second half, p. 8), theorem 2 (lemmas 9 and 10,
p. 15) and theorem 3. For policy iteration, take any sequence of rules
with `σ_{k+1}` greedy for `ltv σ_k` (`IsGreedy`; greedy rules merely
exist, so the sequence is a hypothesis): `ltv σ_{k+1} ≥ T(ltv σ_k)`
from `greedy_improves` and the monotonicity of `bellman_op`, so
`0 ≤ V* - V^{σ_{k+1}} ≤ γ‖V* - V^{σ_k}‖`, then `qvalue` against
`opt_q` gains one more `γ`.

**Landed (b3d)** (2026-10-24). `MDP/SampleBudgetPolicyIteration`.
`IsPolicyIteration σ` asks each `σ (S k)` to be greedy for
`ltv (σ k)`. `greedy_ltv_ge` is `T V^σ ≤ V^τ` (`amax_at`,
`ltv_bellman`, `bellman_op_mono`, `greedy_improves`), so
`policy_iteration_step` gives `‖V^τ - V*‖ ≤ γ‖V^σ - V*‖` through
`amax_dist` and `act_value_dist`; `policy_iteration_value` is
`2γᵏB` and `policy_iteration_q` one more `γ`. `SampleBudgetQIterates`
now states the event once, as `opt_q_budget` (`Q̂*` within `2ε` of
`Q*`), and both `q_iterate_budget` and `policy_iteration_budget` start
from it. What remains of (b): theorem 2 (p. 7: `‖Q* - Q^{π_k}‖ ≤ ε`
for `π_k` greedy for `Q_k`, with budget of order `β³N log(N/δ)/ε²`
for `ε < c'√(β/(γ|X|))`), through corollary 1 (p. 8, after Singh and
Yee 1994; its statement not yet read) and lemmas 9 to 14 (pp. 15–18,
lemma 12 being Weissman et al.'s `L¹` bound for the empirical
distribution), and theorem 3, the lower bound (pp. 20–25). The cheap
bound for a greedy rule, `‖V* - V^π‖ ≤ 2γ‖Q - Q*‖/(1-γ)`, would give
`β⁵` in place of `β³`; split theorem 2 so that a first batch states
corollary 1 and lemma 10 without probability.

**Landed (b4a)** (2026-10-24). `MDP/GreedyQLoss` and `RuleSimulation`.
Corollary 1 (p. 9) is `‖Q̂^{π_k} - Q̂*‖ ≤ 2γᵏβ²` and the same for the
values, `π_k` greedy for the `k`th iterate; the paper takes it from
lemma 1 and Singh and Yee. `IsGreedyQ W σ` asks `σ s` to maximize
`W (s, ·)`; `greedy_q_gap` (`amax_le`, `coord_le_sup_dist`) and
`act_value_dist` give `d ≤ 2‖W - Q*‖ + γd` for `d = ‖V^σ - V*‖`, so
`greedy_q_value` is `2‖W - Q*‖/(1 - γ)`, and `q_iterate_greedy_value`
and `_q` instantiate `W` with `q_iterate` (`2γᵏBβ`, the paper's at
`ρ = 1`). Lemma 10 (p. 15) is `RuleSimulation`: `kernel_dev W s a` is
`E_u W - E_t W`, `pair_dev_split` moves the pair deviation from `V^σ_t`
to `V*_t`, `ltv_sim_split` and `qvalue_sim_split` are the identities,
and `ltv_sim_bound` and `qvalue_sim_bound` the two-sided bounds
`γd/(1 - γ)` for `|kernel_dev (V^σ_t - V*_t)| ≤ d` at every pair; the
Q-form's main term is `qsim_main`. The paper's statement writes
`(P - P̂)` where the first line of its proof gives `(P̂ - P)`; the
bounds after it are two-sided, so nothing depends on it. What remains
of theorem 2: lemma 9 (a triangle inequality at `Q̂*` and `Q̂^{π_k}`),
lemma 11 (Bernstein for the main term with the plug-in variance of
`Q̂^{π_k}`, through lemmas 5 and 7), lemmas 12 and 13 (the kernel
deviation of `V* - V^{π_k}`, which depends on the samples through
`π_k`, hence Weissman et al.'s `L¹` bound, p. 16), and lemma 14 with
theorem 2 (pp. 17–18). A route around lemma 12: a union bound over the
finitely many rules, Hoeffding for each fixed `V* - V^σ` at each pair,
at the price of `|X| log |A|` in place of `|X|` inside the logarithm;
`Combinatorics/FiniteClosure`'s `finite_forall` makes the rules `Finite`.

**Landed (b4b)** (2026-10-24). `MDP/RuleDevUnion`, the route above.
Hoeffding needs a range of positive width, so `rule_scale σ` is
`‖V^σ_t - V*_t‖` or `1` where that is `0`, chosen by
`R_decidable_paths`; the event `rule_dev_event τ σ p` is the plug-in
mean of `V^σ_t - V*_t` off by `τ` times the scale, each of probability
at most `2exp(-Nτ²/2)` whatever the scale, and `rules_bad_event` is the
union over `DecRule * {x & A x}`. Off it, `rules_kernel_dev` bounds the
kernel deviation by `τ‖V^σ_t - V*_t‖` (where the distance is `0` the
deviation is `0`), and `rules_ltv_sim` and `rules_qvalue_sim` are
lemma 10 with `d = τ‖V^σ_t - V*_t‖` for every rule at once. The factor
is in values, where the paper's lemma 13 has `‖Q* - Q^{π_k}‖`. Next
for theorem 2: lemma 11, the main term `Du σ (pair_dev V*_t ∘ σ)` of
lemma 10 for the random rule; the per-pair Bernstein events at `V*_t`
are (b2b)'s, for a fixed function, so only the sum along `σ` with the
plug-in variance (lemma 7, as in (b1a)) is new. Then lemma 14 solves
`d ≤ c + γτd/(1 - γ)` for `d = ‖V^{π_k}_t - V*_t‖` once
`γτ < 1 - γ`.

**Landed (b4c)** (2026-10-24). `MDP/RuleLossBound`. Lemma 11 (p. 16)
is `rule_main_bound`: `rule_dev_variance_bound` along any `σ` with
`W = V*_t` and `e₂ = g + τ/(1 - γ)`, `g ≥ ‖V^σ_u - V*_u‖`, since
`|V^σ_u - V*_t| ≤ g + |V*_u - V*_t|` (`opt_value_close`); so the
variance moves from `V*_t` to `V^σ_u` in one step, where the paper goes
through `Q̂*`. `var_dev_bound L e₁ e₂` names the bound.
`rule_loss_bound` is lemma 14 (p. 17) in values, by `le_solve_linear`
(`d ≤ a + κd`, `κ < 1`). `OptimalSampleComplexity` now states the
three facts off its union as `opt_union_dev`, `opt_union_close` and
`opt_union_var`. Off `rule_loss_event` (that union with
`rules_bad_event k`), `plugin_rule_loss` holds for every rule and
`q_iterate_rule_loss` for the rule greedy for the `m`th plug-in
iterate (`g = 2γᵐB/(1 - γ)`); `prob_rule_loss_event` adds the two
probability bounds. What remains of theorem 2: choose `L`, `τ₁`, `τ`,
`η` as in (b3a) and `k = √(2L'/N)` with `L'` for the rules, bound
`var_dev_bound` by `c√(β³L/N)` once `N` is large (`SampleBudgetBound`),
make `γk/(1 - γ) ≤ 1/2`, and pass to Q-values by one step of `t`
(`‖Q^σ - Q*‖ ≤ γ‖V^σ - V*‖`).

**Landed (b4d)** (2026-10-24). `MDP/RuleSampleBudget`, the plan above.
`rule_budget_event δ` is `rule_loss_event` at (b3a)'s radii for
`budget_level (δ/2) = ln(12M/δ)` and at `k = √(2L'/N)`, `L' =
rule_level δ = ln(4K/δ)`; `prob_rule_budget_event` is `δ/2 + δ/2`.
Off it, `rule_factor_le` (`N ≥ 8γ²β²L'`) makes the factor at most `2`
(`half_factor_le`), `var_dev_bound_shift` and `shift_le` (`N ≥ β³L`)
put the main term within `c₀ + 2g`, and `budget_bound_le` is `c₀`, so
`greedy_iterate_level` gives `4·10ρβ^{3/2}√(L/N) + 12γᵐρβ²`;
`greedy_iterate_budget` and `_count` (with `pow_le_of_count`) give
`2ε` in values and, by `act_value_dist`, in Q-values. Theorem 2's
statement (p. 7) has `ε < c'₁√(β/(γ|X|))` to fold the second condition
on `N` into the budget; here both stay hypotheses, and `L'` is of
order `|X| log |A| + log(M/δ)`. What remains of (b): theorem 3, the
lower bound (stated p. 7, proved from p. 18).

**Split of theorem 3** (2026-10-28). (b5a) the two-point step for one
pair, (b5b) the class of MDPs and lemma 16 at its parameters, (b5c)
lemma 17 and theorem 3. The paper's lemma 15 bounds `P₀(E₂)` by
Chernoff with `KL(p + ε‖p)` where the event is a lower deviation of the
success count, and its lemma 17 reduces any algorithm to one reading
each pair's own samples by an informal independence remark (footnote
8, p. 23). So (b5a) replaces lemmas 15 and 16's likelihood ratio by Le
Cam's two-point bound through the Hellinger affinity, which needs no
concentration, and (b5c) must model the algorithm.

**Landed (b5a)** (2026-10-28). `Probability/BernoulliHistory`: `hist t`
(the `t`-fold product of `Bool`), `hist_mass p t`, `hist_space`, and
`affinity p q = √(pq) + √((1-p)(1-q))` with `hist_affinity_sum` (the
square roots of the mass products sum to `ρᵗ`). `Probability/TwoPointBound`:
`two_point` (`ρᵗρᵗ ≤ 2 (P_p (not A) + P_q A)`, by `mean_sqrt_le` at
`μ = 2`, `ν = ρᵗ` at each history, with no division),
`affinity_lower` (`1 - two_point_rate p q ≤ ρ` for `0 < p ≤ q < 1`,
from `2(1 - ρ) = (√q - √p)² + (√(1-p) - √(1-q))²`), `two_point_exp`
(`exp (-4t h) ≤ 2 (…)` for `h = two_point_rate p q ≤ 1/2`, through
`exp_neg_two_le`), `two_point_estimate` and `two_point_one_misses`
(an estimator `f` of the histories, `miss f c ε` its misses by more
than `ε`, one of the two laws with probability at least
`exp (-4th)/4` when `c₀ + 2ε < c₁`). `Bool`'s `Finite` instance moved
to `Combinatorics/FiniteSumTypes` with `fsum_bool`.

Next, (b5b). With `p = (4γ - 1)/(3γ)` (so `1 - p = (1 - γ)/(3γ)`,
`1 - γp = 4(1 - γ)/3`) and `α = 2(1 - γp)²ε/γ²`, the rate
`α²(1/p + 1/(1 - p - α))/8` is of order `(1 - γ)³ε² = ε²/β³`, the
paper's (30) with its own constants, once `ε` is small enough that
`α ≤ (1 - p)/2`. The values `γ/(1 - γp)` are closed forms from the
Bellman equation of the three-state chain; `γ/(1 - γ(p + α)) -
γ/(1 - γp) = γ²α/((1 - γp)(1 - γp - γα)) > γ²α/(1 - γp)² = 2ε`.
Whether the chain is built as a Quince `Mdp` or its value is taken as
the fixed point of the scalar equation `v = 1 + γ(p v)` is (b5b)'s
first decision: lemma 16 needs only the two numbers `Q*`.

**Landed (b5b)** (2026-10-28). `MDP/HardChain`: `pmf_two`, the class
(`hc_state` = start states, then a rewarding and an absorbing state per
pair; `hc_trans`, `hc_reward` paying `1` from a rewarding state),
`hc_value_fixed` and `hc_opt_value` (by `opt_value_unique`), and
`hc_opt_q` (`opt_q (hc_start s; a) = γ/(1 - γp(s, a))`, through
`opt_q_act_value`). `MDP/HardChainRate`: `hard_p`, `hard_alpha`, for
`1/2 ≤ γ < 1`, `0 < ε`, `256ε(1 - γ) ≤ 1`: `hard_gap`
(`γ/(1 - γp₀) + 2ε < γ/(1 - γp₁)`, proved as the polynomial
`γd - (γ + 2εd)v > 0` so that `field_paths` needs no hypothesis),
`hard_rate_le` (`two_point_rate p₀ p₁ ≤ 256ε²(1 - γ)³`, from
`α ≤ 18(1 - γ)²ε`, `1/p₀ ≤ 3/2` and `1 - p₁ ≥ (1 - γ)/4`) and
`hard_lemma16` (lemma 16 for the class, with `opt_q` of the two chains,
at `exp(-1024tε²(1 - γ)³)/4`). A local `nonzero` tactic closes
`field_paths`' side conditions, where `4` reads as `2 * 2`.

Next, (b5c): lemma 17 and theorem 3. It needs a model of a sampling
algorithm: the order of the pairs it samples may depend on the draws
so far, and its output on all of them. The paper's reduction to
algorithms reading each pair's own draws is informal (footnote 8,
p. 23); a non-adaptive allocation (the counts `T_z` fixed in advance,
`Σ T_z ≤ T`) is the case that follows from (b5b) by independence of
the pairs' histories, and is a first sub-row if the adaptive one is
too large.

**Split of (b5c)** (2026-10-28). (b5c1) lemma 17 for counts fixed in
advance, (b5c2) theorem 3 for them, (b5c3) adaptive counts. The paper's
proof of lemma 17 has a gap besides footnote 8: lemma 16 gives, for each
pair, one of `M₀`, `M₁` failing with probability `δ`, and which one may
depend on the pair, while the product step needs one model for all of
them. (b5c1) takes the `2^N` models that choose `p₀` or `p₀ + α` per
pair (still MDP/HardChain's class, whose `p` is per pair) and averages
over them, as in Assouad's lemma; the estimator may then read every
pair's draws.

**Landed (b5c1)** (2026-10-28). `Combinatorics/FiniteProduct`: `fprod`
(`fsum` in the multiplicative monoid), `fprod_ext`, `fprod_equiv`,
`fprod_unit`, `fprod_one`, `fprod_mult`, `fsum_fprod_fin` and
`fsum_fprod` (the distributive law over the choice functions
`∀x, B x`). `Probability/PairHistory`: `fprod_nonneg_R`, `fprod_le_R`,
`exp_fsum`, `fprod_one_minus_le` (`Π(1 - x) ≤ exp(-Σx)`); `pair_hist t`,
`pair_mass`, `pair_space t p₀ p₁ … m` under `model_law p₀ p₁ m`;
`all_hit` (an `andb`-monoid `fsum`) with `all_hit_indicator`.
`Probability/PairAverage`: `mass_max` and `mass_max_sum` (`Σ_v max(P₀ v, P₁ v) ≤ 2 - exp(-4sh)/2`,
from `two_point_exp` at the event where `P₁` is larger); `pair_average_hit`
(the average over the models of `P_m(all hit)`, with weight
`fprod (λ _, /2)`, at most `Π_z (1 - exp(-4t_z h)/4)`: sum over the
models first by `fsum_swap` and `fsum_fprod`, at most one law hits each
pair, then `fsum_fprod` over the histories) and `pair_hit_bound`.
`MDP/HardChainPairs`: `hard_model m`, `hard_target m z` (its `opt_q` at
`hc_start`), and `hard_lemma17`: if every model has every pair hit
with probability at least `1 - δ`, then
`1 - δ ≤ exp(-Σ_z exp(-1024 t_z ε² u³)/4)`.

Next, (b5c2). With `c = 1024ε²u³`, `exp(-ct) ≥ exp(-cξ)(1 - t/ξ)` for
`t ≥ 0`, `ξ > 0` (for `t ≤ ξ` by monotonicity, else the right side is
negative), so `Σ_z exp(-ct_z) ≥ exp(-cξ)(N - T/ξ)`, `N = fcard (S × A)`
(by `fsum_const`), `T = Σ_z t_z`. If `T ≤ Nξ/2`, then
`1 - δ ≤ exp(-N exp(-cξ)/8)`; with `-ln(1 - δ) ≤ 2δ` for `δ ≤ 1/2`
(`Analysis/ProductBounds.ln_one_minus_bound` may serve) this gives
`exp(-cξ) ≤ 16δ/N`, so `T > N ln(N/(16δ))/(2c)` for every correct
algorithm: theorem 3's form with constants of its own.

**Landed (b5c2)** (2026-10-28). `MDP/HardChainBound`:
`exp_count_lower` (`exp(-cξ)(1 - x/ξ) ≤ exp(-cx)`),
`fsum_exp_count_lower`, and `hard_theorem3`: for `0 < δ ≤ 1/2` and
`0 < N`, an algorithm with counts `t` fixed in advance, correct with
probability `1 - δ` on every model, has
`N ln(N/(16δ))/(2·1024ε²u³) ≤ Σ_z t_z`. The case `T = 0` is separate
(every exponential is `1`, so `N ≤ 8δ` and the logarithm is negative);
otherwise `ξ = 2T/N`. Theorem 3 is stated on printed p. 7 (rendered),
with `T = ⌈β³N/(c₁ε²) log(N/(c₂δ))⌉`.

Next, (b5c3): counts the algorithm chooses as it samples. A model: an
algorithm is a decision tree whose node, after the draws so far, names
the next pair to draw from, with `T` draws in all; its output reads the
whole record. The reduction to (b5c1) is not the paper's footnote 8 (an
informal independence remark): the standard route draws, for every
pair, a stack of `T` draws in advance (a `pair_hist` with `t z = T`),
and lets the algorithm read the top of pair `z`'s stack at its `k`-th
visit to `z`; the averaged bound then needs the hits of the pairs it
visits few times, whose number now depends on the draws. Check before
planning whether Le Cam's bound in (b5a) extends to a stopping time,
or whether a sub-row with a bound on `E[T_z]` is the honest statement.

**Split of (b5c3)** (2026-10-28). (b5c3a) adaptive algorithms with
the bound `T ≥ N ln(1/(4δ))/(2048ε²u³)`, (b5c3b) the `ln N` factor for
them. Le Cam's bound of (b5a) does extend to a random number of draws,
but through the expected count: the Hellinger affinity no longer
multiplies, so (b5c3a) bounds it below by Jensen's inequality,
`Σ_w P(w) exp(L(w)/2) ≥ exp(E_P[L]/2)`, `L` the record's log
likelihood ratio, and `E_P[L] ≥ -χ² E_P[T_z]` draw by draw (from
`ln x ≥ 1 - 1/x`). The per-pair bounds compare `m₀` (all pairs at
`p₀`) with `m_z` (pair `z` alone moved), all under `m₀`, so the
expected counts add up to `T`; Jensen over the pairs then gives
`exp(-cT/N) ≤ 4δ`. The averaged product bound of (b5c1), which gives
the `ln N`, needs the pairs' hits independent, and an adaptive
algorithm's are not.

**Landed (b5c3a)** (2026-10-28). `Probability/AdaptiveHistory`:
`sampler Z` (`forall k, hist k -> Z`), `adapt_mass q sel t`,
`adapt_space`, `visits sel z t w`, `mean_visits`, `visits_sum` and
`mean_visits_sum` (both `INR t`). `Probability/MassTwoPoint`:
`mass_two_point` (any two finite laws), `exp_mean_le` (Jensen, from
`Exp.exp_tangent`), `chi2`, `draw_log_ratio`.
`Probability/AdaptiveTwoPoint`: `log_ratio`, `chi_cost`,
`mass_log_ratio`, `log_ratio_mean`, `adapt_affinity`,
`adapt_two_point` and `adapt_two_point_estimate`.
`MDP/HardChainAdaptive`: `all_low`, `only_high z`,
`chi_cost_only_high`, `hard_chi2_le` (`χ² ≤ 8h ≤ 2048ε²u³`),
`hard_target_eq`, `hard_adaptive_lemma16` and
`hard_adaptive_theorem3`. Its hypothesis bounds each pair's miss
by `δ`; correctness at every pair at once implies it.

Next, (b5c3b), if it is to be attempted: under the uniform average over
the `2^N` models the pairs stay independent a posteriori given the
whole record, since the record's likelihood factors over the pairs'
draws; `P(all hit) ≤ E[Π_z max(post_z, 1 - post_z)]`. What is missing
is a lower bound on `Σ_z min(post_z, 1 - post_z)` that holds with high
probability, not only in expectation (Jensen goes the wrong way for
`E[exp(-X)]`). No source read so far proves it.

**Checked against.** Azar, Munos and Kappen (2013), authors'
manuscript hal-00831875v1, pp. 18-24 (section 4.2, lemmas 15-17,
text).

## Policy gradient (b2a′)

**Statements.** Mei, Xiao, Szepesvári and Schuurmans, "On the global
convergence rates of softmax policy gradient methods", arXiv
2005.06392v3:

- Theorem 3, p. 4 (proved on p. 19): with update 1 at `η = 2/5` and
  uniform `π_{θ₁}`, for `t ≥ 1`, `(π* - π_{θ_t})ᵀ r ≤ 5K²/t`, and
  `Σ_{t=1}^T (π* - π_{θ_t})ᵀ r ≤ min {K √(5T), 5K² log T + 1}`.
- Lemma 4, p. 4 (proved on pp. 14–15), second part: the same sum is at
  most `min {√(5T)/c_T, (5 log T)/c_T² + 1}`. The `log` part sums the
  per-step rate. The `√` part sums `δ_t² ≤ (5/c_T²)(δ_t - δ_{t+1})`,
  telescopes, and applies Cauchy–Schwarz.

**Route.** Quince's iterates start at index 0, so the paper's `t` is
`s + 1`, and `bandit_rate_mei` is the paper's first inequality
`δ_s (s + 1) ≤ 5K²`. Quince's start ranks an optimal arm first, which
includes the uniform start.

1. Per step: `bandit_gap_step` with `1 ≤ K π_s(a⋆)`
   (`bandit_iter_pi_lower`) gives `c δ_s² ≤ K² (δ_s - δ_{s+1})` for
   `c = ascent_coef η`.
2. Sum and telescope (`sum_range_telescope`), with `δ_0 ≤ 1` and
   `δ_T ≥ 0` (`bandit_gap_bounds`): `c Σ_{s<T} δ_s² ≤ K²`.
3. Cauchy–Schwarz (`sum_square_le`): `c (Σ_{s<T} δ_s)² ≤ K² T`. At
   `η = 2/5`, `c = 8/25`, so `(Σ δ_s)² ≤ (25/8) K² T ≤ 5K² T`, and
   `abs_le_sqrt` gives `Σ δ_s ≤ K √(5T)`. Quince's smoothness constant 1
   (for the paper's `5/2`) makes the factor `25/8`, not `5`.
4. The harmonic sum from above, new in `Analysis/HarmonicSeries`:
   `1/(k + 2) ≤ ln(k + 2) - ln(k + 1)`, from `ln_le_sub1` at
   `(k + 1)/(k + 2)`, so `Σ_{k<n} 1/(k + 2) ≤ ln(n + 1)`.
5. The `log` bound over the paper's `T = S T'` terms: split off
   `δ_0 ≤ 1` (this term is why the paper's bound ends in `+ 1`), bound
   `δ_{k+1} ≤ 5K²/(k + 2)` by `bandit_rate_mei`, and apply step 4.
6. `Rmin_glb` joins steps 3 and 5.

**Lemmas in build order.**

```coq
(* Analysis/HarmonicSeries *)
Lemma harmonic_ln_upper (n : nat)
  : sum_range (fun k => / INR (S (S k))) n ≤ ln (INR (S n)).

(* MDP/BanditRegret: the context of BanditRanked's section Ranked *)
Local Notation δ s := (bandit_gap l r astar (bandit_iter l r η θ1 s)).
Local Notation K := (INR (length l)).
Lemma bandit_gap_step_ranked (s : nat)
  : ascent_coef η * (δ s * δ s) ≤ K * K * (δ s - δ (S s)).
Theorem bandit_gap_sq_sum (T : nat)
  : ascent_coef η * sum_range (fun s => δ s * δ s) T ≤ K * K.
Theorem bandit_regret_sq (T : nat)
  : ascent_coef η * (sum_range (fun s => δ s) T * sum_range (fun s => δ s) T)
    ≤ K * K * INR T.

(* at η = 2 / (4 + 1), the context of bandit_rate_mei *)
Theorem bandit_regret_sqrt (T : nat)
  : sum_range (fun s => δ s) T ≤ K * sqrt ((4 + 1) * INR T).
Theorem bandit_regret_log (T : nat)
  : sum_range (fun s => δ s) (S T) ≤ (4 + 1) * (K * K) * ln (INR (S T)) + 1.
Corollary bandit_regret_mei (T : nat)
  : sum_range (fun s => δ s) (S T)
    ≤ Rmin (K * sqrt ((4 + 1) * INR (S T))) ((4 + 1) * (K * K) * ln (INR (S T)) + 1).
```

**Already in Quince.**

- `BanditAscent`: `bandit_gap_step`, `bandit_gap_bounds`,
  `ascent_coef`, `ascent_coef_bounds`, `bandit_iter`, `bandit_update`.
- `BanditRanked`: `bandit_iter_pi_lower`, `bandit_arms_ge_one`,
  `bandit_rate_ranked`, `bandit_rate_mei`.
- `Analysis/SquareSums.sum_square_le` (Cauchy–Schwarz for
  `sum_range`), `AbelSummation.sum_range_telescope`,
  `RangeSum.sum_range_le`, `fold_range_shift`.
- `Analysis/HarmonicSeries.harmonic_ln` (the lower bound) and
  `ln_succ_step`; `Analysis/Ln` (`ln_le_sub1`, `ln_div`, `ln_1`);
  `Analysis/Sqrt.abs_le_sqrt`; `Reals/MinMax.Rmin_glb`.

**Obstacles.**

- Numerals: `5` is `4 + 1`, and `2/5` is `2 / (4 + 1)`, as in
  `bandit_rate_mei`. `25/8` need not appear: compare `c (Σδ)²` with
  `K² T` and multiply out.
- `ExcludedMiddle` and `Funext` come with `BanditAscent`'s section.
- `T = 0`: the `√` bound reads `0 ≤ 0`, and the `log` bound is stated
  over `S T` terms, so `ln (INR (S T))` is never `ln 0`.

**Split.** One batch: `harmonic_ln_upper` in `Analysis/HarmonicSeries`,
and `MDP/BanditRegret`.

**Landed** (2026-10-28), as listed, plus `ln_succ_lower` in
`HarmonicSeries`. The numerals are `5` and `2 / 5`, as in
`bandit_rate_mei`; `fold_range_shift` on a real sum needs Hierarchy's
`Monoid` and `Ring` imported, and `ltac:(linarith)` inside a term fails
where an `assert ... by linarith` works.

**Checked against.** Mei et al., arXiv 2005.06392v3, p. 4 (theorem 3
and lemma 4, text and rendered page), pp. 14–15 and 19 (proofs, LaTeX
source and rendered p. 19). The statements typechecked at `05b6a89`.

## Policy gradient (b2c2c′)

**Statements.** Mei et al., arXiv 2005.06392v3:

- p. 5, "Non-unique optimal actions": with several optimal actions,
  the arguments use `Σ_{a* ∈ A*} π_θ(a*)`, the optimal actions' summed
  probability, in place of `π_θ(a*)`.
- Lemma 8, third inequality (equation (260), p. 27; proved on pp.
  28–30): `‖∂V^{π_θ}(μ)/∂θ‖₂ ≥ (SA)^{-1/2} ‖d_ρ^{π*_θ}/d_μ^{π_θ}‖_∞^{-1}
  [min_s Σ_{a ∈ A*(s)} π_θ(a|s)] (V*(ρ) - V^{π_θ}(ρ))`. Here `A*(s)`
  holds the actions attaining `Q*(s, ·)`'s maximum, and `π*_θ` is
  `π_θ` restricted to `A*(s)` and renormalised. The front note says
  version 3 added this generalisation.
- The paper proves lemma 9 and theorem 4 for a unique `a*(s)` only;
  for the summed weight, this node's form of lemma 9 is new.

**Route.** Of (b2c2c)'s files, only `SoftmaxRuleWeight` uses uniqueness
(`huniq`). `SoftmaxLojasiewicz` and `SoftmaxRate` hold for any optimal
rule.

1. The optimal set: `opt_act_ind x a` is 1 when `Vσ x ≤ act_value Vσ x a`
   and 0 otherwise, decided by `Rle_lt_dec` as `adv_zero_ind` is.
   Under `hopt`, the first case means equality.
   `opt_weight θ x` is the summed weight of the listed optimal actions.
2. Any rule choosing optimal actions has value `Vσ`: `Vσ` is a fixed
   point of its Bellman operator (`bellman_op_act_value`), so
   `bellman_fixed_unique` applies. Hence its `softmax_gap` equals
   `σ`'s.
3. Choose the rule with θ. At each `x`, `list_least` (with `f = -π`)
   picks the heaviest optimal listed action. Its weight is at least
   `opt_weight θ x / |acts x|`, by `list_sum_map_le_const`. Applying
   `gap_sq_le` to that rule, with `c / Kt` and
   `Kt = Σ_x |acts x|`, gives the squared Łojasiewicz inequality for
   the summed weight. This replaces the paper's `π*_θ`, so no
   performance difference for stochastic policies is needed. The
   constant is worse than the paper's `1/√(SA)` by up to `√(SA)`.
4. Refactor `SoftmaxRate.softmax_pseudo_rate`: its proof uses `hpc` only
   to call `gap_sq_le`. Make the per-step squared inequality the
   hypothesis (`softmax_pseudo_rate_loj`) and derive the existing
   theorem from it, so the rule may change from step to step.
5. Lemma 9 for the summed weight: an action with limit advantage 0 is
   optimal (`q_lim_act` and `value_lim_rule`), so `adv_zero_ind ≤
   opt_act_ind`, and `zero_share_lim` gives `opt_weight (θ_k) x → 1`,
   eventually above `1/2`. Earlier, `opt_weight ≥ π_k(σ x | x) > 0`.
   Then `nat_pos_lower` and `finite_pos_lower` combine the bounds over
   times and states, as `rule_weight_state` and `rule_weight_lower` do.
6. Theorem 4 from any start: steps 3–5 with `rate_coef γ m (c / Kt)`.

**Lemmas in build order.**

```coq
(* MDP/SoftmaxRate, refactored: the context of section PseudoRate *)
Theorem softmax_pseudo_rate_loj (θ1 : forall s, A s -> R) (m c : R) (hm : 0 < m) (hc : 0 < c)
  (hm1 : m ≤ 1) (hc1 : c ≤ 1) (T : nat)
  (hl : forall k, (k < T)%nat
        -> (gap (th θ1 k) * ((1 - γ) * (m * c))) * (gap (th θ1 k) * ((1 - γ) * (m * c)))
           ≤ n * G (th θ1 k))
  : gap (th θ1 T) * (1 + rate_coef γ m c * INR T) ≤ / (1 - γ).

(* MDP/SoftmaxOptimalWeight: the context of SoftmaxRuleWeight without huniq *)
Definition opt_act_ind (x : X) (a : A x) : R
  := match Rle_lt_dec (Vσ x) (act_value t reward γ Vσ x a) with inl _ => 1 | inr _ => 0 end.
Lemma opt_act_ind_cases (x : X) (a : A x) (i : InList a (acts x))
  : ((opt_act_ind x a = 1) * (act_value t reward γ Vσ x a = Vσ x))
    + ((opt_act_ind x a = 0) * (act_value t reward γ Vσ x a < Vσ x)).
Definition opt_weight (θ : forall s, A s -> R) (x : X) : R
  := list_sum (list_map (fun a => opt_act_ind x a * softmax_weight acts θ x a) (acts x)).
Lemma ltv_optimal_rule (σ' : DecRule (A := A))
  (h : forall x, act_value t reward γ Vσ x (σ' x) = Vσ x)
  : ltv t reward σ' γ hγ0 hγ1 = Vσ.
Lemma softmax_gap_rule (σ' : DecRule (A := A))
  (h : forall x, act_value t reward γ Vσ x (σ' x) = Vσ x) (θ : forall s, A s -> R)
  : softmax_gap t reward acts ne γ hγ0 hγ1 μ σ' θ = gap θ.
Lemma heaviest_optimal (θ : forall s, A s -> R) (x : X)
  : {a : A x & prod (prod (InList a (acts x)) (act_value t reward γ Vσ x a = Vσ x))
                 (opt_weight θ x ≤ INR (length (acts x)) * softmax_weight acts θ x a)}.
(* Kt := fsum (fun x => INR (length (acts x))) *)
Theorem gap_sq_le_weight (θ : forall s, A s -> R) (m c : R) (hm : 0 < m) (hc : 0 < c)
  (hμm : forall x, m ≤ μ x) (hpc : forall x, c ≤ opt_weight θ x)
  : (gap θ * ((1 - γ) * (m * (c / Kt)))) * (gap θ * ((1 - γ) * (m * (c / Kt))))
    ≤ n * G θ.
Lemma adv_zero_optimal (x : X) (a : A x) (i : InList a (acts x)) (h : Al x a = 0)
  : act_value t reward γ Vσ x a = Vσ x.
Theorem opt_weight_eventually (x : X)
  : merely {K : nat & forall k, (K <= k)%nat -> / 2 ≤ opt_weight (th k) x}.
Theorem opt_weight_lower
  : merely {c : R & ((0 < c) * (c ≤ 1) * (forall k x, c ≤ opt_weight (th k) x))%type}.
Theorem softmax_rate_any_weight (m : R) (hm : 0 < m) (hm1 : m ≤ 1) (hμm : forall x, m ≤ μ x)
  : merely {c : R & prod (0 < c)
                     (forall T, gap (th T) * (1 + rate_coef γ m c * INR T) ≤ / (1 - γ))}.
```

Here `Vσ`, `gap`, `G`, `n`, `th` and `Al` are the local notations of
`SoftmaxRuleWeight` and `SoftmaxRate`.

**Already in Quince.**

- `SoftmaxLojasiewicz.gap_sq_le` and `advantage_le_grad`, for any
  optimal rule on listed actions.
- `SoftmaxRate.softmax_pseudo_rate`, `rate_coef`, `gap_step`,
  `softmax_iter`; `BanditAscent.quadratic_recurrence_rate`.
- `SoftmaxVanish.adv_zero_ind`, `adv_zero_cases`, `zero_share_lim`;
  `SoftmaxLimits.adv_lim`; `SoftmaxOptimal.q_lim_act`,
  `value_lim_rule`.
- `SoftmaxRuleWeight.finite_pos_lower`, and `rule_weight_state` and
  `rule_weight_lower` as the models for step 5; `BanditLists`'
  `list_least`, `list_sum_map_le_const`, `nat_pos_lower`.
- `BellmanPolicy.bellman_fixed_unique`,
  `BellmanOptimal.bellman_op_act_value`.

**Obstacles.**

- The optimal set is decided by `Rle_lt_dec`, under the section's
  `ExcludedMiddle`.
- Step 4 edits a present file. `SoftmaxRuleWeight.softmax_rate_any`
  calls `softmax_pseudo_rate` and must still compile.
- Combining merely-bounds over a finite type uses finite choice, which
  `rule_weight_lower` already does; copy its pattern.
- The constants differ from the paper's: `Kt` for `√(SA)`, and Quince's
  `1/μ(x)` weighting in place of the distribution-mismatch coefficient.
  Theorem 4's `16S/(c²(1 - γ)⁶ t)` is not reproduced, as in (b2b).
- `/ 2` and `c / Kt` are fine numerals.

**Split.** One batch: the refactor of `SoftmaxRate`, and
`MDP/SoftmaxOptimalWeight` with steps 1–6. If it runs long, steps 1–4
come first and steps 5–6 follow.

**Checked against.** Mei et al., arXiv 2005.06392v3, p. 5 (the remark,
text and rendered page), p. 27 (lemma 8 with equation (260), rendered),
pp. 28–30 (its proof, LaTeX source); the uniqueness assumption of lemma
9 on p. 30 (text). The statements typechecked at `05b6a89`.

**Landed** (2026-10-28), in two files: steps 1–3 in
`MDP/SoftmaxOptimalSet` and steps 5–6 in `MDP/SoftmaxOptimalWeight`,
as one file ran to 323 lines. `opt_ind` is named `opt_act_ind`, as
`BanditShare` has an `opt_ind`. Added: `opt_act_ind_nonneg`,
`rule_optimal`, `rule_le_opt_weight`, `length_le_total`,
`total_ge_one` and `opt_weight_state`. `softmax_pseudo_rate_loj` omits
`hσ`, which only `gap_sq_le` used. In `adv_zero_optimal`,
`group_eq_of_op_inv` alone closes the goal after the rewrites. In
`SoftmaxOptimalWeight` a local notation for `K` did not match the term
in `total_ge_one`'s statement for `linarith`; `set (Kt := fsum _) in
hK, hl` on the lemmas' own statements works.
