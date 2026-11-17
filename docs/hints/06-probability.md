# Hints: 6. Probability and statistics

Hints for the absent original nodes of section 6 of the
[concept map](../concept-map/06-probability.md); [README.md](README.md)
says what a hint holds. Each hint's "Checked against" paragraph names
the works read and the Quince commit its statements typecheck against,
with their proofs `Admitted` unless a proof is shown. A declaration
marked "proposed" does not exist yet.

## Independence (b)

Ready: every prerequisite is present. The row's existing files prove only
the product formula `E f(X) g(Y) = E f(X) E g(Y)`; this row adds the
double-integral formula for a general `h`.

The work read for this hint and the next seven, to the strong law
(c3), is Durrett, *Probability: Theory and Examples*, 5th edition,
version of January 11, 2019, cited by printed page; its PDF page is the
printed page plus 8.

**Statements.** Durrett, Theorem 2.1.12, first part, p. 48: for
independent `X`, `Y` with distributions `μ` and `ν`, and a measurable
`h : R² → R` with `h ≥ 0` or `E|h(X, Y)| < ∞`,

- (F1) `E h(X, Y) = ∫∫ h(x, y) μ(dx) ν(dy)` for `h ≥ 0`;
- (F2) the same for `E|h(X, Y)| < ∞`.

The inner integral is over `μ(dx)`, the outer over `ν(dy)`. The second
part of the theorem, `E f(X) g(Y) = E f(X) E g(Y)`, is present for
integrable `f(X)`, `g(Y)` and is the strong law row (a2) for `f, g ≥ 0`.

Departures, on purpose: (1) `h` is measurable for the product σ-algebra
`measurable_prod` on `R * R`, where Durrett has the Borel sets of `R²`; the
two agree classically, but Quince does not state that, and the rectangles
are what the proof uses. (2) In F1, `h` takes values in `[0, ∞]`; Durrett's
real `h ≥ 0` is the case `of_real ∘ h`. (3) The laws are read in `[0, ∞]`
as `epushforward f (pmeasure P)`, the measure Fubini takes.

**Route.**

1. Pair the variables as `(Y, X)`, `indep_pair x = (g x, f x)`. On a
   rectangle `B × A` its law is `P(Y ∈ B) P(X ∈ A)` by `IndependentRV` and
   `independent_sym`.
2. `Probability/Freezing`'s `law_prod` (section `PairLaw`) turns that into
   the product law on `measurable_prod`, with no choice: its σ-algebra
   `law_measurable` holds the product sets with measurable preimage.
   `measurable_law_map` makes the pair measurable for the product.
3. Change variables along the pair (`lintegral_pushforward`,
   `integral_pushforward`; `integrable_pushforward` for F2), replace its law
   by the product (`lintegral_agree`, `integral_agree`, `integrable_agree`),
   and integrate the second factor inside (`tonelli_l`, `fubini_l`), with
   `exhaustion_finite` for the finite law of `X`.
4. The order `(Y, X)` is why step 3 needs only `tonelli_l` and `fubini_l`:
   integrating over `X`'s law inside, in Durrett's order, is the "`_l`"
   form for this pair. The pair `(X, Y)` would need `tonelli_r` or
   `fubini_r`, which take `HasTrChoice 0 nat`.

**Lemmas in build order.**

L1. The pair and its rectangles: `P((Y, X) ∈ B × A) = P(Y ∈ B) P(X ∈ A)`.
L2. Its law is the product of the laws.
L3 (F1). `E h(X, Y) = ∫ (∫ h(x, y) μ(dx)) ν(dy)` in `[0, ∞]`.
L4 (F2). The same for `h(X, Y)` integrable, and L5 its form with
`expectation`.

```coq
(* in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, measurable f g : X -> R, hfg : IndependentRV P f g;
   mu := pmeasure P; local instances measurable_prod, issigmaalgebra_prod,
   measurable_ennreal *)
Definition indep_pair (x : X) : R * R := (g x, f x).

Lemma indep_pair_rect (B A : R -> HProp) (mB : is_measurable B) (mA : is_measurable A)
  : epushforward indep_pair mu (rect B A) = epushforward g mu B * epushforward f mu A.

Theorem independent_pair_law (E : R * R -> HProp) (mE : measurable_prod E)
  : epushforward indep_pair mu E = prod_measure (epushforward g mu) (epushforward f mu) E.

Theorem independent_lintegral_pair (h : R * R -> ennreal) `{!IsMeasurableMap h}
  : lintegral mu (fun x => h (f x, g x))
    = lintegral (epushforward g mu)
        (fun y => lintegral (epushforward f mu) (fun x' => h (x', y))).

Theorem independent_integral_pair (h : R * R -> R) `{!IsMeasurableMap h}
  `{!IsIntegrable mu (fun x => h (f x, g x))}
  : integral mu (fun x => h (f x, g x))
    = integral (epushforward g mu)
        (fun y => integral (epushforward f mu) (fun x' => h (x', y))).

Corollary independent_expectation_pair (h : R * R -> R) `{!IsMeasurableMap h}
  `{!IsIntegrable mu (fun x => h (f x, g x))}
  : expectation P (fun x => h (f x, g x))
    = integral (epushforward g mu)
        (fun y => integral (epushforward f mu) (fun x' => h (x', y))).
```

Tested by hand: for independent Bernoulli(1/2) `X`, `Y` and `h(x, y) = xy`,
both sides of F2 are `1/4`.

**Already in Quince.**

- `Probability/Freezing`: `law_prod`, `law_measurable`,
  `measurable_law_map` (section `PairLaw`, any map into a product).
  `freeze` is the same computation for a term of an independent sequence
  against a generated σ-algebra; this row is its plain two-variable case.
- `Measure/ChangeOfVariables`: `epushforward`, `lintegral_pushforward`,
  `integral_pushforward`, `integrable_pushforward`.
- `Measure/MeasureAgree`: `lintegral_agree`, `integral_agree`,
  `integrable_agree`.
- `Measure/Tonelli.tonelli_l`, `Measure/Fubini.fubini_l`,
  `Measure/SigmaFinite.exhaustion_finite`,
  `Measure/ProductMeasure.prod_measure`,
  `Measure/SequenceSigma.measurable_pair`.
- `Probability/Independence`: `IndependentRV`, `independent_sym`.

**Obstacles.**

- Universes: run the uniqueness through `law_prod`, not
  `prod_measure_unique`, and integrate with the `_l` forms only
  (`pitfalls.md`, Universes: measures and σ-algebras, section "Generated
  σ-algebras", the entry on `freeze` and `prod_measure_unique`).
- `ExcludedMiddle` and `Univalence` enter through the product measure and
  the integrals; no choice is needed.

**Split.** One session: (b1) is L1–L5, one file
`Probability/IndependentPair.v`. Locator: Theorem 2.1.12, p. 48.

**Checked against.** Durrett, p. 48 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Independence (d)

Ready. The row is two results; (d1) is also section 22's row
The normal family (d3d2c), which states Theorem 2.1.8 alone. Whichever row
lands first, the other should point to its file rather than prove a copy
("One name, one statement", `standards/naming.md`).

**Statements.**

- (F1) Durrett, Theorem 2.1.8, p. 47: `X₁, …, Xₙ` are independent if for
  all `x₁, …, xₙ ∈ (−∞, ∞]`,
  `P(X₁ ≤ x₁, …, Xₙ ≤ xₙ) = Π_{i=1}^n P(Xᵢ ≤ xᵢ)`.
- (F2) Durrett, Theorem 2.1.11, p. 48: if `X₁, …, Xₙ` are independent and
  `Xᵢ` has distribution `μᵢ`, then `(X₁, …, Xₙ)` has distribution
  `μ₁ × ⋯ × μₙ`.

Departures, on purpose. In F1, the variables are the first `n` terms
`f 0, …, f (n − 1)` of a sequence, indexed from `0`. A value `xᵢ = ∞` is
an unselected index of a `FiniteSelection` selection `s`, since
`{Xᵢ ≤ ∞}` is the whole space; so the hypothesis "for every `x : nat -> R`
and every selection `s`" is Durrett's. The conclusion is the same equation
over every family of Borel sets, which is `IndependentRVSeq` restricted to
`N = n`; the corollary for all `n` is `IndependentRVSeq` itself. In F2,
`R`ⁿ is `Fin n -> R` with `measurable_vec`, the vector is `rv_vec f n`, and
`μ₁ × ⋯ × μₙ` is a proposed `vec_prod_measure`, built as `lebesgue_vec` is.

**Route.**

1. (F1) For each `k`, the rays `{f k ≤ t}` and `⊤` form a π-system
   (`ray_system k`); Durrett's proof notes `{X ≤ x} ∩ {X ≤ y} = {X ≤ x ∧ y}`.
2. The hypothesis says that events drawn one from each `ray_system k`
   multiply; for indices from `n` on, take `⊤`. `mutual_generated`
   (`Probability/IndependentGenerated`, Durrett's Theorem 2.1.7, p. 46)
   extends this to the generated σ-algebras.
3. The preimage of a Borel set under `f k` lies in the σ-algebra that
   `ray_system k` generates: `measurable_real_of_le` read at that σ-algebra
   (Durrett cites his Exercise 1.3.1 here).
4. (F2) Define `vec_prod_measure μ n` by recursion through `vec_snoc`, as
   `LebesgueVec.lebesgue_vec` is; `lebesgue_vec` is its case `μ k = λ`.
   Prove it a measure (`ismeasure_prod_measure_sf` with
   `exhaustion_finite`, as `LebesgueVec` does) and the product formula on
   `vec_prod_set B n` by induction (`prod_measure_rect`).
5. The law of `rv_vec f (n + 1)` is the image under `vec_snoc` of the law of
   the pair `(rv_vec f n, f n)`. That pair's law is the product of the two
   laws by `law_prod` (`Probability/Freezing`), whose rectangle hypothesis
   is `generated_block_independent` (`Probability/IndependentSelection`):
   the block `f 0, …, f (n − 1)` against `f n`. The preimage of a
   measurable set under `rv_vec f n` lies in the block's generated
   σ-algebra by `measurable_into_vec` and `measurable_select_term`.
6. Induction on `n`: replace the law of `rv_vec f n` by
   `vec_prod_measure` inside `prod_measure` with `lintegral_agree`, since
   `prod_measure` is a `lintegral` over its first factor.

This route differs from Durrett's proof of F2, which applies the π-λ
theorem once on the boxes `A₁ × ⋯ × Aₙ`. Going one coordinate at a time
reuses `law_prod`, which already handles the universe of the product
σ-algebra; a direct π-λ argument on `Fin n -> R` meets the vector universe
problems the pitfalls file records.

**Lemmas in build order.**

L1. The ray events and the π-system `ray_system k`.
L2. Borel preimages under `f k` lie in the σ-algebra `ray_system k`
generates.
L3 (F1). Theorem 2.1.8 for the first `n` terms; L4 its form for a whole
sequence.
L5. `vec_prod_measure`, a measure when each `μ k` has mass 1.
L6. `vec_prod_measure μ n (Π_{i<n} Bᵢ) = Π_{i<n} μᵢ(Bᵢ)`.
L7 (F2). The law of `(f 0, …, f (n − 1))` is `vec_prod_measure` of the laws.

```coq
(* L1–L4: in a section over Univalence, ExcludedMiddle, HasTrChoice 0 nat,
   IsSigmaAlgebra X, IsProbabilityMeasure P, f : nat -> X -> R,
   hm : forall k, IsMeasurableMap (f k) *)
Definition ray_event (k : nat) (t : R) : X -> HProp := preimage (f k) (ray_le t).
Example ray_event_at (k : nat) (t : R) (x : X) : ray_event k t x = Build_HProp (f k x ≤ t)
  := idpath.
Definition ray_system (k : nat) (V : X -> HProp) : Type
  := (V = ⊤) + {t : R & V = ray_event k t}.
Global Instance ispisystem_ray_system (k : nat) : IsPiSystem (ray_system k).
Lemma generated_ray_system (k : nat) (A : R -> HProp) (mA : is_measurable A)
  : measurable_generated (ray_system k) (preimage (f k) A).
Theorem independent_of_rays (n : nat)
  (h : forall (x : nat -> R) (s : nat -> Bool),
       P (sel_inter (fun k => ray_event k (x k)) s n)
       = sel_prod (fun k => P (ray_event k (x k))) s n)
  (A : nat -> R -> HProp) (mA : forall k, is_measurable (A k)) (s : nat -> Bool)
  : P (sel_inter (fun k => preimage (f k) (A k)) s n)
    = sel_prod (fun k => P (preimage (f k) (A k))) s n.
Corollary independentrvseq_of_rays
  (h : forall x : nat -> R, MutuallyIndependent P (fun k => ray_event k (x k)))
  : IndependentRVSeq P f.

(* L5–L7: in a section over Univalence, ExcludedMiddle *)
Fixpoint vec_prod_measure (mu : nat -> (R -> HProp) -> ennreal) (n : nat)
  : ((Fin n -> R) -> HProp) -> ennreal
  := match n with
     | O => vec_point_mass
     | S n => epushforward vec_snoc (prod_measure (vec_prod_measure mu n) (mu n))
     end.
Example vec_prod_measure_succ (mu : nat -> (R -> HProp) -> ennreal) (n : nat)
  : vec_prod_measure mu (S n)
    = epushforward vec_snoc (prod_measure (vec_prod_measure mu n) (mu n))
  := idpath.
Definition vec_prod_set (B : nat -> R -> HProp) (n : nat) : (Fin n -> R) -> HProp
  := fun y => Build_HProp (forall i : Fin n, B (fin_to_nat i) (y i)).
(* from here also HasTrChoice 0 nat *)
Example lebesgue_vec_two : lebesgue_vec 2 = vec_prod_measure (fun _ => lebesgue) 2
  := idpath.
Theorem ismeasure_vec_prod_measure (mu : nat -> (R -> HProp) -> ennreal)
  (hmu : forall k, IsMeasure (mu k)) (h1 : forall k, mu k ⊤ = 1) (n : nat)
  : IsMeasure (vec_prod_measure mu n).
Theorem vec_prod_measure_rect (mu : nat -> (R -> HProp) -> ennreal)
  (hmu : forall k, IsMeasure (mu k)) (h1 : forall k, mu k ⊤ = 1)
  (B : nat -> R -> HProp) (mB : forall k, is_measurable (B k)) (n : nat)
  : vec_prod_measure mu n (vec_prod_set B n) = prod_range (fun k => mu k (B k)) n.
(* with IsSigmaAlgebra X, IsProbabilityMeasure P, f, hm, hi : IndependentRVSeq P f *)
Theorem independent_vec_law (n : nat) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : epushforward (rv_vec f n) (pmeasure P) E
    = vec_prod_measure (fun k => epushforward (f k) (pmeasure P)) n E.
```

`lebesgue_vec_two` checks by `idpath` that the recursion is
`lebesgue_vec`'s; a session can prove `lebesgue_vec n = vec_prod_measure
(fun _ => lebesgue) n` for every `n` by induction and keep `lebesgue_vec` as
that case. The product in L6 is `prod_range` over `ennreal`, whose `n = 2`
case unfolds to `1 * μ₀(B₀) * μ₁(B₁)` by `idpath`; this example compiled.

**Already in Quince.**

- `Probability/IndependentGenerated.mutual_generated`: π-systems holding
  `⊤`, mutually independent when drawn one from each, stay so on the
  generated σ-algebras. It takes `HasTrChoice 0 nat`.
- `Probability/Independence`: `MutuallyIndependent`, `IndependentRVSeq`;
  `Probability/FiniteSelection`: `sel_inter`, `sel_prod`.
- `Measure/Borel`: `ray_le`, `borel_ray_le`;
  `Measure/MeasurableReal.measurable_real_of_le`.
- `Measure/LebesgueVec`: `lebesgue_vec`, `vec_point_mass`;
  `Topology/CompactBox.vec_snoc`; `Measure/VecSigma.measurable_into_vec`;
  `Measure/ProductSigmaFinite.ismeasure_prod_measure_sf`;
  `Measure/ProductMeasure`: `prod_measure`, `prod_measure_rect`.
- `Probability/IndependentSelection`: `generated_block_independent`,
  `measurable_select_term`; `Probability/Freezing.law_prod`.
- `Statistics/JointDensity`: `rv_vec`, `fin_extend`, `measurable_rv_vec`,
  `prob_rv_vec_box`. `joint_density` there is F2 for variables with
  densities, against Lebesgue measure. `rv_vec` lives in the Statistics
  layer, which `Probability/` may not import; move `rv_vec` and
  `measurable_rv_vec` down to the new Probability file and let
  `JointDensity` import them. The statements were typechecked importing
  `JointDensity` instead.

**Obstacles.**

- `HasTrChoice 0 nat` enters through `mutual_generated` and
  `generated_block_independent` (Dynkin's theorem at every universe).
  State both theorems under it, as `IndependentGenerated` does.
- L2 is where the universes bite: show the preimage is in the generated
  σ-algebra set by set, as its own lemma (`pitfalls.md`, Universes:
  measures and σ-algebras, "Generated σ-algebras", the entry on
  `measurable_real_const`). L5–L7 meet the vector entries of the same file
  ("Vectors and `lebesgue_vec`"): prove the successor case first, and
  unfold through `lintegral_pushforward` and `tonelli_l` as that entry says.
- `IndependentGenerated` asks `⊤` in each π-system; `ray_system` holds it,
  so (d3d2b) of section 22, which drops that hypothesis, is not needed.

**Split.**

- (d1), Theorem 2.1.8 (p. 47): L1–L4, one file
  `Probability/IndependentRays.v`. This is section 22's (d3d2c).
- (d2), Theorem 2.1.11 (p. 48): L5–L6 in `Measure/VecProduct.v`, L7 and
  the move of `rv_vec` in `Probability/IndependentVector.v`. If L5–L7 do
  not fit one session, L5–L6 go first as (d2a) and L7 follows as (d2b).

**Faults in the source.** None found in these statements.

**Checked against.** Durrett, pp. 47–48 (rendered pages), p. 46 (page text).
The Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Independence (e)

Blocked on Independence (b), not on (d) as the row says: Durrett's proof
of Theorem 2.1.15 cites Theorem 2.1.12, which is row (b); in Quince, (b)
reaches 2.1.12 through `law_prod`, without (d)'s Theorem 2.1.11. The row's
"over (d)" should read "over (b)". Durrett's proofs are complete, so this
section is short.

**Statements.**

- (F1) Durrett, Theorem 2.1.15, pp. 49–50: if `X` and `Y` are independent,
  `F(x) = P(X ≤ x)` and `G(y) = P(Y ≤ y)`, then
  `P(X + Y ≤ z) = ∫ F(z − y) dG(y)`, where `dG` means integration against
  the law of `Y` (p. 50).
- (F2) Durrett, Theorem 2.1.16, p. 50: if `X` with density `f` and `Y` with
  distribution function `G` are independent, then `X + Y` has density
  `h(x) = ∫ f(x − y) dG(y)`; when `Y` has density `g`,
  `h(x) = ∫ f(x − y) g(y) dy`.

Departures, on purpose. "Has density `d`" is read as
`P(X ≤ t) = with_density lebesgue d (ray_le t)` for every `t`, Durrett's
definition on rays. The convolution `h` takes values in `[0, ∞]`
(`conv_density`), since it can be infinite on a null set; F2 is stated on
rays, as Durrett's proof concludes it. Quince's `Probability/Density`
record uses Riemann integrals and is not used here.

**Route.** F1 is row (b)'s L5 with `h = rind {x + y ≤ z}`, bounded and
measurable on `R * R`, whose inner integral is the distribution function
of `X` at `z − y`. F2 is row (b)'s L3 with the same indicator times the
density, then `lintegral_translate` to write `F(z − y)` as
`∫_{−∞}^z f(x − y) dx`, and `tonelli_l` to swap the two integrals, which
Durrett's proof does in one line. The second formula of F2 is
`lintegral_agree` against `with_density lebesgue e` and
`lintegral_with_density`.

**Lemmas in build order.**

```coq
(* in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, measurable f g : X -> R, hfg : IndependentRV P f g *)
Definition sum_le_event (z : R) : X -> HProp := fun x => Build_HProp (f x + g x ≤ z).
Example sum_le_event_at (z : R) (x : X) : sum_le_event z x = Build_HProp (f x + g x ≤ z)
  := idpath.
(* L1 (F1) *)
Theorem independent_sum_distribution (z : R)
  : P (sum_le_event z)
    = expectation (law P g) (fun y => distribution_function (law P f) (z - y)).
(* then: d : R -> R measurable, hd : forall t, 0 ≤ d t,
   hf : forall t, mu (preimage f (ray_le t)) = with_density lebesgue d (ray_le t) *)
Definition conv_density (t : R) : ennreal
  := lintegral (epushforward g mu) (fun y => of_real (d (t - y))).
(* L2 (F2, first formula) *)
Theorem independent_sum_density (z : R)
  : mu (sum_le_event z) = lintegral lebesgue (fun t => indicator (ray_le z) t * conv_density t).
(* L3 (F2, second formula) *)
Theorem conv_density_lebesgue (e : R -> R) `{!IsMeasurableMap e} (he : forall t, 0 ≤ e t)
  (hg : forall V, is_measurable V -> epushforward g mu V = with_density lebesgue e V)
  (t : R)
  : conv_density t = lintegral lebesgue (fun y => of_real (d (t - y) * e y)).
```

Tested by hand: for independent uniform `X`, `Y` on `[0, 1]`, both sides
of L1 at `z = 1` are `1/2`, and `conv_density` at `t = 1` is `1`, the peak
of the triangular density.

**Already in Quince.** `Probability/DistributionFunction.distribution_function`,
`Probability/RandomVariable.law`, `Measure/WithDensity`: `with_density`,
`lintegral_with_density`; `Measure/IntegralTranslate.lintegral_translate`;
`Measure/SimpleIntegral.indicator`; and row (b)'s lemmas once landed.

**Obstacles.** `ExcludedMiddle` throughout, as for (b). Measurability of
`{(x, y) : x + y ≤ z}` for `measurable_prod` comes from
`measurable_real_plus` on `fst` and `snd`.

**Split.** One session after (b): (e1) is L1–L3, one file
`Probability/IndependentSum.v`. Locators: Theorems 2.1.15 and 2.1.16,
pp. 49–50.

**Checked against.** Durrett, pp. 49–50 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The strong law of large numbers (a2)

Ready. The row's present files assume every factor integrable; this row
drops that, with expectations in `[0, ∞]`. Durrett's proof goes through
Theorem 2.1.12's double integral (row Independence (b)) and Theorem
2.1.10; the route below avoids both and needs no choice.

**Statements.**

- (F1) Durrett, Theorem 2.1.12, second part, p. 48: for independent `X`,
  `Y` and measurable `f, g : R → R` with `f, g ≥ 0`,
  `E f(X) g(Y) = E f(X) · E g(Y)`.
- (F2) Durrett, Theorem 2.1.13 (a), p. 49: if `X₁, …, Xₙ` are independent
  and `Xᵢ ≥ 0` for all `i`, then `E(Π_{i=1}^n Xᵢ) = Π_{i=1}^n EXᵢ`.

Both are equations in `[0, ∞]` with `0 · ∞ = 0`, which is `ennreal`'s
multiplication (`ennreal_mult_zero_l`). Departures: F1 is stated for the
variables, and functions of them are independent by `independent_compose`;
F2 indexes from `0` and asks the positivity only below `N`, as
`expectation_prod_nonneg` does.

**Route.**

1. A lemma on `ennreal`: for increasing `u`, `v`,
   `sup (uₙ vₙ) = sup u · sup v`, then the same for a finite product. Both
   cases with an infinite factor need `ExcludedMiddle`, as
   `sup_seq_mult_r` does.
2. For each level `m`, the approximants `approx (of_real y) m` are simple
   and bounded, so `E Π_{k<N} approxₘ(gₖ) = Π_{k<N} E approxₘ(gₖ)` holds
   with no integrability of `gₖ`: `expectation_sprod` (F2) and
   `expectation_approx_product` (F1) ask none.
3. Read both sides in `[0, ∞]` (`lintegral_integral` for the bounded
   approximants) and let `m → ∞`. On the left, `lintegral_sup_seq` and
   `is_sup_of_real_cv` with `cv_prod_range`, as in `lintegral_prod_nonneg`.
   On the right, each `lintegral (of_real ∘ gₖ)` is the supremum of the
   approximants' integrals (`lintegral_sup_seq`, `sup_seq_approx`), and
   step 1 exchanges the supremum with the product.

**Lemmas in build order.**

L1. `sup (uₙ vₙ) = sup u · sup v` for increasing `u`, `v` in `[0, ∞]`.
L2. Its finite-product form.
L3 (F1). L4 (F2).

```coq
(* L1, L2: in a section over Funext, ExcludedMiddle *)
Lemma sup_seq_mult (u v : nat -> ennreal) (incu : forall n, u n ≤ u (S n))
  (incv : forall n, v n ≤ v (S n))
  : sup_seq (fun n => u n * v n) = sup_seq u * sup_seq v.
Lemma sup_seq_prod_range (u : nat -> nat -> ennreal) (inc : forall k n, u k n ≤ u k (S n))
  (N : nat)
  : sup_seq (fun n => prod_range (fun k => u k n) N) = prod_range (fun k => sup_seq (u k)) N.
Example prod_range_ennreal_two (a b : ennreal)
  : prod_range (fun k => match k with 0%nat => a | _ => b end) 2 = 1 * a * b
  := idpath.

(* L3, L4: in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P; mu := pmeasure P *)
Theorem lintegral_product_independent (f g : X -> R) `{!IsMeasurableMap f}
  `{!IsMeasurableMap g} (hfg : IndependentRV P f g)
  (hf : forall x, 0 ≤ f x) (hg : forall x, 0 ≤ g x)
  : lintegral mu (fun x => of_real (f x * g x))
    = lintegral mu (fun x => of_real (f x)) * lintegral mu (fun x => of_real (g x)).
Theorem lintegral_prod_independent (g : nat -> X -> R) (hm : forall k, IsMeasurableMap (g k))
  (hi : IndependentRVSeq P g) (N : nat) (hpos : forall k, (k < N)%nat -> forall x, 0 ≤ g k x)
  : lintegral mu (fun x => of_real (prod_range (fun k => g k x) N))
    = prod_range (fun k => lintegral mu (fun x => of_real (g k x))) N.
```

Tested by hand: L1 with `u = 0` and `vₙ = n` gives `0 = 0 · ∞`; L3 with
`E f = ∞` and `g = 0` gives `0 = ∞ · 0`. Both hold only because
`0 · ∞ = 0`.

**Already in Quince.**

- `Probability/IndependentNonneg`: `approx_real_rep`,
  `expectation_approx_product`, `lintegral_product_nonneg` (the integrable
  case of L3, whose proof L3 follows with step 3's right-hand side
  changed); `Probability/IndependentSeqNonneg`: `isrep_approx`,
  `lintegral_prod_nonneg` (the integrable case of L4).
- `Probability/IndependentSeqSimple`: `IsSrep`, `expectation_sprod`,
  `integrable_sprod`; `Probability/IndependentSimple.independent_compose`.
- `Measure/Integral.lintegral_sup_seq`,
  `Measure/SimpleApproximation.sup_seq_approx`,
  `Measure/ExtendedIncreasing.is_sup_of_real_cv`,
  `Analysis/InfiniteProduct.cv_prod_range`,
  `Measure/ExtendedScaling.sup_seq_mult_l`,
  `Measure/SigmaFinite.sup_seq_mult_r` (the model for L1's infinite case).

**Obstacles.** `ExcludedMiddle` for the case split on infinite or zero
suprema in L1. No choice. The old integrable theorems stay; once L3 and L4
land they follow from them, and a session may reprove them that way.

**Split.** One session: (a2x1) is L1–L4, with L1–L2 in
`Measure/ExtendedProduct.v` or appended to `Measure/ExtendedScaling.v`, and
L3–L4 in `Probability/IndependentExtended.v`. Locators: Theorems 2.1.12
and 2.1.13 (a), pp. 48–49.

**Faults in the source.** Durrett's proof of Theorem 2.1.13, p. 49,
writes `E|Xₘ ⋯ Xₙ| = Π_{i=m}^n E|X_k|`: the product's index is `i`, the
factor's `k`. Read `Π_{k=m}^n E|X_k|`. Checked on the rendered page.

**Checked against.** Durrett, pp. 48–49 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The strong law of large numbers (a3)

Short section: Durrett's proof on pp. 56–57 is complete, and
`Probability/VarianceSum` already carries it out except for one step.

**Statement.** Durrett, Theorem 2.2.1, p. 56: if `X₁, …, Xₙ` have
`E(Xᵢ²) < ∞` and are uncorrelated, then
`var(X₁ + ⋯ + Xₙ) = var(X₁) + ⋯ + var(Xₙ)`. Uncorrelated is defined on the
same page: `E(XᵢXⱼ) = EXᵢ EXⱼ` whenever `i ≠ j`, for a family with
`EXᵢ² < ∞` (first given for two variables in Example 2.1.14, p. 49).

**What the row adds.** `VarianceSum`'s section hypothesis `hind`
(pairwise independence) is used only in `expectation_centered_product`,
which needs `E((Xᵢ − μᵢ)(Xⱼ − μⱼ)) = 0`. Durrett's last display on p. 57
derives that from uncorrelatedness by expanding the product. So: put the
proposed `Uncorrelated` hypothesis in `VarianceSum`'s section in place of
`hind`, prove `variance_sum_uncorrelated`, and keep `variance_sum` as its
corollary through `uncorrelated_of_independent` (by `independent_product`).

```coq
(* in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, f, hm, and
   hs : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x) *)
Definition Uncorrelated : Type
  := forall i j, i <> j
     -> expectation P (fun x => f i x * f j x) = expectation P (f i) * expectation P (f j).
Theorem variance_sum_uncorrelated (huc : Uncorrelated) (n : nat)
  : variance P (fun x => sum_range (fun k => f k x) n)
    = sum_range (fun k => variance P (f k)) n.
Lemma uncorrelated_of_independent (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  : Uncorrelated.
```

`Uncorrelated` leaves `EXᵢ² < ∞` to `hs`, where Durrett's definition
includes it. Quince declarations: `Probability/VarianceSum`
(`variance_sum`, `centered`, `expectation_centered_product`,
`integrable_product_squares`), `Probability/MarkovIntegral.variance`,
`Probability/IndependentProduct.independent_product`. One session, one
file edited: (a3x1). No gap or fault found.

**Checked against.** Durrett, pp. 49, 56–57 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The strong law of large numbers (b2)

Ready for the general theorem; the Poisson case needs one sub-node.
Durrett gives Exercise 2.3.19 without a proof, so this is a full hint.

**Statement.** Durrett, Exercise 2.3.19, p. 76: let `Xₙ` be independent
Poisson random variables with `EXₙ = λₙ` and `Sₙ = X₁ + ⋯ + Xₙ`; if
`Σ λₙ = ∞` then `Sₙ/ESₙ → 1` a.s. The Poisson law is not defined in
Durrett near this exercise; Quince's `poisson_mass θ j = e^{−θ} θʲ / j!`
(`Statistics/GammaPoisson`) is the mass function used.

The proof uses only `Xₙ ≥ 0`, `var Xₙ ≤ EXₙ` and pairwise independence,
so it is stated in that generality (F1), with Poisson as the case
`var Xₙ = EXₙ` (F2). F1 also contains Durrett's Theorem 2.3.9, p. 71,
whose indicators have `var ≤ E`. Departures: indices from `0`, so
`Sₙ = Σ_{k<n} f k` and `ESₙ = Σ_{k<n} λ k`; pairwise independence where
Durrett says independent.

**Route.**

1. `var Sₙ = Σ var Xₖ ≤ Λₙ`, writing `Λₙ = ESₙ` (`variance_sum`), so
   Chebyshev (`chebyshev`) gives `P(|Sₙ − Λₙ| > δΛₙ) ≤ 1/(δ²Λₙ)`.
2. Durrett's device in the proof of Theorem 2.3.9 (pp. 71–72) takes
   `n_k = inf{n : Λₙ ≥ k²}` and uses `EXₘ ≤ 1` to bound `Λ_{n_k} ≤ k² + 1`.
   Here `λₙ` is unbounded, so `Λ_{n_{k+1}}` may be far above `(k + 1)²`.
   Use two index sets instead: the block starts `n_k` and the block ends
   `m_k = n_{k+1} − 1` of the non-empty blocks. Every block end satisfies
   `k² ≤ Λ_{m_k} < (k + 1)²`, and every block start `Λ_{n_k} ≥ k²`, so the
   bounds of step 1 sum to at most `2 Σ 1/(δ²k²)` over both sets.
3. The first Borel–Cantelli lemma (`limsup_null_bounded`), over
   `δ = 1/(j + 1)` and a countable union (`null_sup`), gives `S/Λ → 1`
   along both index sets off a null set.
4. For `n_k ≤ n ≤ m_k`, monotonicity (`Xₖ ≥ 0`) gives
   `S_{n_k}/Λ_{m_k} ≤ Sₙ/Λₙ ≤ S_{m_k}/Λ_{n_k}`, and
   `Λ_{m_k}/Λ_{n_k} < (k + 1)²/k² → 1`. That is L1, applied at each block.
5. The `n_k` exist and are least by `ExcludedMiddle` (decidable `≤` on `R`)
   and `cv_infty`.
6. (F2) Poisson moments: `EX = λ` and `var X = λ` from the mass function,
   as series over `j`.

**Lemmas in build order.**

L1. The sandwich between block ends (step 4).
L2 (F1). The theorem for `Xₙ ≥ 0` with `var Xₙ ≤ EXₙ`.
L3 (F2's input). A variable with values in `ℕ` and Poisson masses has
mean and variance `λ`.

```coq
(* L1 *)
Lemma ratio_sandwich (T L : nat -> R) (incT : forall n, T n ≤ T (S n))
  (incL : forall n, L n ≤ L (S n)) (lo n hi : nat) (hlo : (lo <= n)%nat) (hhi : (n <= hi)%nat)
  (pos : 0 < L lo) (hT : 0 ≤ T lo)
  : prod (T lo / L hi ≤ T n / L n) (T n / L n ≤ T hi / L lo).

(* L2: in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, f : nat -> X -> R, hm; mu := pmeasure P *)
Theorem slln_variance_le_mean (hpos : forall k x, 0 ≤ f k x)
  (hs : forall k, IsIntegrable mu (fun x => f k x * f k x))
  (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  (lam : nat -> R) (hmean : forall k, expectation P (f k) = lam k)
  (hvar : forall k, variance P (f k) ≤ lam k) (hdiv : cv_infty (sum_range lam))
  : ae mu (fun x => Un_cv (fun n => sum_range (fun k => f k x) n / sum_range lam n) 1).

(* L3: in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, g : X -> R measurable; Statistics layer *)
Theorem poisson_moments (lam : R) (hlam : 0 ≤ lam)
  (hsupp : forall x, merely {j : nat & g x = INR j})
  (hmass : forall j : nat, P (fun x => Build_HProp (g x = INR j)) = poisson_mass lam j)
  : IsIntegrable (pmeasure P) (fun x => g x * g x)
    * (expectation P g = lam) * (variance P g = lam).
```

F2 is then L2 with `hmean`, `hvar` from L3; a corollary in the same
Statistics file. Tested by hand: L1 is two monotone comparisons; with
`λₙ = 1` for all `n`, F2 is the i.i.d. strong law for Poisson(1).

**Already in Quince.** `Probability/VarianceSum.variance_sum`,
`Probability/MarkovIntegral`: `variance`, `chebyshev`;
`Probability/NullEvents`: `limsup_null_bounded`, `null_sup`,
`ae_pmeasure_intro`; `Analysis/ProductDivergent.cv_infty`;
`Statistics/GammaPoisson.poisson_mass`; `Analysis/Exp.exp`. Missing: the
expectation of a variable with values in `ℕ` as a series of its masses,
which L3 needs; check `Measure/` for a countable-sum integral before
writing one.

**Obstacles.** `ExcludedMiddle` for the least indices (step 5). L3 lives in
the Statistics layer, since `poisson_mass` does and `Probability/` may
not import `Statistics/`; F1 stays in Probability.

**Split.** (b2x1): L1–L2, `Probability/StrongLawVariance.v`, Exercise
2.3.19 (p. 76) and Theorem 2.3.9's proof (pp. 71–72) for the device.
(b2x2): L3 and F2, `Statistics/PoissonStrongLaw.v`, over (b2x1).

**Faults in the source.** Not a fault, but a trap: copying the proof of
Theorem 2.3.9 (pp. 71–72) fails here, since its bound
`ET_{k+1} ≤ (k + 1)² + 1` uses `EXₘ ≤ 1`. With `λₙ = 2^{2ⁿ}` the ratio
`Λ_{n_{k+1}}/Λ_{n_k}` does not tend to `1`. Step 2's block ends repair it.

**Checked against.** Durrett, pp. 71–72, 76 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The strong law of large numbers (c2)

Ready. The row bundles three results; this hint splits them. The first
two are short sections, as Durrett's proofs are complete; the third, an exercise, gets
a route.

**(c2x1): Theorem 2.3.8.** **Statement.** Durrett, Theorem 2.3.8, p. 70: if `X₁, X₂, …` are i.i.d.
with `E|Xᵢ| = ∞`, then `P(|Xₙ| ≥ n i.o.) = 1`; so if
`Sₙ = X₁ + ⋯ + Xₙ`, then `P(lim Sₙ/n exists ∈ (−∞, ∞)) = 0`. Proof on
pp. 70–71, complete.

Departures. `E|X| = ∞` is the positive statement
`lintegral (of_real ∘ |f 0|) = ∞`. Indices from `0`: Durrett's
`|Xₙ| ≥ n` is `INR (S k) ≤ |f k|`. The second claim is stated as "almost
surely no finite limit", which needs no measurability of the event `C`.
i.i.d. is `IndependentRVSeq` with `law P (f k) = law P (f 0)`, as
`Etemadi` reads identical distribution.

Gap. Durrett cites Lemma 2.2.13 (p. 63), `E|X| = ∫₀^∞ P(|X| > x) dx`,
which Quince lacks; only the inequality
`E|X| ≤ Σ_{n≥0} P(|X| > n)` is needed, L1 below, from the pointwise
`|y| ≤ #{n ≥ 0 : n < |y|}` and monotone convergence.
`Probability/Truncation` proves the opposite inequality.

```coq
(* in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, f : nat -> X -> R, hm; mu := pmeasure P *)
(* L1 *)
Lemma lintegral_abs_le_tail (g : X -> R) `{!IsMeasurableMap g} (B : R)
  (hB : forall N, sum_range (fun n => P (fun x => Build_HProp (INR n < Rabs (g x)))) N ≤ B)
  : lintegral mu (fun x => of_real (Rabs (g x))) ≤ of_real B.
(* L2 *)
Theorem infinite_mean_io (hi : IndependentRVSeq P f)
  (hlaw : forall k, law P (f k) = law P (f 0%nat))
  (hinf : lintegral mu (fun x => of_real (Rabs (f 0%nat x))) = infty)
  : P (limsup_event (fun k x => Build_HProp (INR (S k) ≤ Rabs (f k x)))) = 1.
(* L3 *)
Corollary infinite_mean_no_limit (hi : IndependentRVSeq P f)
  (hlaw : forall k, law P (f k) = law P (f 0%nat))
  (hinf : lintegral mu (fun x => of_real (Rabs (f 0%nat x))) = infty)
  : ae mu (fun x => {L : R & Un_cv (fun n => sum_range (fun k => f k x) (S n) / INR (S n)) L}
                    -> Empty).
```

Quince declarations: `Probability/BorelCantelli`: `borel_cantelli_2`
(mutual independence, partial sums unbounded), `limsup_event`;
`Probability/Independence.IndependentRVSeq`; `Probability/RandomVariable.law`;
`Probability/NullEvents.ae_pmeasure_intro`. The second Borel–Cantelli
lemma needs mutual independence, so L2 cannot weaken to pairwise.

**(c2x2): Theorem 2.4.5.** **Statement.** Durrett, Theorem 2.4.5, p. 78: let `X₁, X₂, …` be i.i.d.
with `EXᵢ⁺ = ∞` and `EXᵢ⁻ < ∞`; if `Sₙ = X₁ + ⋯ + Xₙ`, then `Sₙ/n → ∞`
a.s. Proof on p. 78, complete: truncate above at `M`, apply Theorem 2.4.1
(`etemadi`), let `M → ∞` by monotone convergence.

Departures. Pairwise independence, since the proof uses only Theorem
2.4.1, which `etemadi` proves under it; this is stronger than the source.
`EX⁺ = ∞` is `lintegral (of_real ∘ pos_part ∘ f 0) = ∞`, `EX⁻ < ∞` is
`IsIntegrable` of `neg_part ∘ f 0`. Truncate at `M ∈ ℕ`, so the null sets
form a sequence (`null_sup`).

```coq
(* same section as (c2x1) *)
Theorem slln_mean_infinite (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  (hlaw : forall k, law P (f k) = law P (f 0%nat))
  (hplus : lintegral mu (fun x => of_real (pos_part (f 0%nat x))) = infty)
  `{!IsIntegrable mu (fun x => neg_part (f 0%nat x))}
  : ae mu (fun x => cv_infty (fun n => sum_range (fun k => f k x) (S n) / INR (S n))).
```

Quince declarations: `Probability/Etemadi.etemadi`;
`Reals/Parts`: `pos_part`, `neg_part`; `Measure/Integral.lintegral_sup_seq`
for `E(X ∧ M) ↑ ∞`; `Probability/NullEvents.null_sup`;
`Analysis/ProductDivergent.cv_infty`. That `X ∧ M` keeps identical laws and
pairwise independence is `independent_compose` and the law's image.

**(c2x3): Exercise 2.3.20.** **Statement.** Durrett, Exercise 2.3.20, p. 76: if `Xₙ` is the outcome of
the `n`th play of the St. Petersburg game (Example 2.2.16, p. 65:
independent, `P(Xᵢ = 2ʲ) = 2⁻ʲ` for `j ≥ 1`), then
`lim sup_{n→∞} Xₙ/(n log₂ n) = ∞` a.s., and hence the same holds for `Sₙ`.

Departures. `lim sup = ∞` is "for every `C`, infinitely often
`Xₙ ≥ C n log₂ n`", with `log₂ t = ln t / ln 2` (`Analysis/Ln.ln`) and
indices from `0` (`n = k + 1`). The law is given by `hsupp` (values
`2ʲ⁺¹`) and `hmass`; i.i.d. needs only the masses, which fix the law.

**Route.**

1. Tail: `P(X ≥ t) ≥ 1/t` for `t ≥ 1` (L4). For
   `2^{m−1} < t ≤ 2^m`, `P(X ≥ t) = P(X ≥ 2^m) = 2^{1−m} ≥ 1/t`, by Example
   2.2.16's formula.
2. Series: `Σ 1/(n ln n)` diverges (L5), by grouping
   `2ʲ ≤ n < 2ʲ⁺¹`, where each term is at least `1/(2ʲ⁺¹ (j + 1) ln 2)`,
   so each group gives at least `1/(2 (j + 1) ln 2)`; then
   `harmonic_series`.
3. For fixed `C > 0`, the events `{f k ≥ C (k + 1) log₂ (k + 1)}` are
   mutually independent (`IndependentRVSeq`) with probabilities at least
   `min(1, 1/(C (k + 1) log₂ (k + 1)))`, whose sum diverges by L5; so
   `borel_cantelli_2` gives probability `1`. Intersect over `C ∈ ℕ`
   (complements null, `null_sup`).
4. For `Sₙ`: `Xₙ ≥ 0`, so `Sₙ ≥ Xₙ`.

```coq
(* L4: in a section over Univalence, ExcludedMiddle, IsSigmaAlgebra X,
   IsProbabilityMeasure P, g : X -> R measurable *)
Lemma st_petersburg_tail (hsupp : forall x, merely {j : nat & g x = pow 2 (S j)})
  (hmass : forall j : nat, P (fun x => Build_HProp (g x = pow 2 (S j))) = / pow 2 (S j))
  (t : R) (ht : 1 ≤ t)
  : / t ≤ P (fun x => Build_HProp (t ≤ g x)).
(* L5 *)
Lemma nlogn_series_infinite
  : cv_infty (sum_range (fun k => / (INR (S (S k)) * ln (INR (S (S k)))))).
(* L6, L7: same section as (c2x1) *)
Theorem st_petersburg_limsup (hi : IndependentRVSeq P f)
  (hsupp : forall k x, merely {j : nat & f k x = pow 2 (S j)})
  (hmass : forall k (j : nat), P (fun x => Build_HProp (f k x = pow 2 (S j))) = / pow 2 (S j))
  : ae mu (fun x => forall (C : R) (N : nat), merely {k : nat & prod (N <= k)%nat
               (C * (INR (S k) * (ln (INR (S k)) / ln 2)) ≤ f k x)}).
Corollary st_petersburg_limsup_sum (hi : IndependentRVSeq P f)
  (hsupp : forall k x, merely {j : nat & f k x = pow 2 (S j)})
  (hmass : forall k (j : nat), P (fun x => Build_HProp (f k x = pow 2 (S j))) = / pow 2 (S j))
  : ae mu (fun x => forall (C : R) (N : nat), merely {k : nat & prod (N <= k)%nat
               (C * (INR (S k) * (ln (INR (S k)) / ln 2)) ≤ sum_range (fun i => f i x) (S k))}).
```

Tested: L4 in exact arithmetic (Python `fractions`) at every `t = j/100`
for `100 ≤ j < 20000`, with `P(X ≥ t) = 2^{1−m}`, `m` least with
`2^m ≥ t`: no failure. L5's partial sum to `n = 10⁶` is about `3.42`,
growing like `ln ln n`; that is a sanity check, not a proof.

Quince declarations: `Probability/BorelCantelli.borel_cantelli_2`,
`Analysis/HarmonicSeries.harmonic_series`, `Analysis/Ln.ln`,
`Reals/Pow.pow`, `Probability/NullEvents.null_sup`. Missing: L5.

**Obstacles (all of (c2)).** `ExcludedMiddle` throughout. No choice: the
null sets are indexed by `ℕ`. In L2 and L6 the events must be `MutuallyIndependent`,
which `IndependentRVSeq` gives on preimages of Borel sets; the sets
`{y : n + 1 ≤ |y|}` and `{y : c ≤ y}` are closed, so Borel.

**Split.** (c2x1): L1–L3, `Probability/InfiniteMean.v`, Theorem 2.3.8,
pp. 70–71. (c2x2): `slln_mean_infinite`, `Probability/EtemadiInfinite.v`,
Theorem 2.4.5, p. 78. (c2x3): L4–L7 with L5 in
`Analysis/NLogNSeries.v` and the rest in `Probability/StPetersburg.v`,
Exercise 2.3.20, p. 76, and Example 2.2.16, p. 65. Each is one session;
they are independent of each other.

**Faults in the source.** Example 2.2.16, p. 65: "if `m` is an integer",
`P(X₁ ≥ 2^m) = Σ_{j=m}^∞ 2^{−j} = 2^{−m+1}`. This holds for `m ≥ 1` only:
at `m = 0` the left side is `1` and the right `2`, since the sum starts
at `j = 1`. Checked on the rendered page; the example only uses
`m = m(n) → ∞`, so its conclusion stands.

**Checked against.** Durrett, pp. 63, 65, 70, 76, 78 (rendered pages). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The strong law of large numbers (c3)

Short section: Durrett's proof on pp. 78–79 is complete. The finite-mean
case is ready on (c); the case `μ = ∞` needs (c2x2).

**Statement.** Durrett, Example 2.4.6 and Theorem 2.4.7, p. 78: let
`X₁, X₂, …` be i.i.d. with `0 < Xᵢ < ∞`, `Tₙ = X₁ + ⋯ + Xₙ` and
`N_t = sup{n : Tₙ ≤ t}`. If `EX₁ = μ ≤ ∞`, then `N_t/t → 1/μ` a.s. as
`t → ∞`, with `1/∞ = 0`.

Departures. `N_t` is not defined as a function: a renewal count at `x` is
any `Nt : R -> nat` with `T_{Nt t} ≤ t < T_{Nt t + 1}` for `t ≥ 0`, where
`T₀ = 0` (`IsRenewalCount`). Such `Nt` exists where `Tₙ → ∞`
(`renewal_count_exists`, by `ExcludedMiddle`), which holds almost surely
by the strong law; it is unique there. Pairwise independence, as for
(c2x2). The limit `t → ∞` is `limit_top` (`Analysis/LimitAtInfinity`).

```coq
(* same section as (c2x1) *)
Definition IsRenewalCount (x : X) (Nt : R -> nat) : Type
  := forall t, 0 ≤ t
     -> prod (sum_range (fun k => f k x) (Nt t) ≤ t) (t < sum_range (fun k => f k x) (S (Nt t))).
Theorem renewal_slln (hpos : forall k x, 0 < f k x)
  (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  (hlaw : forall k, law P (f k) = law P (f 0%nat)) `{!IsIntegrable mu (f 0%nat)}
  : ae mu (fun x => forall Nt : R -> nat, IsRenewalCount x Nt
                    -> limit_top (fun t => INR (Nt t) / t) (/ expectation P (f 0%nat))).
Theorem renewal_slln_infinite (hpos : forall k x, 0 < f k x)
  (hind : forall i j, i <> j -> IndependentRV P (f i) (f j))
  (hlaw : forall k, law P (f k) = law P (f 0%nat))
  (hinf : lintegral mu (fun x => of_real (f 0%nat x)) = infty)
  : ae mu (fun x => forall Nt : R -> nat, IsRenewalCount x Nt
                    -> limit_top (fun t => INR (Nt t) / t) 0).
Lemma renewal_count_exists (x : X) (hpos : forall k, 0 < f k x)
  (hT : cv_infty (fun n => sum_range (fun k => f k x) n))
  : {Nt : R -> nat & IsRenewalCount x Nt}.
```

Gap. Durrett's last step, from `T_{N_t}/N_t → μ` to `t/N_t → μ`, needs
`N_t → ∞` as `t → ∞`, which he takes from `Tₙ < ∞`; with
`IsRenewalCount` it follows from `t < T_{Nt t + 1}`. The source states
the transfer of a.s. limits along `N(n) → ∞` after the proof (p. 79).
Quince declarations: `Probability/Etemadi.etemadi`,
`Analysis/LimitAtInfinity.limit_top`, `Analysis/ProductDivergent.cv_infty`,
`Probability/NullEvents.ae_pmeasure_intro`; for `μ = ∞`, (c2x2)'s
`slln_mean_infinite` (`X ≥ 0` makes `EX⁻ = 0`).

**Split.** (c3x1): `IsRenewalCount`, `renewal_count_exists`,
`renewal_slln`, `Probability/Renewal.v`, ready. (c3x2):
`renewal_slln_infinite`, appended to the same file, over (c2x2).
Locators: Example 2.4.6 and Theorem 2.4.7, p. 78; proof pp. 78–79.

**Checked against.** Durrett, pp. 78–79 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## `Lᵖ` spaces of random variables (a3b)

The works read for this hint and the next seven, to Concentration
(d3), with the offset between printed and PDF pages:

- Axler, *Measure, Integration & Real Analysis*, Springer GTM 282
  (2020), author's PDF of 2026-06-12: PDF page = printed page + 15.
- Durrett, *Probability: Theory and Examples*, 5th edition, version of
  January 11, 2019: PDF page = printed page + 8.
- Vershynin, *High-Dimensional Probability*, first edition, author's
  PDF of 2024-05-20: PDF page = printed page + 8.
- van Handel, *Probability in High Dimension*, APC 550 lecture notes,
  version of 2016-12-21: PDF page = printed page + 6.
- FormalML at `8ee433dc`, `rocq/ProbTheory/RandomVariableLinf.v`, read
  as plain source for statement shapes only.

Each statement was read on the rendered page unless the locators table
says `text`. Quince's real-valued functions stand in for the sources'
`F`-valued ones throughout; each hint says where else it departs.

**Statements.**

- F1. Axler, Exercise 7A.16, p. 200: if `(X, S, μ)` is a finite measure
  space, then `lim_{p→∞} ‖f‖_p = ‖f‖_∞` for every `S`-measurable
  `f : X → F`. The norms are Axler's Definition 7.1, p. 194:
  `‖f‖_p = (∫ |f|^p dμ)^{1/p}` for `0 < p < ∞`, and
  `‖f‖_∞ = inf {t > 0 : μ({x ∈ X : |f(x)| > t}) = 0}`.
- F2. The case `‖f‖_∞ = ∞` of F1, in the form Quince can state: if
  `μ{|f| > t} > 0`, then `‖f‖_p > t − ε` for all large `p`.
- F3. FormalML `Linfty_norm_const` (`RandomVariableLinf.v`, line 568):
  `‖c‖_∞ = |c|` for a constant on a probability space; `IsLinfty_const`
  (line 604) puts constants in `L∞`.

Departures, on purpose. Quince's `lp_norm` and `linf_norm` are real
numbers, so neither norm can be `∞`. F1 is stated for `f ∈ L∞`, where
every `‖f‖_p` is finite on a finite measure (L3). F2 covers an
essentially unbounded `f`, and it assumes `f ∈ Lᵖ` for every `p > 0`;
when some `‖f‖_p = ∞`, Axler's statement has no Quince counterpart. F3
is stated on any measure with `μ(X) ≠ 0`, of which a probability space
is a case. "Finite measure" is `hfin : forall U, mu U <> infty`, as in
`Probability/MartingaleConvergence`.

**Route.**

1. L1, `c^{1/p} → 1` as `p → ∞` for `c > 0`: `power c (/ p)` is
   `Rpower c (/ p) = exp (/ p * ln c)` (`power_pos_base`, `Rpower`), and
   `exp` is continuous at `0` (`continuity_exp`).
2. L2, a constant is in `Lᵖ` on a finite measure: `integrable_rind` at
   `⊤`, scaled.
3. L3, `L∞ ⊆ Lᵖ` on a finite measure: `|f|^p ≤ ‖f‖_∞^p` off a null set
   (`linf_ae`). Replace `|f|^p` by its minimum with `‖f‖_∞^p`, which is
   equal almost everywhere and bounded, and transfer integrability with
   `integrable_ae_eq`.
4. L4, the upper bound: `∫ |f|^p ≤ ‖f‖_∞^p μ(X)` by `integral_mono_ae`
   and `integral_rind`; take `1/p`-th powers (`power_le_base`,
   `power_mult_distr`, `power_inv_cancel`).
5. L5, the lower bound: pointwise `t^p · 1_A ≤ |f|^p` with
   `A = above f t`, so `t^p μ(A) ≤ ∫ |f|^p` (`integral_mono`,
   `integral_rind`); take `1/p`-th powers.
6. L6: for `0 ≤ t < ‖f‖_∞`, the set `above f t` has positive measure.
   Otherwise `t` is an essential bound and `linf_norm_le` gives
   `‖f‖_∞ ≤ t`.
7. F1. If `μ(X) = 0`, both sides are `0`. Otherwise, given `ε > 0`, L4
   and L1 at `c = μ(X)` give `‖f‖_p < ‖f‖_∞ + ε` for large `p`. If
   `‖f‖_∞ > 0`, take `t = max(0, ‖f‖_∞ − ε/2)`; L6, L5 and L1 at
   `c = μ(above f t)` give `‖f‖_p > ‖f‖_∞ − ε` for large `p`.
8. F2: L5 and L1, as in step 7.
9. F3: `islinf_const` by `islinf_of_bound` at `t = |c|`. Then
   `linf_norm_le_of_ae` gives `≤ |c|`, and `le_linf_norm` gives `≥`: an
   essential bound `t < |c|` would make `above (fun _ => c) t`, which is `⊤`, a null
   set, against `μ(X) ≠ 0`.

**Lemmas in build order.** In a section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} ``,
as `Measure/EssentialSup` has; L1 comes before the section. The
imports add `Hierarchy/Subsets` (for `⊤` on `X -> HProp`),
`Analysis/LimitAtInfinity` and `Measure/IntegralScaling` (for
`to_real`).

L1. `c^{1/p} → 1` as `p → ∞`, for `c > 0`. Test: at `c = 1` every term
is `1`.

```coq
Lemma limit_top_power_inv (c : R) (hc : 0 < c) : limit_top (fun p => power c (/ p)) 1.

Example power_base_one_inv (p : R) : power 1 (/ p) = 1 := power_base_one (/ p).
```

L2 is folded into L3's proof. L3. On a finite measure, `L∞ ⊆ Lᵖ` for
`p > 0`.

```coq
Lemma islp_of_islinf (hfin : forall U, mu U <> infty) (p : R) (hp : 0 < p)
  (f : X -> R) `{!IsLinf mu f}
  : IsLp mu p f.
```

L4. `‖f‖_p ≤ ‖f‖_∞ μ(X)^{1/p}`.

```coq
Lemma lp_norm_le_linf (hfin : forall U, mu U <> infty) (p : R) (hp : 0 < p)
  (f : X -> R) `{!IsLinf mu f}
  : lp_norm mu p f ≤ linf_norm mu f * power (to_real (mu ⊤)) (/ p).
```

L5. `t μ{|f| > t}^{1/p} ≤ ‖f‖_p` for `t ≥ 0`.

```coq
Lemma lp_norm_ge_level (hfin : forall U, mu U <> infty) (p : R) (hp : 0 < p)
  (f : X -> R) `{!IsLp mu p f} (t : R) (ht : 0 ≤ t)
  : t * power (to_real (mu (above f t))) (/ p) ≤ lp_norm mu p f.
```

L6. Below the essential supremum the level set has positive measure.

```coq
Lemma above_pos_of_lt_linf (hfin : forall U, mu U <> infty) (f : X -> R) `{!IsLinf mu f}
  (t : R) (ht : 0 ≤ t) (h : t < linf_norm mu f)
  : 0 < to_real (mu (above f t)).
```

F1, F2 and F3 (with its instance).

```coq
Theorem limit_top_lp_norm (hfin : forall U, mu U <> infty) (f : X -> R) `{!IsLinf mu f}
  : limit_top (fun p => lp_norm mu p f) (linf_norm mu f).

Theorem lp_norm_eventually_ge (hfin : forall U, mu U <> infty) (f : X -> R)
  (hlp : forall p, 0 < p -> IsLp mu p f) (t : R) (ht : 0 ≤ t)
  (hpos : 0 < to_real (mu (above f t))) (eps : R) (heps : 0 < eps)
  : merely {B : R & forall p (hp : 0 < p), B ≤ p -> t - eps < lp_norm mu p f}.

Global Instance islinf_const (c : R) : IsLinf mu (fun _ : X => c).

Theorem linf_norm_const (hX : mu ⊤ <> 0) (c : R) : linf_norm mu (fun _ : X => c) = Rabs c.
```

Tested by hand: on `[0, 1]` with Lebesgue measure and `f(x) = x`,
`‖f‖_p = (1/(p + 1))^{1/p}`, which is `0.79`, `0.95` and `0.993` at
`p = 10, 100, 1000` and tends to `1 = ‖f‖_∞` (computed in floating
point).

**Already in Quince.** `Measure/EssentialSup`: `IsLinf`, `linf_norm`,
`above` (a set, `t < |f x|`; it takes no `mu`), `ess_bound`,
`linf_norm_le`, `le_linf_norm`, `linf_norm_le_of_ae`,
`linf_norm_ess_bound`, `linf_ae`. `Measure/LinfIntegrable`:
`islinf_of_bound`. `Measure/LpIntegrable`: `IsLp`, `lp_integral`,
`lp_norm`, `lp_norm_power`. `Measure/IndicatorReal`: `integrable_rind`,
`integral_rind`. `Measure/IntegralLinear`: `integral_mono`.
`Measure/HolderLinf`: `integral_mono_ae`. `Measure/IntegralAE`:
`integrable_ae_eq`. `Measure/Integrable`: `integrable_dominated`.
`Analysis/RealPower`: `power_pos_base`, `power_base_one`,
`power_le_base`, `power_mult_distr`, `power_inv_cancel`.
`Analysis/Rpower`: `Rpower`. `Analysis/ExpDerivative`: `continuity_exp`.
`Analysis/LimitAtInfinity`: `limit_top`. `Measure/IntegralScaling`:
`to_real`. Quince has no limit of `‖f‖_p` and no constant in `L∞`
beyond `islinf_zero`.

**Obstacles.**

- `to_real` sends `∞` to `0`, so L5 and L6 need `hfin`; without it,
  `0 < to_real (mu A)` fails for a set of infinite measure.
- `lp_norm` is defined for every function, and for a function outside
  `Lᵖ` it is the root of a junk integral. So F2 assumes `IsLp` for every
  `p > 0` and does not claim Axler's `‖f‖_p = ∞`.
- The case splits (`μ(X) = 0` or not; `‖f‖_∞ = 0` or not) use
  `ExcludedMiddle` through `Rle_lt_dec`; no choice enters, since
  `limit_top` asks only for a merely existing bound.
- Row (a2b) also lists `IsLinfty_const`; `islinf_const` here is that
  instance, and the row landed second should cite the first.

**Split.** One session.

- (a3b): L1 to L6, F1 to F3, in a new file `Measure/LinfLimit.v`.
  Axler, Exercise 7A.16, p. 200, and Definition 7.1, p. 194; FormalML
  `Linfty_norm_const`, line 568, and `IsLinfty_const`, line 604.

**Faults in the source.** None found.

**Checked against.** Axler, p. 200 (rendered pages), p. 194 (page text);
FormalML's `rocq/ProbTheory/RandomVariableLinf.v` at `8ee433dc`. The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## `Lᵖ` spaces of random variables (a4c)

**Statements.**

- F1. Axler 7.23, p. 205, extended by Exercise 7B.10, p. 208 ("Prove
  that 7.23 also holds for p ∈ (0, 1)."): let `(X, S, μ)` be a measure
  space and `0 < p < ∞`. If `f ∈ ℒᵖ(μ)` and `f_1, f_2, …` in `ℒᵖ(μ)`
  satisfy `lim_{k→∞} ‖f_k − f‖_p = 0`, then a subsequence
  `f_{k_1}, f_{k_2}, …` has `lim_{m→∞} f_{k_m}(x) = f(x)` for almost every
  `x ∈ X`.
- F2. Exercise 7B.9, p. 208 ("Prove that 7.20 also holds for
  p ∈ (0, 1)."), with 7.20, p. 204: for `0 < p < 1` and `f_1, f_2, …` in
  `ℒᵖ(μ)` such that for every `ε > 0` some `n` has `‖f_j − f_k‖_p < ε`
  for all `j, k ≥ n`, there is `f ∈ ℒᵖ(μ)` with
  `lim_{k→∞} ‖f_k − f‖_p = 0`.
- The tool for F2 is Exercise 7B.6, p. 208: for `0 < p < 1`,
  `‖f + g‖_p^p ≤ ‖f‖_p^p + ‖g‖_p^p` (L3).

Departures, on purpose. F1 assumes that the differences `f_k − f` are in
`ℒᵖ`, not `f_k` and `f` separately. For `p ≥ 1` Quince's `islp_minus`
supplies that (the corollary below), and for `p < 1` it avoids (a2b)'s
closure under sums. F1 covers every real `0 < p < ∞` at once. The case
`p = ∞` stays with Fourier transform (a1b).

**What this row adds to Fourier transform (a1b), and how to reconcile
them.** The hint for section 26's Fourier transform (a1b) proves 7.23
for `1 ≤ p ≤ ∞`: its L1 (`islp_abs_sum`) and L2 (`ae_subseq_of_lp_cv`)
by generalising `Measure/L1Subsequence`'s proof, and its L3 and L4 at
`p = ∞`. This row adds three things:

- 7.23 for `0 < p < 1` (Exercise 7B.10).
- 7.20 for `0 < p < 1` (Exercise 7B.9).
- A shorter proof of 7.23 for every `0 < p < ∞`. It applies
  `ae_subseq_of_l1_cv` to `h_n = |f_n − f|^p`, whose integrals tend to
  `0`, and takes `1/p`-th powers along the subsequence. It needs neither
  `islp_abs_sum` nor Minkowski's inequality, and it compiled with `Qed`.

The two rows should land 7.23 once, in one file
`Measure/LpSubsequence.v` (the file name the (a1b) hint proposes). That
file should hold F1 below, the corollary `ae_subseq_of_lp_cv` (the same
name and statement as (a1b)'s L2, now three lines long), and (a1b)'s L3
and L4 for `p = ∞`; (a1b)'s L1 is then not needed. Whichever row a
session takes first lands that file as sub-node (a4c1), and the other
row's map entry then cites it. What remains of (a4c) is (a4c2), 7.20 for
`0 < p < 1`.

**Route.**

1. F1, as compiled below. Set `h n x = |F n x − G x|^p`. The integrals
   `∫ |h n − 0|` equal `lp_norm^p`, which tends to `0` by continuity of
   `y ↦ y^p` at `0` (`continuity_power`, `continuity_seq`,
   `lp_norm_power`). So `ae_subseq_of_l1_cv`, with limit `0`, gives a
   subsequence along which `h (φ k) x → 0` almost everywhere. At each
   such `x`, continuity of `y ↦ y^{1/p}` at `0` and `power_inv_cancel`
   give `|F (φ k) x − G x| → 0`.
2. L1, `(a + b)^p ≤ a^p + b^p` for `a, b ≥ 0` and `0 < p ≤ 1`. If
   `a + b = 0` it is trivial. Otherwise `s = a/(a + b)` satisfies
   `s ≤ s^p`, by `power_le_exp_anti` with exponents `p ≤ 1`, and so does
   `1 − s`; add them and multiply by `(a + b)^p` (`power_mult_distr`).
3. L2, `Lᵖ` closed under sums for `0 < p ≤ 1`: `|f + g|^p ≤ |f|^p + |g|^p`
   by L1, then `integrable_dominated`, as `islp_plus` does for
   `1 ≤ p`. This is row (a2b)'s lemma; if (a2b) has landed, use its
   version.
4. L3, Axler's 7B.6: integrate the same pointwise bound.
5. L4, `∫ (Σ_{j<K} |d_j|)^p ≤ Σ_{j<K} ∫ |d_j|^p`, by induction as
   `LpSums.abs_sum_lintegral`, with L1 in place of Minkowski's
   inequality. Carry measurability and the bound in `[0, ∞]` through the
   recursion, not `IsLp` (see Obstacles).
6. L5, `LpTelescope` for `0 < p ≤ 1`. Measure the gaps `F_{k+1} − F_k`
   by `lp_integral` instead of `lp_norm`, and let the tails `B_k` bound
   `Σ_{j≥k} e_j`. The same steps then go through: `∫ sup_K T_{k,K}^p ≤ B_k`
   by `lintegral_sup_seq`, Cauchy almost everywhere, the limit by
   `ae_lim`, and `∫ |G − F_k|^p ≤ B_k`.
7. F2, as `LpComplete.lp_cauchy_limit`: Cauchy indices by bounded search
   at `‖F_m − F_n‖_p < (2^{-k})^{1/p}`, so `lp_integral < 2^{-k}`. Then
   apply L5 with the tails of `geometric_tail`, and reach the whole
   sequence by L3:
   `∫ |G − F_n|^p ≤ ∫ |G − F_{M k}|^p + ∫ |F_{M k} − F_n|^p`. Convert
   between `lp_norm` and `lp_integral` with `lp_norm_power`.

**Lemmas in build order.** L1 comes before the section; the rest are in a
section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} ``,
importing `Measure/L1Subsequence` and what it imports, plus
`Analysis/Continuity`, `RealPower`, `PowerContinuity`.

F1, with the proof that compiled, and its corollary, Fourier transform
(a1b)'s L2. Test: at `p = 1` the hypothesis is `ae_subseq_of_l1_cv`'s.

```coq
Theorem ae_subseq_of_lp_cv_pos (p : R) (hp : 0 < p) (F : nat -> X -> R) (G : X -> R)
  (hD : forall n, IsLp mu p (fun x => F n x - G x))
  (hc : Un_cv (fun n => lp_norm mu p (fun x => F n x - G x)) 0)
  : {phi : nat -> nat & prod (increasing_index phi)
      (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.
Proof.
  pose (h := fun n x => power (Rabs (F n x - G x)) p).
  assert (hI : forall n, IsIntegrable mu (h n)).
  { intros n. pose proof (hD n). unfold h. exact _. }
  assert (hc' : Un_cv (fun n => integral mu (fun x => Rabs (h n x - 0))) 0).
  { pose proof (continuity_seq (fun y => power y p) _ 0 (continuity_power p hp 0) hc) as c.
    change (Un_cv (fun n => power (lp_norm mu p (fun x => F n x - G x)) p) (power 0 p)) in c.
    rewrite (power_nonpos_base 0 p (Rle_refl 0)) in c.
    refine (Un_cv_ext _ _ 0 _ c). intros n.
    rewrite (lp_norm_power mu p hp (fun x => F n x - G x)).
    unfold lp_integral. apply ap. apply path_forall. intros x.
    assert (e : h n x - 0 = h n x) by cring_paths.
    rewrite e. exact (Rabs_pos_eq _ (power_nonneg _ _))^. }
  destruct (ae_subseq_of_l1_cv mu h (fun _ => 0) hc') as [phi [inc a]].
  refine (phi; (inc, ae_mono mu _ _ _ a)).
  intros x cx.
  pose proof (continuity_seq (fun y => power y (/ p)) _ 0
                (continuity_power (/ p) (Rinv_pos p hp) 0) cx) as c.
  change (Un_cv (fun k => power (h (phi k) x) (/ p)) (power 0 (/ p))) in c.
  rewrite (power_nonpos_base 0 (/ p) (Rle_refl 0)) in c.
  intros eps heps.
  refine (Trunc_functor _ _ (c eps heps)). intros [N hN].
  exists N. intros k hk. pose proof (hN k hk) as q.
  unfold h in q. rewrite (power_inv_cancel _ p (Rabs_pos _) hp) in q.
  rewrite Rdist_0_r, (Rabs_pos_eq _ (Rabs_pos _)) in q.
  exact q.
Qed.

Example lp_norm_one_minus (F G : X -> R)
  : lp_norm mu 1 (fun x => F x - G x) = integral mu (fun x => Rabs (F x - G x))
  := lp_norm_one mu (fun x => F x - G x).

Corollary ae_subseq_of_lp_cv (p : R) (hp : 1 ≤ p) (F : nat -> X -> R)
  `{hF : forall n, IsLp mu p (F n)} (G : X -> R) `{!IsLp mu p G}
  (hc : Un_cv (fun n => lp_norm mu p (fun x => F n x - G x)) 0)
  : {phi : nat -> nat & prod (increasing_index phi)
      (ae mu (fun x => Un_cv (fun k => F (phi k) x) (G x)))}.
Proof.
  assert (hp0 : 0 < p) by (pose proof Rlt_0_1; linarith).
  exact (ae_subseq_of_lp_cv_pos p hp0 F G (fun n => islp_minus mu p hp (F n) G) hc).
Qed.
```

L1. `(a + b)^p ≤ a^p + b^p` for `a, b ≥ 0`, `0 < p ≤ 1` (before the
section). Tested in floating point at `p = 0.1, 0.5, 0.9, 1` on a grid of
`a, b ∈ [0, 2.9]`, with no violation.

```coq
Lemma power_plus_le_one (a b p : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 < p) (hp1 : p ≤ 1)
  : power (a + b) p ≤ power a p + power b p.
```

L2, L3 and L4.

```coq
Lemma islp_plus_le_one (p : R) (hp0 : 0 < p) (hp1 : p ≤ 1) (f g : X -> R)
  `{!IsLp mu p f} `{!IsLp mu p g}
  : IsLp mu p (fun x => f x + g x).

Lemma lp_integral_plus_le_one (p : R) (hp0 : 0 < p) (hp1 : p ≤ 1) (f g : X -> R)
  `{!IsLp mu p f} `{!IsLp mu p g}
  : lp_integral mu p (fun x => f x + g x) ≤ lp_integral mu p f + lp_integral mu p g.

Lemma abs_sum_lintegral_le_one (p : R) (hp0 : 0 < p) (hp1 : p ≤ 1) (d : nat -> X -> R)
  (hd : forall j, IsLp mu p (d j)) (K : nat)
  : IsMeasurableMap (abs_sum d K)
    * (lintegral mu (fun x => of_real (power (Rabs (abs_sum d K x)) p))
       ≤ of_real (sum_range (fun j => lp_integral mu p (d j)) K)).
```

L5 and F2.

```coq
Theorem lp_telescope_limit_le_one (p : R) (hp0 : 0 < p) (hp1 : p ≤ 1) (F : nat -> X -> R)
  `{hF : forall n, IsLp mu p (F n)} (e B : nat -> R)
  (he : forall k, lp_integral mu p (gap F k) ≤ e k)
  (hB : forall k K, sum_range (fun j => e (j + k)%nat) K ≤ B k)
  : {G : X -> R & {_ : IsLp mu p G & forall k, lp_integral mu p (fun x => G x - F k x) ≤ B k}}.

Theorem lp_cauchy_limit_lt_one (p : R) (hp0 : 0 < p) (hp1 : p < 1) (F : nat -> X -> R)
  `{hF : forall n, IsLp mu p (F n)}
  (c : forall eps, 0 < eps
       -> merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                                     -> lp_norm mu p (fun x => F m x - F n x) < eps})
  : {G : X -> R & {_ : IsLp mu p G & forall eps, 0 < eps
      -> merely {N : nat & forall n, (N <= n)%nat
                           -> lp_norm mu p (fun x => G x - F n x) < eps}}}.
```

**Already in Quince.** `Measure/L1Subsequence`: `ae_subseq_of_l1_cv`,
`null_index`. `Measure/LpIntegrable`: `IsLp`, `lp_integral`, `lp_norm`,
`lp_norm_power`, `lp_norm_one`, `islp_plus`, `islp_minus`.
`Measure/LpSums`: `abs_sum`, `abs_sum_lintegral` (the model for L4).
`Measure/LpTelescope`: `gap`, `lp_telescope_limit` (the model for L5).
`Measure/LpComplete`: `geometric_tail`, `lp_cauchy_limit` (the model for
F2). `Measure/Integral`: `lintegral_sup_seq`. `Measure/AELimit`:
`ae_lim`. `Measure/AlmostEverywhere`: `ae_mono`.
`Analysis/Continuity`: `continuity_seq`. `Analysis/PowerContinuity`:
`continuity_power`. `Analysis/RealPower`: `power_nonpos_base`,
`power_inv_cancel`, `power_le_exp_anti`, `power_mult_distr`.
`Analysis/Sequences`: `Un_cv`, `Un_cv_ext`. `Analysis/MonotoneSubsequence`:
`increasing_index`. Quince lacks F1 for `p ≠ 1`, p-subadditivity of
powers, and everything of 7.20 below `p = 1`.

**Obstacles.**

- The universe trap that `Measure/LpSums` and `LpComplete` describe in
  their headers: `IsLp`'s closure lemmas return `IsLp` at a higher
  universe, so L4 must not recurse through `IsLp`
  (`pitfalls.md`, Universes: measures and σ-algebras, "`integral`, `IsLp`
  and `IsMeasurableMap` have the level of sets at position 4").
- The indices come from bounded search under `ExcludedMiddle`
  (`null_index`, `minimal_n`), so no choice principle enters, as at
  `p = 1`.
- For `0 < p < 1`, `‖·‖_p` is not a norm (Axler's Exercise 7B.1, p. 208,
  shows it on `Fⁿ`), so F2
  cannot reuse `LpSpace`'s metric; it works with `lp_integral`, which is
  the metric `d(f, g) = ∫ |f − g|^p`.

**Split.** Sessions adopt this as written.

- (a4c1): F1, its corollary and Fourier transform (a1b)'s L3 and L4, in
  `Measure/LpSubsequence.v`. Axler 7.23, p. 205, and Exercise 7B.10,
  p. 208. This closes the 7.23 part of this row and all of Fourier
  transform (a1b).
- (a4c2): L1 to L5 and F2, L1 in a new `Analysis/PowerSubadditive.v`
  and the rest in `Measure/LpSmallComplete.v`. Axler 7.20, p. 204, and
  Exercises 7B.6 and 7B.9, p. 208. L2 is row (a2b)'s; take it from there
  if (a2b) has landed.

**Faults in the source.** None in Axler. The map row's locator is wrong:
it cites "Exercises 7A.9–10, p. 206", but the exercises it describes are
7B.9 and 7B.10 on p. 208. Exercise 7A.9 (p. 200) is 7.12 at `p = ∞`, and
7A.10 is `ℓᵖ ⊆ ℓ^q`. Checked on the rendered pp. 200 and 208. The row's text "Exercises 7A.9 and 7A.10" and
its Sources cell should both read 7B, p. 208.

**Checked against.** Axler, pp. 204–205, 208 (page text), pp. 200, 208
(rendered pages). The Quince declarations named were found by `git grep` at
`ff165b0d`; the statements typecheck at `2c4ebfcd`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Martingales (b2c)

**Statements.**

- F1. Durrett, Theorem 4.2.12, p. 222: "If Xn ≥ 0 is a supermartingale
  then as n → ∞, Xn → X a.s. and EX ≤ EX0."
- F2. Durrett, Example 4.2.13, p. 222. `S_n` is a symmetric simple random
  walk with `S_0 = 1`, `S_n = S_{n−1} + ξ_n`, where `ξ_1, ξ_2, …` are
  i.i.d. with `P(ξ_i = 1) = P(ξ_i = −1) = 1/2`. With
  `N = inf{n : S_n = 0}` and `X_n = S_{N∧n}`: `X_n` is a non-negative
  martingale (by Theorem 4.2.9, p. 220), `X_n → X_∞ ≡ 0` a.s., and
  `EX_n = EX_0 = 1`, so `X_n` does not converge in `L¹`.

Departures, on purpose.

- F1 is stated on a measure with every set of finite measure, as
  `Probability/MartingaleConvergence` is. Its limit `L` is real-valued
  and integrable, and non-negative almost everywhere.
- F2 drives the walk by coins `b k : X → Bool`. It assumes only what the
  proof uses: `b k` is `F (k+1)`-measurable, and fair given `F k`
  (`μ(A ∩ {b k}) = μ(A ∩ {¬ b k})` for `A ∈ F k`). That is weaker than
  i.i.d.
- The stopped walk is defined by recursion in `nat`
  (`stopped_walk`), not as `S_{N∧n}`. `N` can be infinite, and Quince's
  stopping times are `nat`-valued (`Probability/Filtration`); the two
  definitions agree.

**Route.** F1 follows Durrett's two-line proof; the walk needs more.

1. L1, a supermartingale's integrals decrease: `issubmartingale_neg`
   and `submartingale_integral_le`, then `integral_opp`.
2. L2: `|−Y n| = Y n`, so `∫ |−Y n| ≤ ∫ Y 0`, the bound that
   `martingale_convergence` asks of the submartingale `−Y`.
3. F1: `martingale_convergence` on `−Y` gives `L'`; set `L = −L'`. Then
   `L ≥ 0` almost everywhere as a limit of non-negative values, and
   `∫ L ≤ ∫ Y 0` by `fatou` on `of_real (Y n x)`, with
   `lintegral_integral` turning both sides into real integrals.
4. L3, `{W n = m} ∈ F n`, by induction on `n`: `{W (n+1) = m}` is a
   Boolean combination of the sets `{W n = m'}`, which lie in
   `F n ⊆ F (n+1)` (`filtration_succ`), and `{b n = true}`, which lies in
   `F (n+1)`.
5. L4, the martingale property. `W n ≤ n + 1`, so `W n` is integrable
   when `μ(X) = 1`, and adapted by L3. For `A ∈ F n`, the increment on
   `A` is `1_{A' ∩ {b n}} − 1_{A' ∩ {¬ b n}}`, with
   `A' = A ∩ {W n ≠ 0} ∈ F n`; `hfair` at `A'` makes its integral `0`.
6. L5, pointwise: if `W_n(x) → l`, the integers `W_n(x)` are eventually
   within `1/2` of each other, hence eventually constant. A non-zero value
   moves at the next step, so the constant is `0` and `l = 0`.
7. F2a: `martingale_convergence` (or F1) and L5.
8. F2b: `martingale_integral` gives `∫ W n = ∫ W 0 = to_real (μ ⊤) = 1`.
9. F2c: if `∫ |W n − 0| → 0`, then `∫ W n → 0`, against F2b.

**Lemmas in build order.** `stopped_walk`, its tests and L5 come before
any section. L1, L2 and F1 are in a section over
`` (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : forall U, mu U <> infty) (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} ``,
as `Probability/MartingaleConvergence` has. The walk's section adds
`hone`, `b`, `hb` and `hfair`, shown below.

The definition and its tests.

```coq
Fixpoint stopped_walk {X : Type} (b : nat -> X -> Bool) (n : nat) (x : X) : nat
  := match n with
     | O => 1%nat
     | S n => match stopped_walk b n x with
              | O => O
              | S m => if b n x then S (S m) else m
              end
     end.

Example stopped_walk_down {X : Type} (x : X) : stopped_walk (fun _ _ => false) 5 x = 0%nat
  := idpath.

Example stopped_walk_up {X : Type} (x : X) : stopped_walk (fun _ _ => true) 3 x = 4%nat
  := idpath.

Example stopped_walk_return {X : Type} (x : X)
  : stopped_walk (fun k _ => match k with O => true | _ => false end) 4 x = 0%nat
  := idpath.
```

L1, L2 and F1, with `Y` and `hY : forall n x, 0 ≤ Y n x` in the context
for L2 and F1.

```coq
Lemma supermartingale_integral_le (Y : nat -> X -> R) `{!IsSuperMartingale mu F Y} (n : nat)
  : integral mu (Y n) ≤ integral mu (Y 0%nat).

Lemma nonneg_super_abs_le (n : nat)
  : integral mu (fun x => Rabs (- Y n x)) ≤ integral mu (Y 0%nat).

Theorem nonneg_supermartingale_convergence
  : {L : X -> R & IsIntegrable mu L
      * ae mu (fun x => Un_cv (fun n => Y n x) (L x))
      * ae mu (fun x => 0 ≤ L x)
      * (integral mu L ≤ integral mu (Y 0%nat))}%type.
```

The walk's context, then L3 to L5 and F2.

```coq
Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hone : mu ⊤ = 1)
  (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}
  (b : nat -> X -> Bool)
  (hb : forall k, F (S k) (fun x => Build_HProp (b k x = true)))
  (hfair : forall k A, F k A
     -> mu (fun x => Build_HProp (A x * (b k x = true))%type)
        = mu (fun x => Build_HProp (A x * (b k x = false))%type)).

Lemma stopped_walk_event (n m : nat) : F n (fun x => Build_HProp (stopped_walk b n x = m)).

Theorem ismartingale_stopped_walk
  : IsMartingale mu F (fun n => fun x => INR (stopped_walk b n x)).

(* before the sections *)
Lemma stopped_walk_limit {X : Type} (b : nat -> X -> Bool) (x : X) (l : R)
  (h : Un_cv (fun n => INR (stopped_walk b n x)) l)
  : l = 0.

Theorem stopped_walk_ae_zero (hfin : forall U, mu U <> infty)
  : ae mu (fun x => Un_cv (fun n => INR (stopped_walk b n x)) 0).

Theorem stopped_walk_integral (n : nat) : integral mu (fun x => INR (stopped_walk b n x)) = 1.

Theorem stopped_walk_not_l1
  : ~ Un_cv (fun n => integral mu (fun x => Rabs (INR (stopped_walk b n x) - 0))) 0.
```

(When typechecked, `ismartingale_stopped_walk` and
`stopped_walk_integral` were written with a local notation
`W n := fun x => INR (stopped_walk b n x)`; the forms above unfold it.)

**Already in Quince.** `Probability/Martingale`: `IsSuperMartingale`,
`IsSubMartingale`, `IsMartingale`, `issubmartingale_neg`,
`submartingale_integral_le`, `martingale_integral`.
`Probability/MartingaleConvergence`: `martingale_convergence`.
`Probability/Filtration`: `IsFiltration`. `Measure/IntegralAdditive`:
`fatou`. `Measure/Integrable`: `lintegral_integral`.
`Measure/IntegralLinear`: `integral_opp`. `Measure/IndicatorReal`:
`integral_rind`, `integrable_rind`. `Measure/AlmostEverywhere`: `ae`,
`ae_mono`. Quince has no non-negative supermartingale theorem, and no
random walk. Both prerequisites the row names are present: (b2) is
`MartingaleConvergence`, and the infinite products are
`Probability/InfiniteProduct` (`seq_infinite_prod`,
`seq_infinite_prod_reads_below`). F2 as stated needs the products only
for (b2c3) below.

**Obstacles.**

- `hfin` and `hone` are both hypotheses. `martingale_convergence` asks
  `mu U <> infty` for every predicate `U`, measurable or not, and
  `mu ⊤ = 1` does not give that for non-measurable `U`.
- `W n x = 0` is decidable, since `stopped_walk` is `nat`-valued; no
  real-number decision enters the walk.
- Durrett calls `X_n` a martingale "by Theorem 4.2.9", which is stated
  for supermartingales; the martingale case applies it to `X` and `−X`
  (the remark after Theorem 4.2.8, p. 220). L4 proves the property
  directly instead.

**Split.**

- (b2c1): L1, L2, F1 in `Probability/NonnegSupermartingale.v`.
  Durrett, Theorem 4.2.12, p. 222.
- (b2c2): `stopped_walk`, L3 to L5, F2 in `Probability/StoppedWalk.v`.
  Durrett, Example 4.2.13, p. 222, and Theorem 4.2.9, p. 220.
- (b2c3), optional: fair coins exist. Take `seq_infinite_prod` over
  `A := R` with every coordinate measure `pmeasure` of
  `(dirac 1 + dirac (−1))/2`, `b k ω` true when `0 < ω k`, decided by `Rle_lt_dec`, and
  `F k` the sets reading coordinates below `k`. `hfair` then follows from
  `seq_infinite_prod_reads_below` and the product of the first `k + 1`
  measures. Not typechecked: not attempted, because it needs a finite
  measure built from two `dirac`s and a filtration of cylinder sets,
  neither of which Quince has in this shape.

**Faults in the source.** None found.

**Checked against.** Durrett, pp. 220, 222 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Concentration (a2)

**Statements.**

- F1. Vershynin, Exercise 2.2.8, p. 17. An algorithm returns the correct
  answer with probability `1/2 + δ`, `δ > 0`; run it `N` times and take
  the majority vote. For any `ε ∈ (0, 1)`, the answer is correct with
  probability at least `1 − ε` as long as `N ≥ (1/(2δ²)) ln(1/ε)`.
- F2. Vershynin, Theorem 2.2.5, p. 17: for independent symmetric
  Bernoulli `X_1, …, X_N`, `a ∈ R^N` and any `t > 0`,
  `P{|Σ_{i=1}^N a_i X_i| ≥ t} ≤ 2 exp(−t²/(2‖a‖₂²))`.

Departures, on purpose.

- F1's votes are the indicators `f k ∈ [0, 1]` of wrong answers, in an
  independent sequence, with `E f k ≤ 1/2 − δ` (Vershynin: correct with
  probability exactly `1/2 + δ`). Ties count as errors, so the bound is
  on `P(Σ_{k<N} f k ≥ N/2)`.
- F2 takes `t ≥ 0` and asks `‖a‖₂ > 0` (the bound is undefined at
  `a = 0`). It allows `a_i = 0`, which the row's reading through
  `hoeffding_abs` does not: `hoeffding_abs` needs `a k < b k` for every
  `k`, so `a_i ≠ 0` for every index of the sequence.

**Route.**

1. L1: `2Nδ² ≥ ln(1/ε)` from the hypothesis on `N`, so
   `exp(−2Nδ²) ≤ exp(−ln(1/ε)) = ε` (`exp_ln`, `ln_exp`, monotonicity of
   `exp`).
2. L2: if `Σ_{k<N} f k ≥ N/2` and `E f k ≤ 1/2 − δ`, then
   `centred_sum P f N ≥ Nδ`; this is algebra over `sum_range`.
3. F1: `measure_mono` (with `measurable_ge_event`) and L2 move to the
   centred event; `hoeffding` with `a k = 0`, `b k = 1` has width `N`, and
   at `t = Nδ` gives `exp(−2(Nδ)²/N) = exp(−2Nδ²)`; then L1.
4. F2 by sub-Gaussian sums rather than `hoeffding_abs`, so `a_i = 0` is
   allowed. `hoeffding_lemma` on `[−1, 1]` gives each `r k` proxy `1`.
   `subgaussian_scal` gives `a k · r k` proxy `a_k²`.
   `independent_seq_compose` with `h k y = a k * y` keeps independence.
   `subgaussian_sum` gives proxy `Σ a_k²`, and `subgaussian_tail_abs`
   gives the bound.

**Lemmas in build order.** In a section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} ``,
as `Probability/Hoeffding` has, importing it and `Analysis/Ln`.

```coq
Lemma boosting_exp_le (eps delta N : R) (he : 0 < eps) (hd : 0 < delta)
  (hN : ln (1 / eps) / (2 * (delta * delta)) ≤ N)
  : exp (- (2 * (N * (delta * delta)))) ≤ eps.

Lemma majority_centred (f : nat -> X -> R) (delta : R)
  (he : forall k, expectation P (f k) ≤ 1 / 2 - delta) (N : nat) (x : X)
  (h : INR N / 2 ≤ sum_range (fun k => f k x) N)
  : INR N * delta ≤ centred_sum P f N x.

Theorem boosting (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
  (hi : IndependentRVSeq P f) (hf : forall k x, (0 ≤ f k x) * (f k x ≤ 1))
  (delta : R) (hd : 0 < delta) (he : forall k, expectation P (f k) ≤ 1 / 2 - delta)
  (eps : R) (he0 : 0 < eps) (he1 : eps < 1)
  (N : nat) (hN : ln (1 / eps) / (2 * (delta * delta)) ≤ INR N)
  : P (ge_event (fun x => sum_range (fun k => f k x) N) (INR N / 2)) ≤ eps.

Theorem hoeffding_rademacher (r : nat -> X -> R) (hm : forall k, IsMeasurableMap (r k))
  (hi : IndependentRVSeq P r) (hr : forall k x, (r k x = 1) + (r k x = - 1))
  (h0 : forall k, expectation P (r k) = 0)
  (a : nat -> R) (n : nat) (ha : 0 < sum_range (fun k => a k * a k) n) (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (fun x => sum_range (fun k => a k * r k x) n) t)
    ≤ 2 * exp (- (t * t) / (2 * sum_range (fun k => a k * a k) n)).
```

Tested in floating point: at `δ = 0.1`, `ε = 0.05` the least admissible
`N` is `150`, and `exp(−2 · 150 · 0.01) = 0.0498 ≤ 0.05`.

**Already in Quince.** `Probability/Hoeffding`: `hoeffding`,
`hoeffding_abs`, `centred_sum`, `hoeffding_width`, `subgaussian_sum`.
`Probability/SubGaussian`: `SubGaussian`, `hoeffding_lemma`,
`subgaussian_scal`, `subgaussian_tail_abs`, `abs_ge_event`.
`Probability/MarkovIntegral`: `ge_event`, `measurable_ge_event`.
`Probability/Independence`: `IndependentRVSeq`,
`independent_seq_compose`. `Measure/MeasureMonotone`: `measure_mono`.
`Analysis/Ln`: `exp_ln`, `ln_exp`. Quince lacks only F1, F2 and their
two lemmas.

**Obstacles.** None beyond bookkeeping. `hoeffding`'s width is
`sum_range (fun k => (1 - 0) * (1 - 0)) N`, which needs rewriting to
`INR N`.

**Split.** One session.

- (a2): L1, L2, F1, F2 in `Probability/Boosting.v`. Vershynin,
  Exercise 2.2.8 and Theorem 2.2.5, p. 17.

**Faults in the source.** None found.

**Checked against.** Vershynin, p. 17 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Concentration (b1b)

**Statements.** van Handel, section 3.2, p. 51; his `{F_k}_{k≤n}` is any
filtration.

- F1. Lemma 3.7 (Azuma). Suppose that for `k = 1, …, n`: (1) `Δ_k` is
  `F_k`-measurable and `E[Δ_k | F_{k−1}] = 0`; (2)
  `E[e^{λΔ_k} | F_{k−1}] ≤ e^{λ²σ_k²/2}` a.s. Then `Σ_{k=1}^n Δ_k` is
  subgaussian with variance proxy `Σ_{k=1}^n σ_k²`.
- F2. Corollary 3.9 (Azuma-Hoeffding). Suppose (1) as above, and (2)
  `A_k, B_k` are `F_{k−1}`-measurable with `A_k ≤ Δ_k ≤ B_k` a.s. Then
  `Σ Δ_k` is subgaussian with variance proxy
  `(1/4) Σ_{k=1}^n ‖B_k − A_k‖_∞²`, and for every `t ≥ 0`,
  `P[Σ_{k=1}^n Δ_k ≥ t] ≤ exp(−2t²/Σ_{k=1}^n ‖B_k − A_k‖_∞²)`.
- F3. Remark 3.8: `E[e^{λΔ_k} | F_{k−1}] ≤ e^{λ²σ_k²/2}` can hold only if
  `E[Δ_k | F_{k−1}] = 0`.
- Definitions: Definition 3.5, p. 48 (`σ²`-subgaussian: `ψ(λ) ≤ λ²σ²/2`
  for all `λ ∈ R`), with `ψ(λ) := log E[e^{λ(X−EX)}]` from p. 46, and
  Lemma 3.6 (Hoeffding), p. 48.

Departures, on purpose.

- Quince's index starts at `0`: `D k` is `F (k+1)`-measurable and
  conditioned on `F k`.
- The conditional statements are integrals against bounded non-negative
  `F k`-measurable weights `W`, the form `Probability/MartingaleDifference`'s
  `cond_hoeffding` uses: `E[W e^{λD}] ≤ e^{λ²s2/2} E[W]`
  (`CondSubGaussian`). For integrable `e^{λD}` this is equivalent to the
  a.s. conditional inequality.
- Quince's `SubGaussian` is uncentred, so it implies mean zero; under
  (1) that is van Handel's notion.
- F2 bounds `B_k − A_k ≤ L_k` everywhere, with `L_k` standing for
  `‖B_k − A_k‖_∞`. It also assumes `A_k`, `B_k` bounded, by `M_k`; van
  Handel does not, and the route needs it for the orthogonality step.

**Route.**

1. F3. From `e^u ≥ 1 + u`, for `λ > 0`:
   `λ E[W D] ≤ E[W e^{λD}] − E W ≤ (e^{λ²s2/2} − 1) E W`, with
   `W = rind A`. Divide by `λ` and let `λ ↓ 0`; since
   `(e^{λ²s2/2} − 1)/λ → 0`, this gives `E[D 1_A] ≤ 0`. For `λ < 0` the
   division reverses the inequality and gives `≥ 0`. `D 1_A` is
   integrable since `|y| ≤ e^y + e^{−y}`, with the hypothesis at
   `λ = ±1`, `W = 1`. No dominated convergence is needed.
2. F1, by induction on `n`, as `Azuma.azuma_mgf`:
   `E e^{λ S_{k+1}} ≤ e^{λ²σ_k²/2} E e^{λ S_k}`. The weight
   `e^{λ S_k}` is `F k`-measurable but unbounded. Apply `CondSubGaussian`
   to `W_m = min(e^{λ S_k}, m)` and let `m → ∞` by monotone convergence
   (`lintegral_sup_seq`), which also gives integrability of
   `e^{λ S_{k+1}}`.
3. L1, the conditional Hoeffding lemma with predictable bounds, as
   `cond_hoeffding` with the chord between `A k x` and `B k x`
   (`exp_chord`): `e^{λD} ≤ c0 + c1 D`, with `c0`, `c1` bounded
   `F k`-measurable functions of `A`, `B`. Then `E[W c1 D] = 0` by the
   step of `orthogonal_of_sets`. `c0 ≤ e^{λ²(B−A)²/8} ≤ e^{λ²L²/8}` by
   `hoeffding_chord`, which needs `A ≤ 0 ≤ B`: this holds almost
   everywhere, since on `U = {A > 0} ∈ F k`, `∫ D 1_U = 0` with `D > 0`
   forces `μ(U) = 0`. Handle `A = B` by shifting `B` to `B + η` and
   letting `η → 0`, as in (d2)'s L1.
4. F2: F1 with L1's proxies `L_k²/4`, then `subgaussian_tail`, as
   `Azuma.azuma_hoeffding`.

**Lemmas in build order.** In a section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} ``,
as `Probability/Azuma` has; the definition comes first.

```coq
Definition CondSubGaussian `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (G : (X -> HProp) -> Type) (D : X -> R) (s2 : R) : Type
  := forall (lam : R) (W : X -> R), @IsMeasurableMap X R G _ W
     -> forall c : R, (forall x, (0 ≤ W x) * (W x ≤ c))
     -> IsIntegrable (pmeasure P) (fun x => W x * exp (lam * D x))
        * (expectation P (fun x => W x * exp (lam * D x))
           ≤ exp (lam * lam * s2 / 2) * expectation P W).

Theorem cond_mean_zero (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
  (sub : forall U, G U -> is_measurable U) (D : X -> R) `{!IsMeasurableMap D} (s2 : R)
  (h : CondSubGaussian P G D s2) (A : X -> HProp) (gA : G A)
  : expectation P (fun x => D x * rind A x) = 0.

(* with (D : nat -> X -> R) (mD : forall k, @IsMeasurableMap X R (F (S k)) _ (D k)) *)
Theorem subgaussian_diff_sum (s2 : nat -> R) (hs : forall k, CondSubGaussian P (F k) (D k) (s2 k))
  (n : nat)
  : SubGaussian P (fun x => sum_range (fun k => D k x) n) (sum_range s2 n).
```

L1 and F2, in a subsection with
`(A B : nat -> X -> R) (mA : forall k, @IsMeasurableMap X R (F k) _ (A k)) (mB : forall k, @IsMeasurableMap X R (F k) _ (B k)) (hAB : forall k x, (A k x ≤ D k x) * (D k x ≤ B k x)) (L : nat -> R) (hL : forall k x, B k x - A k x ≤ L k) (M : nat -> R) (hM : forall k x, (Rabs (A k x) ≤ M k) * (Rabs (B k x) ≤ M k)) (h0 : forall k U, F k U -> expectation P (fun x => D k x * rind U x) = 0)`.

```coq
Lemma cond_hoeffding_predictable (k : nat)
  : CondSubGaussian P (F k) (D k) (L k * L k / 4).

Theorem azuma_predictable_subgaussian (n : nat)
  : SubGaussian P (fun x => sum_range (fun k => D k x) n) (sum_range (fun k => L k * L k) n / 4).

Theorem azuma_predictable (n : nat) (hw : 0 < sum_range (fun k => L k * L k) n)
  (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => sum_range (fun k => D k x) n) t)
    ≤ exp (- (2 * (t * t)) / sum_range (fun k => L k * L k) n).
```

Test, by hand: constant bounds `A k = a k`, `B k = b k` with
`L k = b k − a k` make F2 `Azuma.azuma_hoeffding` for the increments of
a martingale.

**Already in Quince.** `Probability/MartingaleDifference`:
`cond_hoeffding` (constant bounds), `orthogonal_of_sets`.
`Probability/Azuma`: `azuma_mgf` (the model for step 2),
`azuma_subgaussian`, `azuma_hoeffding`. `Probability/McDiarmidIncrement`:
`mgf_step`, the same step for the Doob martingale only; its header says
Lemma 3.7 and Corollary 3.9 are "neither ... proved in general here".
`Analysis/HoeffdingBound`: `exp_chord`, `hoeffding_chord`.
`Probability/SubGaussian`: `SubGaussian`, `subgaussian_tail`.
`Measure/Integral`: `lintegral_sup_seq`. Quince lacks the conditional
sub-Gaussian notion and all three statements.

**Obstacles.**

- A second σ-algebra beside the context's. Bind `G` as
  `(G : (X -> HProp) -> Type)` with `(sG : @IsSigmaAlgebra X G)`, as
  `MartingaleDifference` does, so that instance search does not take it
  for every implicit `is_measurable` (`pitfalls.md`, Instance search:
  missing or wrong instances).
- `orthogonal_of_sets` takes `IsLp mu 2 D`; bounded `D` (from `hM`)
  supplies it.
- van Handel's Corollary 3.9 applies Lemma 3.6 "conditionally on
  `F_{k−1}`", which assumes a conditional law. Quince has none, so L1 goes
  through the chord bound pointwise instead.

**Split.**

- (b1b1): `CondSubGaussian`, F3, F1 in `Probability/AzumaLemma.v`.
  van Handel, Lemma 3.7 and Remark 3.8, p. 51; Definition 3.5, p. 48.
- (b1b2): L1, F2 in `Probability/AzumaPredictable.v`. Corollary 3.9,
  p. 51; Lemma 3.6, p. 48.

**Faults in the source.** A gap in Remark 3.8 (p. 51): it says to
"consider (E[e^{λΔk} |Fk−1]−1)/λ as λ ↓ 0". That limit gives only
`E[Δ_k | F_{k−1}] ≤ 0`; equality also needs `λ ↑ 0`, which the hypothesis
for all `λ ∈ R` supplies. Checked on the rendered p. 51.

**Checked against.** Van Handel, p. 51 (rendered pages), p. 48 (page text).
The Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Concentration (c2)

**Statements.**

- Definitions, Vershynin, Proposition 2.7.1, p. 32: (d) "The MGF of |X|
  is bounded at some point, namely E exp(|X|/K4) ≤ 2"; (e), when
  `E X = 0`, `E exp(λX) ≤ exp(K₅²λ²)` for all `|λ| ≤ 1/K₅`. Definition
  2.7.5, p. 33: `‖X‖_ψ₁ = inf{t > 0 : E exp(|X|/t) ≤ 2}` (2.21).
- F1. Theorem 2.8.1, p. 36: for `X_1, …, X_N` independent, mean zero and
  sub-exponential, and every `t ≥ 0`,
  `P{|Σ_{i=1}^N X_i| ≥ t} ≤ 2 exp[−c min(t²/Σ‖X_i‖_ψ₁², t/max_i ‖X_i‖_ψ₁)]`,
  with `c > 0` an absolute constant.
- F2. Theorem 2.8.2, p. 37: with `a ∈ R^N` and `K = max_i ‖X_i‖_ψ₁`,
  `P{|Σ a_i X_i| ≥ t} ≤ 2 exp[−c min(t²/(K²‖a‖₂²), t/(K‖a‖_∞))]`.
- F3. Corollary 2.8.3, p. 37:
  `P{|(1/N) Σ X_i| ≥ t} ≤ 2 exp[−c min(t²/K², t/K) N]`.

Departures, on purpose.

- The constant is explicit, `c = 1/4`; the route proves
  `exp(−min(t²/(4σ²), t/(2M)))` for each tail.
- `‖X_i‖_ψ₁` is replaced by any `K_i > 0` with `E exp(|X_i|/K_i) ≤ 2`
  (`SubExponential`). The bounds increase with each `K_i`, and the
  infimum (2.21) is attained when it is positive: `exp(|X|/t_n)`
  increases to `exp(|X|/t*)` as `t_n ↓ t*`, so monotone convergence keeps
  the bound `2`. Hence the statements at `K_i = ‖X_i‖_ψ₁` are cases; this
  is the hint's reasoning, not Vershynin's. Quince defines no ψ₁ norm,
  and the rows need none.
- F1 asks `σ² = Σ K_i² > 0` and some `M > 0` with `K_i ≤ M` (the
  `max`), and it is stated over an independent sequence and its first
  `n` terms.
- F3 states the average as `(Σ_{k<N} f k)/N`.

**Route.**

1. L1, a numeric inequality: for `0 ≤ s ≤ 1` and `|y| ≤ s u`,
   `e^y − 1 − y ≤ s²(e^u − 1 − u)`. Proof: `e^y − 1 − y ≤ e^{|y|} − 1 − |y|`,
   since `sinh a ≥ a`. That function increases in `|y|`, and
   `φ(s u) ≤ s² φ(u)` for `φ(v) = e^v − 1 − v` holds termwise in the
   exponential series (`exp_term`, as `Analysis/ExpBernsteinBound` uses
   it).
2. L2, (d) ⇒ (e) with `K₅ = K₄ = K`. With `u = |f|/K` and `s = |λ|K ≤ 1`,
   `e^{λf} ≤ 1 + λf + λ²K²(e^{|f|/K} − 1)`. Take expectations:
   `≤ 1 + λ²K² ≤ exp(λ²K²)` (`exps_ineq1_le`, as `bernstein_mgf` does).
   `e^{λf}` is integrable, dominated by `e^{|f|/K}`. Vershynin proves
   (b) ⇔ (e) only and leaves (d) ⇒ (e) to the equivalences.
3. L3, scaling: `SubExpMgf f K` gives `SubExpMgf (a f) (|a| K)`, by
   substituting `λ a` for `λ`.
4. L4, the sum: `expectation_block_prod` multiplies the bounds, as in
   `BernsteinInequality.bernstein_mgf_sum`, for `|λ| M ≤ 1`.
5. F1: `chernoff` at `λ = min(t/(2σ²), 1/M)`. If `λ = t/(2σ²)`, the
   exponent `−λt + λ²σ²` is `−t²/(4σ²)`. Otherwise `λ = 1/M` and
   `σ²/M < t/2`, so the exponent is at most `−t/(2M)`. The lower tail
   follows from `−f`, and the two tails join by `prob_join_le`, as in
   `subgaussian_tail_abs`.
6. F2: L2, then L3 with `K_k = |a k| K`, `M = K A`, `σ² = K² Σ a_k²`.
7. F3: F2 at `a k = 1/N`, `A = 1/N`.

**Lemmas in build order.** L1 and the two definitions come before the
section; the rest are in a section with
`` `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} ``.

```coq
Lemma exp_remainder_scale (y u s : R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : Rabs y ≤ s * u)
  : exp y - 1 - y ≤ s * s * (exp u - 1 - u).

Definition SubExponential `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (K : R) : Type
  := IsIntegrable (pmeasure P) (fun x => exp (Rabs (f x) / K))
     * (expectation P (fun x => exp (Rabs (f x) / K)) ≤ 2).

Definition SubExpMgf `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (K : R) : Type
  := forall lam : R, Rabs lam * K ≤ 1
     -> IsIntegrable (pmeasure P) (fun x => exp (lam * f x))
        * (expectation P (fun x => exp (lam * f x)) ≤ exp (lam * lam * (K * K))).

Theorem subexp_mgf_of_subexponential (f : X -> R) `{!IsMeasurableMap f} (K : R) (hK : 0 < K)
  (h : SubExponential P f K) (h0 : expectation P f = 0)
  : SubExpMgf P f K.

Lemma subexp_mgf_scal (f : X -> R) (K a : R) (h : SubExpMgf P f K)
  : SubExpMgf P (fun x => a * f x) (Rabs a * K).
```

L4 and F1's one-sided tail, in a subsection with
`(f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f) (K : nat -> R) (hK : forall k, 0 ≤ K k) (hf : forall k, SubExpMgf P (f k) (K k))`;
`sum_range (fun k => K k * K k) n` is `σ²`.

```coq
Lemma subexp_mgf_sum (n : nat) (M : R) (hM : forall k, (k < n)%nat -> K k ≤ M)
  (lam : R) (hl : Rabs lam * M ≤ 1)
  : IsIntegrable (pmeasure P) (fun x => exp (lam * sum_range (fun k => f k x) n))
    * (expectation P (fun x => exp (lam * sum_range (fun k => f k x) n))
       ≤ exp (lam * lam * sum_range (fun k => K k * K k) n)).

Theorem bernstein_subexp_tail (n : nat) (hs : 0 < sum_range (fun k => K k * K k) n)
  (M : R) (hM0 : 0 < M) (hM : forall k, (k < n)%nat -> K k ≤ M) (t : R) (ht : 0 ≤ t)
  : P (ge_event (fun x => sum_range (fun k => f k x) n) t)
    ≤ exp (- Rmin (t * t / (4 * sum_range (fun k => K k * K k) n)) (t / (2 * M))).
```

F1 (both tails), F2 and F3.

```coq
Theorem bernstein_subexp (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
  (hi : IndependentRVSeq P f) (K : nat -> R) (hK : forall k, 0 ≤ K k)
  (hf : forall k, SubExpMgf P (f k) (K k)) (n : nat)
  (hs : 0 < sum_range (fun k => K k * K k) n) (M : R) (hM0 : 0 < M)
  (hM : forall k, (k < n)%nat -> K k ≤ M) (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (fun x => sum_range (fun k => f k x) n) t)
    ≤ 2 * exp (- Rmin (t * t / (4 * sum_range (fun k => K k * K k) n)) (t / (2 * M))).

Theorem bernstein_subexp_weighted (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
  (hi : IndependentRVSeq P f) (K : R) (hK : 0 < K) (hf : forall k, SubExponential P (f k) K)
  (h0 : forall k, expectation P (f k) = 0) (a : nat -> R) (n : nat)
  (ha : 0 < sum_range (fun k => a k * a k) n) (A : R) (hA0 : 0 < A)
  (hA : forall k, (k < n)%nat -> Rabs (a k) ≤ A) (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (fun x => sum_range (fun k => a k * f k x) n) t)
    ≤ 2 * exp (- Rmin (t * t / (4 * (K * K) * sum_range (fun k => a k * a k) n))
                      (t / (2 * K * A))).

Corollary bernstein_subexp_average (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
  (hi : IndependentRVSeq P f) (K : R) (hK : 0 < K) (hf : forall k, SubExponential P (f k) K)
  (h0 : forall k, expectation P (f k) = 0) (N : nat) (hN : (0 < N)%nat) (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (fun x => sum_range (fun k => f k x) N / INR N) t)
    ≤ 2 * exp (- (Rmin (t * t / (4 * (K * K))) (t / (2 * K)) * INR N)).
```

Tested in floating point:

- L1 on a grid of `s ∈ [0, 1]`, `u ∈ [0, 10)` and `y = ±su`, with no
  violation.
- L2 on `X = E − 1`, `E ~ Exp(1)`. Here `E exp(|X|/K) = 2` at
  `K ≈ 1.531`, and the ratio `E e^{λX}/exp(λ²K²)`, with
  `E e^{λX} = e^{−λ}/(1 − λ)`, is at most `1` on `|λ| ≤ 1/K` (maximum `1`
  at `λ = 0`).
- F3 against F2: at `a k = 1/N` the minimum is
  `N · min(t²/(4K²), t/(2K))`.

**Already in Quince.** `Probability/BernsteinInequality`:
`bernstein_mgf_sum` (the model for L4), `bernstein_mgf`.
`Probability/IndependentBlock`: `expectation_block_prod`, `block_prod`.
`Probability/SubGaussian`: `chernoff`, `measurable_exp_scal`,
`abs_ge_event`, `subgaussian_tail_abs` (the model for joining tails).
`Probability/ProbabilityMeasure`: `prob_join_le`.
`Probability/LebesgueExpectation`: `expectation`, `expectation_mono`,
`expectation_const`. `Analysis/ExpSeries`: `exp_term`.
`Analysis/ExpModel`: `exps_ineq1_le`. `Reals/MinMax`: `Rmin`.

What Quince lacks: Quince has no sub-exponential variables and no `ψ₁`
norm. A search at `2c4ebfcd` for "sub-exponential", "subexponential",
"psi_1", "ψ₁" and "orlicz" in `theories/` finds nothing relevant. Row
(c), `Probability/BernsteinInequality`, is the bounded case: it bounds
`|X| ≤ K` and uses `E X²`, and it supplies the proof pattern but no
definition this row can reuse. The definitions are therefore part of
this row, sub-node (c2a). With them the row is not blocked.

**Obstacles.**

- `/ K` at `K = 0` is junk in Quince's field, so `SubExponential` is
  used only with `0 < K`. `SubExpMgf` is written `Rabs lam * K ≤ 1` so
  that `K = 0` (the scaled variable `0 · f`) is allowed.
- Defining `‖X‖_ψ₁` itself would need the completeness axiom and the
  attainment argument above; nothing here needs it.

**Split.**

- (c2a): L1, `SubExponential`, `SubExpMgf`, L2, L3 in
  `Probability/SubExponential.v` (L1 may go to `Analysis/` as
  `ExpRemainder.v`). Vershynin, Proposition 2.7.1, p. 32, and
  Definition 2.7.5, p. 33.
- (c2b): L4, F1 to F3 in `Probability/BernsteinSubExp.v`. Vershynin,
  Theorems 2.8.1, p. 36, and 2.8.2 and Corollary 2.8.3, p. 37.

**Faults in the source.**

- Definition 2.7.5, p. 33, defines `‖X‖_ψ₁` as "the smallest K3 in
  property 3". The properties are labelled a–e, and (2.21) is property
  (d)'s `K₄`, not (c)'s `K₃`. Read "the smallest `K₄` in property (d)".
  Checked on the rendered p. 33.
- In the proof of b ⇒ e, p. 32, the step
  `E exp(λX) ≤ 1 + Σ_{p≥2} (λp)^p/(p/e)^p` bounds `λ^p E[X^p]` by
  `(λp)^p`. For `λ < 0` and odd `p` that fails: the left side can be
  positive while the right side is negative. Replace `λ` by `|λ|`
  (`|λ^p E[X^p]| ≤ |λ|^p E|X|^p ≤ (|λ|p)^p`); the conclusion stands for
  `|eλ| ≤ 1/2`. Checked on the rendered p. 32. The route above does not
  use this proof.

**Checked against.** Vershynin, pp. 31–33, 36–37 (rendered pages). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Concentration (d2)

**Statements.** van Handel, Theorem 3.11 (McDiarmid), p. 52: for
`X_1, …, X_n` independent, `f(X_1, …, X_n)` is subgaussian with variance
proxy `(1/4) Σ_{k=1}^n ‖D_k f‖_∞²`, and
`P[f(X_1, …, X_n) − Ef(X_1, …, X_n) ≥ t] ≤ e^{−2t²/Σ_{k=1}^n ‖D_k f‖_∞²}`.
`D_i f` is the discrete derivative, defined on the same page.

- F1. The sub-Gaussian form with bounded differences `c_i ≥ 0`, any of
  which may be `0`.
- F2. Its tail, for `Σ_{i<n} c_i² > 0` and `t ≥ 0`.
- F3. The degenerate case `Σ_{i<n} c_i² = 0`: the deviation is `0`
  everywhere. van Handel's tail reads `e^{−2t²/0}` there, so F3 is this
  hint's reading of it.

Departures, on purpose. The statements use `Probability/McDiarmidSharp`'s
setting: an independent sequence in a measurable space `Z`, and `g`
reading coordinates below `n` with bounded differences `c i` in place of
`‖D_i f‖_∞`. `c i ≥ 0` need not be assumed, since `gc` at `y = y'`
gives it (L2).

**Route.** The present files stay untouched; the row takes a limit.

1. L1: if `a ≤ φ(η)` for every `η > 0` and `φ` is continuous at `0`,
   then `a ≤ φ(0)` (by `Rle_of_le_plus` and continuity).
2. L2, compiled: `0 ≤ c i`.
3. F1. For `η > 0`, `c + η` satisfies `gc` and `hc`, so
   `mcdiarmid_subgaussian` gives proxy `Σ (c_k + η)²/4`. Take `z0` from
   `probability_merely`, as `mcdiarmid` does, since `SubGaussian` is a
   proposition. For each `λ`, integrability comes from any `η`, and the
   bound from L1 with
   `φ(η) = exp(λ² (Σ_{k<n} (c_k + η)²/4)/2)`, continuous by
   `continuity_exp` and `continuity_pt_comp`.
4. F2: F1 and `subgaussian_tail`, as `mcdiarmid_at`.
5. F3: every `c_k` with `k < n` is `0`, so `bounded_diff` makes `g`
   constant on sequences; the deviation is `g − E g = 0`
   (`expectation_const`).
6. An alternative, not taken: generalise `hoeffding_lemma` to `a ≤ b`
   and remove `hc` from the sections of `McDiarmidIncrement` and
   `McDiarmidSharp`. That edits two present files and their callers.

**Lemmas in build order.** L1 comes before the section; the section has
`McDiarmidSharp`'s context without `hc`:
`` `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} {Z : Type} `{IsSigmaAlgebra Z} (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f) (n : nat) (c : nat -> R) (g : (nat -> Z) -> R) (mg : IsMeasurableMap g) (gn : ...) (gc : ...) ``,
with the same local instances (`measurable_seq` and the rest).

```coq
Lemma le_of_forall_shift (a : R) (phi : R -> R) (hc : continuity_pt phi 0)
  (h : forall eta, 0 < eta -> a ≤ phi eta)
  : a ≤ phi 0.

Lemma bounded_diff_nonneg (z0 : Z) (i : nat) : 0 ≤ c i.
Proof.
  pose proof (gc i (fun _ => z0) (fun _ => z0) (fun _ _ => idpath)) as q.
  assert (e : g (fun _ => z0) - g (fun _ => z0) = 0) by cring_paths.
  rewrite e, Rabs_R0 in q. exact q.
Qed.

Theorem mcdiarmid_subgaussian_nonneg
  : SubGaussian P (deviation P f g) (sum_range (fun k => c k * c k) n / 4).

Theorem mcdiarmid_nonneg (hw : 0 < sum_range (fun k => c k * c k) n) (t : R) (ht : 0 ≤ t)
  : P (ge_event (deviation P f g) t) ≤ exp (- (2 * (t * t)) / sum_range (fun k => c k * c k) n).

Theorem deviation_zero_of_width (hw : sum_range (fun k => c k * c k) n = 0) (x : X)
  : deviation P f g x = 0.
```

**Already in Quince.** `Probability/McDiarmidSharp`:
`mcdiarmid_subgaussian` (it takes `hc : forall k, 0 < c k` and a point
`z0`), `mcdiarmid`, `mcdiarmid_at`. `Probability/McDiarmid`: `deviation`
(another `deviation` exists in `MDP/SampleComplexity` and
`Probability/EtemadiBounds`; import the right one).
`Analysis/BoundedDifferences`: `bounded_diff`.
`Probability/ProbabilityMeasure`: `probability_merely`.
`Probability/SubGaussian`: `subgaussian_tail`. `Reals/Inequalities`:
`Rle_of_le_plus`. `Analysis/ExpDerivative`: `continuity_exp`.
`Probability/LebesgueExpectation`: `expectation_const`. Where the
positivity enters: `McDiarmidIncrement`'s `increment_subgaussian` calls
`hoeffding_lemma`, which takes `a < b`, on the interval
`[a, a + c k]` that `BoundedOscillation.oscillation_interval` returns
(and that one needs no positivity).

**Obstacles.** None beyond L1's continuity argument. Name the new file
so that `deviation` resolves to `McDiarmid`'s.

**Split.** One session.

- (d2): L1, L2, F1 to F3 in `Probability/McDiarmidNonneg.v`. van Handel,
  Theorem 3.11, p. 52.

**Faults in the source.** None found.

**Checked against.** Van Handel, p. 52 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Concentration (d3)

**Statements.**

- F1. van Handel, Problem 3.6, p. 53: for the bin packing Problem 2.3,
  `P[|B_n − EB_n| ≥ t] ≤ 2e^{−2t²/n}`.
- Problem 2.3, p. 20, defines `B_n`: `X_1, …, X_n` are i.i.d. with values
  in `[0, 1]`, item sizes in bins of size `1`, and `B_n = f(X_1, …, X_n)`
  is the minimal number of bins needed to store the packages.

Departures, on purpose. The sizes form an independent sequence; F1 does
not use identical distribution. Each size is clamped into `[0, 1]`
before packing (`clamp01`), so `bins_needed` is defined on every real
sequence, and it agrees with `B_n` on sizes in `[0, 1]`. F1 asks
`n ≥ 1` and `t ≥ 0`.

**Route.** Prove the combinatorics first, then McDiarmid with `c_i = 1`.

1. `fits_in n x k` says some assignment `σ` puts items `i < n` into bins
   `σ i < k` with every load at most `1`. It is a proposition (`merely`),
   decidable by `ExcludedMiddle`, and true at `k = n` (L1: one item to a
   bin, clamped sizes `≤ 1`). `bins_needed n x` is the least such `k`, by
   `minimal_n`, with `minimal_n_is_minimal` for its minimality.
2. L2: `bins_needed` reads only the first `n` sizes.
3. L3: changing size `i` raises the count by at most one. Take an
   optimal packing for `y'` with `k'` bins and move item `i` into the new
   bin `k'`. The other loads only drop, since clamped sizes are
   non-negative, so `y` fits in `k' + 1` bins. If `i ≥ n`, L2 gives
   equality.
4. L4: L3 both ways gives `|B(y) − B(y')| ≤ 1`.
5. L5, measurability, the main work. Since `fits_in` is monotone in `k`
   and `bins_needed ≤ n`, `bins_needed n y = Σ_{k<n} 1[¬ fits_in n y k]`.
   Each `{y : fits_in n y k}` is a finite union over the assignments
   `{0, …, n−1} → {0, …, k−1}` of finite intersections of the sets
   `{y : Σ_{i∈S} clamp01 (y i) ≤ 1}`, each measurable through the
   coordinate maps of `measurable_seq`. To make the union visibly finite,
   restate `fits_in` over assignments coded by `c < k^n`, or over
   `Fin n → Fin k`, and prove it equivalent to the `σ` form.
6. F1: `mcdiarmid_subgaussian` with `c i = 1` (width `Σ_{k<n} 1 = n`),
   then `subgaussian_tail_abs` with proxy `n/4`:
   `2 exp(−t²/(2 · n/4)) = 2 exp(−2t²/n)`. (d2) is not needed, since
   every `c i = 1 > 0`.

**Lemmas in build order.** The definitions and L1 to L4 need only
`ExcludedMiddle`; L5 and F1 are in a section with `McDiarmidSharp`'s
context and local instances.

```coq
Definition clamp01 (y : R) : R := Rmax 0 (Rmin 1 y).

Definition bin_load (n : nat) (sigma : nat -> nat) (x : nat -> R) (j : nat) : R
  := sum_range (fun i => match dec (sigma i = j) with inl _ => clamp01 (x i) | inr _ => 0 end) n.

Example bin_load_empty (sigma : nat -> nat) (x : nat -> R) (j : nat) : bin_load 0 sigma x j = 0
  := idpath.

Definition fits_in (n : nat) (x : nat -> R) (k : nat) : Type
  := merely {sigma : nat -> nat & ((forall i, (i < n)%nat -> (sigma i < k)%nat)
                                   * (forall j, bin_load n sigma x j ≤ 1))%type}.

Lemma fits_in_self (n : nat) (x : nat -> R) : fits_in n x n.

Definition bins_needed `{ExcludedMiddle} (n : nat) (x : nat -> R) : nat
  := (minimal_n (fits_in n x) (fun k => LEM _ _) (tr (n; fits_in_self n x))).1.

Lemma bins_needed_reads_below (n : nat) (y y' : nat -> R)
  (h : forall j, (j < n)%nat -> y j = y' j)
  : bins_needed n y = bins_needed n y'.

Lemma bins_needed_change (n i : nat) (y y' : nat -> R) (h : forall j, j <> i -> y j = y' j)
  : (bins_needed n y <= S (bins_needed n y'))%nat.

Lemma bins_needed_diff (n i : nat) (y y' : nat -> R) (h : forall j, j <> i -> y j = y' j)
  : Rabs (INR (bins_needed n y) - INR (bins_needed n y')) ≤ 1.

Lemma measurable_bins_needed (n : nat) : IsMeasurableMap (fun y : nat -> R => INR (bins_needed n y)).

Theorem bin_packing_concentration (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
  (hi : IndependentSeq P f) (n : nat) (hn : (0 < n)%nat) (t : R) (ht : 0 ≤ t)
  : P (abs_ge_event (deviation P f (fun y => INR (bins_needed n y))) t)
    ≤ 2 * exp (- (2 * (t * t)) / INR n).
```

Test: `bins_needed` uses `ExcludedMiddle` and does not compute; the test
is `bin_load_empty` above, by `idpath`.

**Already in Quince.** `Probability/McDiarmidSharp`:
`mcdiarmid_subgaussian`. `Probability/McDiarmid`: `deviation`.
`Probability/SubGaussian`: `subgaussian_tail_abs`, `abs_ge_event`.
`Combinatorics/BoundedSearch`: `minimal_n`, `minimal_n_is_minimal`.
`Reals/MinMax`: `Rmin`, `Rmax`. `Measure/SequenceSigma`: the
`measurable_seq` instance used as a local instance in `McDiarmidSharp`.
`Hierarchy/RangeSum`: `sum_range`. Quince has no bin packing.

**Obstacles.**

- L5 is the hard step. A union over `σ : nat -> nat` is not finitely
  indexed, so the restatement over coded assignments in step 5 comes
  first.
- `fits_in` needs `%type` around its product inside `{ & }`. Under
  `hierarchy_scope`, `*` is `Mult` and the definition fails with "Cannot
  infer the implicit parameter Mult" (met while typechecking).
- `bins_needed` is not computable; examples about it must be proved, not
  computed.

**Split.**

- (d3a): `clamp01`, `bin_load`, `fits_in`, `bins_needed`, L1 to L4 in
  `Probability/BinPacking.v`. van Handel, Problem 2.3, p. 20.
- (d3b): the coded restatement, L5 and F1 in
  `Probability/BinPackingConcentration.v`. Problem 3.6, p. 53.

**Faults in the source.** None found.

**Checked against.** Van Handel, pp. 20, 53 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Convergence in distribution (b3)

The works read for this hint and the next six, to The central limit
theorem (c3): Ross, *Fundamentals of Stein's method*, Probability Surveys
8 (2011), arXiv 1109.1880v1; printed page = PDF page (offset 0).
Avigad, Hölzl and Serafin (AHS), *A formally verified proof of the
Central Limit Theorem*, arXiv 1405.7012v3; printed page = PDF page
(offset 0). Durrett, *Probability: Theory and Examples*, 5th edition,
version of January 11, 2019; PDF page = printed page + 8 (printed p. 69
is PDF p. 77, p. 120 is PDF p. 128). Not stored, and needed: Chen,
Goldstein and Shao, *Normal Approximation by Stein's Method* (Springer,
2011), Lemma 2.4, where Ross (p. 9) sends the reader for the proof of
his Lemma 2.5; Goldstein and Reinert's zero-bias paper, Ross's
reference [30], which his section 3.5.2 follows. Anything said of them
here is from memory and marked so.

Quince at `2c4ebfcd` defines neither zero bias nor the Wasserstein
distance. Its weak convergence files are `Probability/WeakConvergence`,
`WeakDistribution`, `WeakConverse`, `StepApprox` and `CentralLimitWeak`.

**Statements.** Durrett, 5th edition (2019-01-11), Theorem 2.3.4,
p. 69:

- F1. If `f` is continuous and `Xₙ → X` in probability, then
  `f(Xₙ) → f(X)` in probability.
- F2. If, in addition, `f` is bounded, then `E f(Xₙ) → E f(X)`.

Durrett proves both through Theorem 2.3.2 (convergence in probability
holds exactly when every subsequence has a further subsequence
converging almost surely, p. 68) and Theorem 2.3.3 (the same
subsequence test for convergence in a topological space, p. 68).
Quince has neither, so his proof is not followed.
Exercise 2.3.2, p. 69, asks for a direct proof of F1; the route below
is one.

**Route.**

1. `f0` alone is tight: given `ε > 0`, merely some `M > 0` has
   `P(|f0| > M) < ε`. Apply `tight_of_converges_in_distribution` to the
   constant sequence `f0`, which converges in distribution to itself by
   `converges_in_distribution_self`.
2. `g` is uniformly continuous on `[-(M+1), M+1]` (`Heine_cor2`). For
   `η > 0` take its modulus `d`, cut to `d ≤ 1`.
3. Off the two events `|f0| > M` and `|fₙ − f0| > d/2`, both `f0` and
   `fₙ` lie in `[-(M+1), M+1]` and within `d` of each other, so
   `|g(fₙ) − g(f0)| ≤ η`. So `P(|g(fₙ) − g(f0)| > η)` is at most the sum
   of the two probabilities (`prob_join_le` and monotonicity).
4. The first is `< ε/2` by step 1, the second `< ε/2` for large `n` by
   the hypothesis. This is F1.
5. F2: Quince's `converges_in_distribution_of_probability` gives weak
   convergence of the laws; `expectation_law` on both sides turns it
   into expectations on `X`. Use `expectation_law` as the pitfall below
   says, not `continuous_mapping`.

**Lemmas in build order.**

1. L1. `∀ ε > 0, merely ∃ M > 0, P(|f0| > M) < ε`.

```coq
Lemma tight_single (f0 : X -> R) `{!IsMeasurableMap f0} (eps : R) (he : 0 < eps)
  : merely {M : R & prod (0 < M) (P (level_gt (fun x => Rabs (f0 x)) M) < eps)}.
```

2. L2. If `d ≤ 1` is a modulus of `g` for `η` on `[-(M+1), M+1]`, then
   `P(|g(a) − g(f0)| > η) ≤ P(|f0| > M) + P(|a − f0| > d/2)`.

```coq
Lemma prob_far_continuous_le (g : R -> R) (a f0 : X -> R)
  `{!IsMeasurableMap a} `{!IsMeasurableMap f0} (cg : forall x, continuity_pt g x)
  (M eta d : R) (hd0 : 0 < d) (hd1 : d ≤ 1)
  (hm : modulus_upto g (- (M + 1)) (M + 1) eta d)
  : P (level_gt (fun x => Rdist (g (a x)) (g (f0 x))) eta)
    ≤ P (level_gt (fun x => Rabs (f0 x)) M) + P (level_gt (fun x => Rdist (a x) (f0 x)) (d / 2)).
```

3. F1.

```coq
Theorem converges_in_probability_continuous (f : nat -> X -> R)
  `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
  (g : R -> R) (cg : forall x, continuity_pt g x)
  (c : converges_in_probability P f f0)
  : converges_in_probability P (fun n x => g (f n x)) (fun x => g (f0 x)).
```

4. F2, as expectations on `X`.

```coq
Corollary converges_expectation_of_probability (f : nat -> X -> R)
  `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
  (g : R -> R) (cg : forall x, continuity_pt g x) (b : R) (hb : forall x, Rabs (g x) ≤ b)
  (c : converges_in_probability P f f0)
  : Un_cv (fun n => expectation P (fun x => g (f n x))) (expectation P (fun x => g (f0 x))).
```

All four sit in a section with `` `{Univalence} `{ExcludedMiddle} {X : Type}
`{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} ``,
as `Probability/ConvergenceInProbability` has. No cheap `Example` was
found; `ConvergenceInProbability`'s `close_in_probability_at` is the
model for one.

**Already in Quince.**

- `Probability/ConvergenceInProbability`: `close_in_probability`,
  `converges_in_probability`, `converges_in_distribution_of_probability`
  (F2 in law form).
- `Probability/Slutsky`: `tight_of_converges_in_distribution`.
- `Probability/WeakConvergence`: `converges_in_distribution_self`
  (an `Example`), `continuous_mapping_rv`.
- `Analysis/UniformContinuity`: `modulus_upto`, `Heine_cor2` (under
  `ExcludedMiddle`); `Analysis/ExtremeValue`: `continuous_on`.
- `Probability/ProbabilityMeasure`: `prob_join_le`;
  `Measure/MeasurableReal`: `level_gt`; `Probability/LebesgueExpectation`:
  `expectation_law`; `Probability/RandomVariable`: `law`.

The row adds F1 only; F2 is present as convergence in distribution, and
L4 is its two-line restatement on `X`.

**Obstacles.** `Heine_cor2` uses `ExcludedMiddle`, which the section has
anyway. Pitfalls, "Universes: measures and σ-algebras", section
"Measurable maps on `R`": `continuous_mapping` on a sequence of laws can
fail with "The term w has type T while it is expected to have type T";
prove such steps by `expectation_law`. Measurability of `g ∘ fₙ` should
be built where it is used (same section).

**Split.** One session: (b3), L1 to L4.

**Faults in the source.** None found.

**Checked against.** Durrett, p. 69 (rendered pages), p. 68 (page text). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Convergence in distribution (c)

**Statements.** AHS, arXiv 1405.7012v3, section 4.1, the Portmanteau
Theorem, p. 25: for probability measures `μₙ`, `μ` on `R` these are
equivalent:

- item 1, `μₙ ⇒ μ` (distribution functions converge at continuity
  points of the limit's);
- item 2, `∫ f dμₙ → ∫ f dμ` for every bounded `f` continuous almost
  everywhere;
- item 3, the same for every bounded continuous `f`;
- item 4, `μₙ(A) → μ(A)` for every Borel `A` with `μ(∂A) = 0`.

AHS give a sketch only (p. 26): 2 ⇒ 3 immediate, 3 ⇒ 1 by step
functions, 4 ⇒ 1 by `(-∞, x]`, 2 ⇒ 4 by the indicator being continuous
off the boundary, and 1 ⇒ 2 through Skorohod's theorem, all without
proofs. Durrett gives full proofs: Theorem 3.2.10, p. 120 (its second
part: `g` measurable, bounded, `P(X∞ ∈ D_g) = 0` give
`E g(Xₙ) → E g(X∞)`), and Theorem 3.2.11, pp. 120–121, part (iv) (Borel
`A` with `P(X∞ ∈ ∂A) = 0`). Both go through Skorokhod's representation,
Theorem 3.2.8, pp. 118–119, which is section 22's Characteristic
functions (c2b), absent.

The forms to prove, departing from the source as said:

- F1 (item 4). `μ(∂A) = 0` is stated as "almost every point is off the
  boundary": `ae (pmeasure Q0) (off_boundary A)`, where `off_boundary A x`
  says some ball about `x` lies in `A` or in its complement. Under
  `ExcludedMiddle` `∂A` is closed, hence Borel (`borel_closed`), and the
  two forms agree; the `ae` form needs no boundary set.
- F2 (item 2).
- F3. Items 1 to 4 equivalent, as one statement.

**Route.** The route avoids Skorokhod, using continuous approximants of
an indicator, so that the row is not blocked on section 22.

1. L1: a continuity point `t` of `distribution_function Q` is not an atom:
   `Q{t} = F(t) − lim F(t − 1/k) = 0`.
2. L2, L3: every `x ≠ t` is off the boundary of `(-∞, t]`; for `g`
   continuous at `x` with `g(x) ≠ t₁, t₂`, `x` is off the boundary of
   `{t₁ < g ≤ t₂}`.
3. L4: for nonempty `A`, `set_upper A k x = max 0 (1 − (k+1) d(x, A))` is
   continuous (`continuous_dist_set`), lies between `1_A` and `1`, and
   tends to `1_A(x)` at each `x ∈ A` and each `x` exterior to `A`
   (`dist_set_pos`). For empty `A`, `Q A = 0` for every `Q`.
4. L5: given `ε`, choose `k` with `E_{Q0} set_upper_k < Q0(A) + ε/2`
   (dominated convergence almost everywhere, the dominating function
   `1`), then `n` large by weak convergence for this one continuous
   bounded function: `Qₙ(A) ≤ E_{Qₙ} set_upper_k < Q0(A) + ε`.
5. F1: L5 for `A` and for its complement (off-boundary is symmetric in
   `A` and its complement) squeeze `Qₙ(A)`.
6. F2: take levels `t₀ < … < t_m` spanning `[-b, b]` with mesh `< ε`, at
   continuity points of the distribution function of the law of `g` under
   `Q0` (`monotone_continuity_point`, as `WeakConverse`'s grid does).
   L1 makes each `{g = t_j}` `Q0`-null, so almost every `x` is off the
   boundary of each cell `{t_j < g ≤ t_{j+1}}` (L3). The step function
   `Σ t_j 1(cell_j)` is within `ε` of `g`; F1 on each cell gives the
   step function's convergence (`StepApprox`'s `expectation_step_fn_close`
   pattern).
7. F3: item 1 ⇔ item 3 is `weak_conv_iff_distribution`; item 3 ⇒ item 2
   is F2; item 2 ⇒ item 3 is immediate; item 3 ⇒ item 4 is F1; item 4 ⇒
   item 1 is L2 and L1 with `A = ray_le t`.

**Lemmas in build order.** In a section with `` `{Univalence}
`{ExcludedMiddle} ``; from L5 on, also
`` (Q : nat -> (R -> HProp) -> R) `{forall n, IsProbabilityMeasure (Q n)}
(Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0} (w : weak_conv Q Q0) ``.

0. D1 (proposed definition). `x` is off the boundary of `A`.

```coq
Definition off_boundary (A : R -> HProp) (x : R) : Type
  := merely {d : R & prod (0 < d)
       ((forall y, Rdist y x < d -> A y) + (forall y, Rdist y x < d -> ~ A y))}.
```

1. L1. `F` continuous at `t` ⇒ `Q{t} = 0`.

```coq
Lemma atom_zero_of_continuity (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (t : R)
  (ct : continuity_pt (distribution_function Q) t)
  : Q (fun x => Build_HProp (x = t)) = 0.
```

2. L2. `x ≠ t` ⇒ `x` off the boundary of `(-∞, t]`.

```coq
Lemma off_boundary_ray (t x : R) (n : x <> t) : off_boundary (ray_le t) x.
```

3. L3. The level cell of a function continuous at `x`.

```coq
Lemma off_boundary_level (g : R -> R) (t1 t2 x : R) (cg : continuity_pt g x)
  (n1 : g x <> t1) (n2 : g x <> t2)
  : off_boundary (fun y => Build_HProp (prod (t1 < g y) (g y ≤ t2))) x.
```

4. L4 (proposed definition and four facts). `max 0 (1 − (k+1) d(x, A))`.

```coq
Definition set_upper (A : R -> HProp) (ne : merely {a : R & A a}) (k : nat) (x : R) : R
  := Rmax 0 (1 - INR (S k) * dist_set Rdist A ne x).
Lemma continuity_set_upper (A : R -> HProp) (ne : merely {a : R & A a}) (k : nat) (x : R)
  : continuity_pt (set_upper A ne k) x.
Lemma rind_le_set_upper (A : R -> HProp) (ne : merely {a : R & A a}) (k : nat) (x : R)
  : rind A x ≤ set_upper A ne k x.
Lemma set_upper_le_one (A : R -> HProp) (ne : merely {a : R & A a}) (k : nat) (x : R)
  : set_upper A ne k x ≤ 1.
Lemma set_upper_cv (A : R -> HProp) (ne : merely {a : R & A a}) (x : R)
  (hx : A x + merely {d : R & prod (0 < d) (forall y, Rdist y x < d -> ~ A y)})
  : Un_cv (fun k => set_upper A ne k x) (rind A x).
```

5. L5. The upper half of F1.

```coq
Lemma weak_conv_set_upper (A : R -> HProp) (mA : is_measurable A)
  (hA : ae (pmeasure Q0) (off_boundary A)) (eps : R) (he : 0 < eps)
  : merely {N : nat & forall n, (N <= n)%nat -> Q n A < Q0 A + eps}.
```

6. F1 (AHS item 4; Durrett Theorem 3.2.11 (iv)).

```coq
Theorem weak_conv_set (A : R -> HProp) (mA : is_measurable A)
  (hA : ae (pmeasure Q0) (off_boundary A))
  : Un_cv (fun n => Q n A) (Q0 A).
```

7. F2 (AHS item 2; Durrett Theorem 3.2.10, second part).

```coq
Theorem weak_conv_ae_continuous (g : R -> R) `{!IsMeasurableMap g} (b : R)
  (hb : forall x, Rabs (g x) ≤ b) (hc : ae (pmeasure Q0) (fun x => continuity_pt g x))
  : Un_cv (fun n => expectation (Q n) g) (expectation Q0 g).
```

8. F3, outside the section.

```coq
Theorem portmanteau `{Univalence} `{ExcludedMiddle} (Q : nat -> (R -> HProp) -> R)
  `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  : prod (prod
      ((forall t, continuity_pt (distribution_function Q0) t
         -> Un_cv (fun n => distribution_function (Q n) t) (distribution_function Q0 t))
       <-> weak_conv Q Q0)
      (weak_conv Q Q0
       <-> (forall g : R -> R, IsMeasurableMap g -> forall b, (forall x, Rabs (g x) ≤ b)
            -> ae (pmeasure Q0) (fun x => continuity_pt g x)
            -> Un_cv (fun n => expectation (Q n) g) (expectation Q0 g))))
      (weak_conv Q Q0
       <-> (forall A : R -> HProp, is_measurable A -> ae (pmeasure Q0) (off_boundary A)
            -> Un_cv (fun n => Q n A) (Q0 A))).
```

Test, with a proof that compiled:

```coq
Example off_boundary_ray_inside : off_boundary (ray_le 1) 0.
Proof.
  apply tr. exists 1. refine (Rlt_0_1, inl (fun y hy => _)).
  destruct (Rdist_lt_bounds _ _ _ hy) as [_ h]. change (y ≤ 1). linarith.
Qed.
```

**Already in Quince.**

- `Probability/WeakConvergence`: `weak_conv`, `converges_in_distribution`.
- `Probability/WeakConverse`: `weak_conv_iff_distribution` (item 1 ⇔
  item 3, the type checked by `Check`).
- `Probability/DistributionFunction`: `distribution_function`,
  `distribution_mono`, `distribution_right_continuous`.
- `Analysis/MonotoneContinuity`: `monotone_continuity_point`.
- `Probability/StepApprox`: `step_fn`, `step_fn_close`,
  `expectation_step_fn_close`.
- `Topology/DistSet`: `dist_set`, `dist_set_lipschitz`,
  `continuous_dist_set`, `dist_set_pos`, `dist_set_zero_iff`;
  `Topology/RealMetric`: the instance `ismetric_Rdist` (import it, or
  `dist_set Rdist` fails to find `IsMetric Rdist`).
- `Measure/Borel`: `ray_le`, `borel_closed`; `Measure/IndicatorReal`:
  `rind`.
- `Measure/AlmostEverywhere`: `ae`, `ae_of_all`; `Measure/AELimit`:
  `ae_cut`, `ae_countable`; `Measure/IntegralAE`: `integral_ae_eq`;
  `Measure/DominatedConvergence`: `dominated_convergence` (pointwise
  everywhere).

Quince lacks a dominated convergence theorem with almost-everywhere
convergence. Step 4 needs one for bounded functions and a probability
measure; build it from `dominated_convergence` by changing the
functions on the null set (`ae_cut`, `integral_ae_eq`), or prove the
bounded case directly.

**Obstacles.** Every step uses `ExcludedMiddle` (the distance to a set,
`borel_closed`, the case split on `A` empty). `Topology/Interior` takes
`PropResizing`; avoid it by working with `off_boundary` as stated.
Pitfalls, "Universes: measures and σ-algebras", section "Measurable maps
on `R`": the measurability of `set_upper` and of the cells of `g` should
be built where used. The step-function argument of step 6 needs the law
of `g` under `Q0`; `Probability/RandomVariable`'s `law` is the one to
use, with `expectation_law`.

**Split.**

- (x1) D1, L1 to L5 and F1: the set form. AHS p. 25 item 4; Durrett
  Theorem 3.2.11 (iv), p. 120.
- (x2) F2 and F3. AHS p. 25 items 1 to 3; Durrett Theorem 3.2.10,
  p. 120.

**Faults in the source.** None. AHS leave the proofs out (p. 26, sketch
only); Durrett's proofs are complete.

**Checked against.** Avigad, Hölzl and Serafin, pp. 25–26 (rendered pages);
Durrett, p. 120 (rendered pages), p. 118 (page text). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Convergence in distribution (c2)

**Statements.**

- F1. `n` distinct points each of mass at least `δ` have
  `n δ ≤ μ(R)`. Not stated by AHS; the counting step of the usual proof.
- F2. AHS, arXiv 1405.7012v3, section 4.1, p. 26, the Isabelle lemma
  `countable_atoms`: the set of `x` with `μ{x} > 0` is countable. AHS
  give the statement and no proof. Durrett, Exercise 1.2.3, p. 14, asks
  to show that a distribution function has at most countably many
  discontinuities; an exercise, without proof. His section 3.2, p. 116,
  uses it.
- F3. AHS, p. 26, in prose: every open interval holds a point of
  measure zero, which they use to choose continuity points; for a
  probability measure.

**Route.**

1. F1 by finite additivity: the points are disjoint measurable
   singletons (`measurable_point`), their union has measure at most
   `μ(R)` (monotonicity).
2. For each `k`, `S_k = {x : μ{x} > μ(R)/(k+1)}` has at most `k` points
   by F1. Every atom lies in some `S_k`.
3. Under `ExcludedMiddle` the order on `R` is decidable, so a finite
   `S_k` has exactly one strictly increasing list of its points. That
   list is unique, so the mere existence of a list gives the list itself
   (unique choice), with no countable choice. Build the list by repeated
   use of excluded middle on "some point of `S_k` is not yet listed",
   at most `k + 1` times.
4. The lists over all `k` give a surjection `nat → maybe {x & 0 < μ{x}}`
   (pair `k` with a position, `countable_prod`, `countable_nat`). This
   is F2.
5. F3: `distribution_function Q` is monotone, so
   `monotone_continuity_point` gives a continuity point `x ∈ (a, b)`;
   (c)'s L1, `atom_zero_of_continuity`, gives `Q{x} = 0`. F2 is not
   needed for F3.

**Lemmas in build order.** In a section with `` `{Univalence}
`{ExcludedMiddle} (mu : (R -> HProp) -> R) `{!IsFiniteMeasure mu} ``.

1. F1.

```coq
Theorem atoms_finite (n : nat) (x : Fin n -> R) (inj : forall i j, x i = x j -> i = j)
  (delta : R) (hd : forall i, delta ≤ mu (point (x i)))
  : INR n * delta ≤ mu ⊤.
```

2. F2.

```coq
Theorem countable_atoms : IsCountable {x : R & 0 < mu (point x)}.
```

3. F3, outside the section.

```coq
Corollary exists_non_atom `{Univalence} `{ExcludedMiddle} (Q : (R -> HProp) -> R)
  `{!IsProbabilityMeasure Q} (a b : R) (hab : a < b)
  : {x : R & prod (prod (a < x) (x < b)) (Q (point x) = 0)}.
```

No `Example` was cheap; the case tested by hand is `n = 1`, `δ = 1`,
the point mass at `0`, where F1 reads `1 ≤ 1`.

**Already in Quince.**

- `Combinatorics/Countable`: `IsCountable` (merely a surjection
  `nat → maybe X`), `countable_surjection`, `countable_image`,
  `countable_nat`, `countable_prod`, `countable_sum`,
  `countable_decidable_subtype`. `Combinatorics/CountableEmbed` and
  `Uncountable` (`IsUncountable`), `Analysis/RealsUncountable`
  (`real_outside_sequence`, `uncountable_R`).
- `Measure/LebesgueIntervals`: `point`, `measurable_point`.
- `Measure/FiniteMeasure`: `IsFiniteMeasure` (`measure_sigma_additive`);
  `Probability/ProbabilityMeasure`: `IsProbabilityMeasure`.
- `Analysis/MonotoneContinuity`: `monotone_continuity_point`, which
  already gives what F3 needs; its header says AHS used the count of
  atoms there, and Quince avoided it by nested intervals.

**Obstacles.** Use `IsCountable` as defined, a mere surjection; do not
introduce a second countability notion. The only choice point is step 3:
do not assume `HasTrChoice 0 nat` to pick a list for each `k`; the
sorted list is unique, so unique choice suffices. `⊤` on `R -> HProp`
needs HoTT `Universes.TruncType` and Quince `Hierarchy.CompleteLattice`
and `Subsets` imported.

**Split.** One session: (c2), F1 to F3. The map puts (c2) over (c); F3
needs only (c)'s L1, `atom_zero_of_continuity`, which (c2) may prove
first if it lands before (c).

**Faults in the source.** None. AHS state the lemma without proof;
Durrett leaves it as an exercise.

**Checked against.** Avigad, Hölzl and Serafin, p. 26 (rendered pages);
Durrett, p. 14 (rendered pages), p. 116 (page text). The Quince declarations
named were found by `git grep` at `ff165b0d`; the statements typecheck at
`2c4ebfcd`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## The central limit theorem (a2)

**Statements.** Ross, arXiv 1109.1880v1, Lemma 2.5, p. 9. `f_h` is the
bounded solution of `f'(w) − w f(w) = h(w) − Φ(h)` (2.6), `Φ(h) = E h(Z)`:

- F1. `h` bounded: `‖f_h‖ ≤ √(π/2) ‖h − Φ(h)‖`.
- F2. `h` bounded: `‖f_h'‖ ≤ 2 ‖h − Φ(h)‖`.
- F3. `h` absolutely continuous: `‖f_h‖ ≤ 2 ‖h'‖`.
- F4. `‖f_h'‖ ≤ √(2/π) ‖h'‖`.
- F5. `‖f_h''‖ ≤ 2 ‖h'‖`.

Ross gives no proof; he refers to his [24], Lemma 2.4 (Chen, Goldstein
and Shao), not stored. Quince's equation is the same with `c = Φ(h)`:
`stein_d1 h c f w = w f(w) + (h w − c)` is `f'`.

The proofs below give F3 in the sharper form `‖f_h‖ ≤ ‖h'‖`, and the
other four constants as Ross has them. Each constant was checked
numerically (mpmath, 30 to 40 digits, scripts `stein_constants.py`,
`stein_kernel_check.py`, `kernel_forms.py`): none of Ross's fails.
F1's `√(π/2)` is attained, by `h = 1(w ≤ 0)` at `w = 0` (ratio
`1.253314`). F2's `2` is a supremum, approached as `w → ∞`, not
attained. For `‖h'‖ ≤ 1`, the kernel bound of `|f_h(w)|` is exactly `1`
for every `w`, attained by `h(x) = x` (`f_h = −1`); F4's `√(2/π)` is
attained at `w = 0` by `h = |x|` (`f_h'(0) = −0.79788`); F5's `2` is the
supremum of the kernel bound at every `w`. Direct tests: `h = |x|` gives
`sup |f| = 0.870`, `sup |f'| = 0.798`; `h = sin` gives `0.725`, `0.350`,
and `sup |f''| = 0.275`.

The row adds all five: Quince's `SteinBounded` has `2 M` for `|g|` and
`|w g|` and `3 M` for `|g'|` (`M` bounding `|h − c|`), and
`SteinSolution`'s `stein_solution` has `|f| ≤ 2 (Hb + |c|)`,
`|f'| ≤ 3 (Hb + |c|)`, `|f''| ≤ 3 (2 (Hb + |c|) + H₁)`, which depend on
`Hb`, a bound of `|h|`; F3 to F5 depend on `‖h'‖` alone.

**Route.**

1. Item 1, in `NormalTail`'s setting (`Φ' = k φ`, `|k| ≤ M`, `Φ → I` at
   both ends). For `x > 0`, `Φ(x) + M φ(x)/x` decreases and
   `Φ(x) − M φ(x)/x` increases (derivatives `(k − M) φ − M φ/x²` and
   `(k + M) φ + M φ/x²`), and both tend to `I`; so
   `|I − Φ(x)| |x| ≤ M φ(x)`. Reflect for `x < 0` (`derivable_reflect`).
   This is L1, the sharp form of `stein_tail`.
2. With `T(x) = ∫_x^∞ φ`, `Φ ± M T` is monotone on `x > 0`, so
   `|I − Φ(x)| ≤ M T(x)`; and `T/φ` decreases on `x ≥ 0` (its derivative
   is `(x T − φ)/φ ≤ 0` by the Mills bound), so `T(x)/φ(x) ≤ T(0)/φ(0)
   = √(π/2)`. This is L3.
3. F1, F2: in `SteinBounded`'s setting `g = (Φ − I)/φ` up to sign, so L3
   gives `|g| ≤ √(π/2) M`, L1 gives `|w g| ≤ M`, and
   `|g'| = |w g + k| ≤ 2 M`.
4. Item 2. Let `Φ` be the standard normal distribution function (L4).
   Integrate by parts: `h(w) − c = A − B` with
   `A = ∫_{-∞}^w h' Φ`, `B = ∫_w^∞ h' (1 − Φ)` (L7). The bounded
   solution is `f(w) φ(w) = −((1 − Φ(w)) A + Φ(w) B)` (L8; uniqueness of
   the bounded solution is `bounded_solution` with `k = 0`).
5. F3 sharp: `|f(w)| φ(w) ≤ ‖h'‖ ((1 − Φ) ∫_{-∞}^w Φ + Φ ∫_w^∞ (1 − Φ))`,
   and by L6 the bracket is exactly `φ(w)`. So `‖f‖ ≤ ‖h'‖`.
6. F4: `f' = w f + h − c` is again a kernel integral against `h'`; its
   kernel's total mass at `w ≥ 0` is `2 D (w + D)/φ` with
   `D = φ − w (1 − Φ)`, and L9 bounds it by `2 φ(0) = √(2/π)`. The case
   `w < 0` follows by reflection.
7. F5: `f'' = f + w f' + h'` (`stein_d2`); `f'' − h'` is a kernel integral
   against `h'` whose kernel has total absolute mass exactly `1` at every
   `w` (by L6's identities; checked numerically in
   `stein_kernel_check.py`), so `‖f''‖ ≤ 2 ‖h'‖`.

**Lemmas in build order.** Under `` `{ExcludedMiddle} ``. Item 1 in the
contexts of `NormalTail`'s `stein_tail` and of `SteinBounded`'s section
`Bounded`; item 2 in a section with
`(Phi : R -> R) (dPhi : forall x, derivable_pt_lim Phi x (std_normal x))
(lb : limit_bot Phi 0) (lt : limit_top Phi 1)` and, from L7, `h h'` with
`h'` continuous and bounded by `H1`, `|h| ≤ Hb`, and `c` with
`is_expectation (normal_density 0 1 Rlt_0_1) h c`.

1. L1. `|I − Φ(x)| |x| ≤ M φ(x)`.

```coq
Lemma stein_tail_mult (x : R) : Rdist I (Phi x) * Rabs x ≤ M * std_normal x.
```

2. L2. The normal tail `T`, `T' = −φ`, `T → 0` at `∞`, `T(0) = 1/2`.

```coq
Lemma std_normal_tail
  : {T : R -> R & prod (prod (forall x, derivable_pt_lim T x (- std_normal x)) (limit_top T 0))
                       (T 0 = / 2)}.
```

3. L3. `|I − Φ(x)| ≤ √(π/2) M φ(x)`.

```coq
Lemma stein_tail_sqrt (x : R) : Rdist I (Phi x) ≤ sqrt (pi / 2) * M * std_normal x.
```

4. F1, F2, and `|w g| ≤ M`, in `SteinBounded`'s context
   `(g k : R -> R) (M G : R) (hk : forall x, Rabs (k x) ≤ M)
   (hg : forall w, derivable_pt_lim g w (w * g w + k w)) (hG : forall w, Rabs (g w) ≤ G)`.

```coq
Corollary solution_bound_sharp (w : R) : Rabs (g w) ≤ sqrt (pi / 2) * M.
Corollary solution_mult_bound_sharp (w : R) : Rabs (w * g w) ≤ M.
Corollary solution_deriv_bound_sharp (w : R) : Rabs (w * g w + k w) ≤ 2 * M.
```

5. L4. The standard normal distribution function exists.

```coq
Lemma std_normal_cdf
  : {Phi : R -> R & prod (prod (forall x, derivable_pt_lim Phi x (std_normal x)) (limit_bot Phi 0))
                         (limit_top Phi 1)}.
```

6. L5. The Mills bounds, for `w ≥ 0`: `w (1 − Φ(w)) ≤ φ(w)` and
   `w φ(w) ≤ (1 + w²)(1 − Φ(w))`.

```coq
Lemma mills_upper (w : R) (hw : 0 ≤ w) : w * (1 - Phi w) ≤ std_normal w.
Lemma mills_lower (w : R) (hw : 0 ≤ w) : w * std_normal w ≤ (1 + w * w) * (1 - Phi w).
```

7. L6. `∫_{-∞}^w Φ = w Φ(w) + φ(w)` and `∫_w^∞ (1 − Φ) = φ(w) − w (1 − Φ(w))`.

```coq
Lemma cdf_integral_left (w : R) : is_improper_to Phi w (w * Phi w + std_normal w).
Lemma cdf_integral_right (w : R)
  : is_improper_from (fun z => 1 - Phi z) w (std_normal w - w * (1 - Phi w)).
```

8. L7. Integration by parts: `h(w) − c = A − B`.

```coq
Lemma stein_ibp (w A B : R) (hA : is_improper_to (fun z => h' z * Phi z) w A)
  (hB : is_improper_from (fun z => h' z * (1 - Phi z)) w B)
  : h w - c = A - B.
```

9. L8. The kernel form of the bounded solution.

```coq
Lemma stein_kernel (f : R -> R) (df : forall w, derivable_pt_lim f w (stein_d1 h c f w))
  (G : R) (bf : forall w, Rabs (f w) ≤ G) (w A B : R)
  (hA : is_improper_to (fun z => h' z * Phi z) w A)
  (hB : is_improper_from (fun z => h' z * (1 - Phi z)) w B)
  : f w * std_normal w = - ((1 - Phi w) * A + Phi w * B).
```

10. L9. `D (w + D) ≤ φ(0) φ(w)`, `D = φ(w) − w (1 − Φ(w))`.

```coq
Lemma kernel_d1_le (w : R)
  : (std_normal w - w * (1 - Phi w)) * (w + std_normal w - w * (1 - Phi w))
    ≤ / sqrt (2 * pi) * std_normal w.
```

11. F1 to F5 together, F3 in the sharper form.

```coq
Theorem stein_solution_sharp (M0 : R) (hM0 : forall x, Rabs (h x - c) ≤ M0)
  : {f : R -> R & prod
      (prod (forall w, derivable_pt_lim f w (stein_d1 h c f w))
            (forall w, derivable_pt_lim (stein_d1 h c f) w (stein_d2 h c h' f w)))
      (prod (prod (forall w, Rabs (f w) ≤ sqrt (pi / 2) * M0)
                  (forall w, Rabs (stein_d1 h c f w) ≤ 2 * M0))
            (prod (prod (forall w, Rabs (f w) ≤ H1)
                        (forall w, Rabs (stein_d1 h c f w) ≤ sqrt (2 / pi) * H1))
                  (forall w, Rabs (stein_d2 h c h' f w) ≤ 2 * H1)))}.
```

Test, with a proof that compiled (L1 at `x = 0`):

```coq
Example stein_tail_mult_at_zero (I Px M : R) : Rdist I Px * Rabs 0 = 0.
Proof. rewrite Rabs_R0. cring_paths. Qed.
```

L5 and L9 were checked on the grid `[-12, 12]` (step `0.005`, 40
digits, `kernel_forms.py`): the least slack is `≥ 0`, and L9 holds with
equality at `w = 0`. L6 was checked by differentiating: the derivative
of `w Φ(w) + φ(w)` is `Φ(w)`, and both sides vanish at `−∞`.
No proof of L9 was found in a stored source. From memory, not checked:
the Ornstein–Uhlenbeck (Mehler) representation
`f_h'(w) = −∫₀¹ (2√(1−t))⁻¹ E[Z h'(√t w + √(1−t) Z)] dt` gives F4 in one
line; a session may prefer it to L9.

**Already in Quince.**

- `Probability/NormalTail`: `stein_tail`
  (`Rdist I (Phi x) * (1 + Rabs x) ≤ 2 * M * std_normal x`), `mills`,
  `mills_le`, `mills_one_side`, `right_limit`, `derivable_reflect`.
- `Probability/SteinBounded`: `bounded_solution`, `solution_bound`,
  `solution_mult_bound`, `solution_deriv_bound`,
  `derivable_solution_normal`.
- `Probability/SteinSolution`: `stein_d1`, `stein_d2`, `stein_first`,
  `stein_solution`, `normal_expectation_exists`, `primitive_limits`,
  `improper_of_limits`.
- `Probability/NormalDensity`: `std_normal`, `std_normal_pos`,
  `std_normal_opp`, `std_normal_vanishes`, `normal_density`,
  `normal_total`; `Probability/Density`: `is_cdf`, `cdf_unique`,
  `is_expectation`.
- `Analysis/ImproperLine`: `is_improper_to`; `Analysis/Improper`:
  `is_improper_from`; `Analysis/LimitAtInfinity`: `limit_top`,
  `limit_bot`.

Quince has no standard normal distribution function as a function
(only `is_cdf`), no normal tail and no Mills bound in the forms L5.

**Obstacles.** Ross's item 2 is for absolutely continuous `h`; the
statement here takes `h` derivable with a continuous bounded `h'`,
narrower, because integration by parts in Quince goes through the
fundamental theorem for continuous integrands. That is all (c) needs.
`SteinSolution`'s `stein_solution` takes `h'` bounded but not
continuous; keep it, do not replace it. All the analysis here is
first-year calculus; no choice is used.

**Split.**

- (x1) Item 1: L1, L2, L3, F1, F2 (lemma 4). Ross Lemma 2.5 item 1, p. 9.
- (x2) Item 2, F3: L4 to L8 and the bound `‖f‖ ≤ ‖h'‖`. Ross Lemma 2.5
  item 2, p. 9.
- (x3) F4 and F5: L9 and `stein_solution_sharp`. Ross Lemma 2.5 item 2,
  p. 9. L9 is the one step without a source proof.

**Faults in the source.** Not a fault in a result: Ross calls the lemma
"Proposition 2.5" when he uses it on pp. 9–10 (checked on the rendered
pages); it is Lemma 2.5. F3's constant `2` is valid but not sharp: the
kernel proof gives `1` (numerical check above).

**Checked against.** Ross, pp. 9–10 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The central limit theorem (c)

**Statements.** Ross, arXiv 1109.1880v1:

- F1. Theorem 3.1, p. 10: for `W` and `Z ~ N(0, 1)`, with
  `𝓕 = {f : ‖f‖, ‖f''‖ ≤ 2, ‖f'‖ ≤ √(2/π)}`,
  `d_W(W, Z) ≤ sup_{f ∈ 𝓕} |E[f'(W) − W f(W)]|` (3.1). The Wasserstein
  distance `d_W` is defined through (1.1) with the 1-Lipschitz `h`, p. 5.
- F2. Theorem 3.2, p. 10: `X₁, …, Xₙ` independent, `E|Xᵢ|⁴ < ∞`,
  `E Xᵢ = 0`, `E Xᵢ² = 1`, `W = (Σ Xᵢ)/√n`:
  `d_W(W, Z) ≤ n^{-3/2} Σ E|Xᵢ|³ + (√2/(√π n)) √(Σ E Xᵢ⁴)`. Through
  Lemma 3.3, (3.2) to (3.4), pp. 10–11, and Lemma 3.4, (3.5), p. 11:
  `|E[f'(W) − W f(W)]| ≤ (‖f''‖/(2 n^{3/2})) Σ E|Xᵢ|³ + (‖f'‖/n) √(Σ E Xᵢ⁴)`.
- F3. Definition 3.10, p. 28: for `E W = 0`, `Var W = σ² < ∞`, `W^z` has
  the zero-bias distribution when `E[W f(W)] = σ² E[f'(W^z)]` for all
  absolutely continuous `f` with `E|W f(W)| < ∞`. Proposition 3.19,
  p. 28 (proof p. 29): it exists, is unique, and has density
  `p^z(w) = σ^{-2} E[W 1(W > w)] = −σ^{-2} E[W 1(W ≤ w)]` (3.32).
- F4. Theorem 3.22, p. 31 (proof pp. 31–32): for the triangular array of
  p. 30 with `Var(Wₙ) = 1`, `Iₙ` independent with `P(Iₙ = i) = σ²_{i,n}`
  and `X^z_{i,n}` zero-bias versions independent of all else, the
  Lindeberg condition (3.34), p. 30, holds exactly when
  `X^z_{Iₙ,n} → 0` in probability (3.35).

Quince has no `d_W`. The forms below state each bound over the test
functions directly: "for every bounded 1-Lipschitz `h` with normal
expectation `c`, `|E h(W) − c| ≤ K`". The supremum of the left side over
those `h` is `d_W` for bounded `h`; boundedness is kept because
`normal_expectation_exists` needs it. F4 is stated in law form, with
zero-bias laws `Qz` in place of variables on one space.

**Route.**

1. (x1) For bounded 1-Lipschitz `h`, smooth by the window average
   `h_ε(x) = ε⁻¹ ∫_x^{x+ε} h` (D2). It is `C¹` with
   `h_ε' = (h(x+ε) − h(x))/ε`, so `|h_ε'| ≤ 1` and `h_ε'` is continuous,
   and `|h_ε − h| ≤ ε/2`.
2. (x1) Apply (a2)'s `stein_solution_sharp` to `h_ε`: its `f` has
   `‖f‖ ≤ 1 ≤ 2`, `‖f'‖ ≤ √(2/π)`, `‖f''‖ ≤ 2`, and
   `E f'(W) − E W f(W) = E h_ε(W) − c_ε` (L11, the step inside
   `SteinTransfer`'s proof). So `|E h_ε(W) − c_ε| ≤ K`.
3. (x1) `|E h(W) − E h_ε(W)| ≤ ε/2` and `|c − c_ε| ≤ ε/2`; for all
   `ε > 0`, `|E h(W) − c| ≤ K + ε`. This is F1.
4. (x2) The first step of Ross's Lemma 3.3, in other words:
   `E[W f(W)] = n^{-1/2} Σ E[Xᵢ (f(W) − f(Wᵢ))]`, with `Wᵢ` the
   normalised leave-out sum, since `E[Xᵢ f(Wᵢ)] = 0` (independence of `Xᵢ` and the leave-out sum,
   `expectation_leave_out_product`). Taylor's bound gives the first term
   of (3.5). The second is `E[f'(W) (1 − n^{-1} Σ Xᵢ²)]`, bounded by
   `‖f'‖ n^{-1} E|Σ (1 − Xᵢ²)|`.
5. (x2) L13: `E|Σ (1 − Xᵢ²)| ≤ √(E (Σ (1 − Xᵢ²))²) = √(Σ (E Xᵢ⁴ − 1))
   ≤ √(Σ E Xᵢ⁴)` (Cauchy–Schwarz, then `variance_sum` for the centred
   independent `Xᵢ² − 1`).
6. (x2) F2: L14 with `B₁ = √(2/π)`, `B₂ = 2` gives
   `n^{-3/2} Σ E|Xᵢ|³ + (√(2/π)/n) √(Σ E Xᵢ⁴)`, and
   `√(2/π) = √2/√π`; then F1.
7. (x3) Define zero bias over `C¹` test functions with a continuous
   bounded derivative (D3). From the identity alone, with `g'` running
   through ramps that decrease to `1((-∞, t])`, the distribution function
   is `Qz(-∞, t] = σ^{-2} E[W (W − t) 1(W ≤ t)]` (L16); the identity
   with `E W = 0` handles the constant of integration. So a zero-bias law
   is unique, and the narrower test class loses nothing.
8. (x3) L17: the tail `σ² Qz(|u| > ε) = E[(W² − ε|W|) 1(|W| > ε)]`, from
   L16 at `t = ε` and at `−ε` (both tails).
9. (x4) The pointwise sandwich (L18) and L17 summed over the row give
   `½ Σ E[X² 1(|X| > 2ε)] ≤ Σ σ² Qz(|u| > ε) ≤ Σ E[X² 1(|X| > ε)]`; so
   (3.34) for all `ε` is equivalent to `Σ σ² Qz(|u| > ε) → 0` for all
   `ε`, which is (3.35) in law.
10. (x5) Existence: build `Qz` with density `p^z` against Lebesgue
    measure (`with_density`); total mass `1` and the identity by Tonelli
    over `(w, x)`.

**Lemmas in build order.** In a section with `` `{Univalence}
`{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
`{!IsProbabilityMeasure P} ``; for x2 add `` `{HasTrChoice 0 nat} `` and
`SteinStep`'s hypotheses on `f`, plus fourth moments.

1. D1 (proposed definition). 1-Lipschitz.

```coq
Definition lipschitz_one (h : R -> R) : Type := forall x y, Rabs (h x - h y) ≤ Rdist x y.
```

2. L10. A 1-Lipschitz function is continuous.

```coq
Lemma continuity_of_lipschitz_one (h : R -> R) (hl : lipschitz_one h) (x : R)
  : continuity_pt h x.
```

3. D2 (proposed definition) and its two facts: `h_ε' = (h(x+ε) − h(x))/ε`,
   `|h_ε − h| ≤ ε/2`.

```coq
Definition average_window (h : R -> R) (ch : forall x, continuity_pt h x) (eps : R)
  (he : 0 < eps) (x : R) : R
  := / eps * RiemannInt h x (x + eps)
       (continuity_implies_RiemannInt h x (x + eps) (Rlt_le_incl _ _ (Rlt_plus_pos x eps he))
          (fun t _ _ => ch t)).
Lemma derivable_average_window (h : R -> R) (ch : forall x, continuity_pt h x) (eps : R)
  (he : 0 < eps) (x : R)
  : derivable_pt_lim (average_window h ch eps he) x ((h (x + eps) - h x) / eps).
Lemma average_window_close (h : R -> R) (hl : lipschitz_one h) (eps : R) (he : 0 < eps) (x : R)
  : Rabs (average_window h (continuity_of_lipschitz_one h hl) eps he x - h x) ≤ eps / 2.
```

4. L11. `E f'(W) = E W f(W) + (E h(W) − c)` for a bounded continuous
   solution; split out of `SteinTransfer`'s proof.

```coq
Lemma expectation_stein_d1 (W : X -> R) `{!IsMeasurableMap W} `{!IsIntegrable (pmeasure P) W}
  (h : R -> R) (ch : forall x, continuity_pt h x) (Hb : R) (hb : forall x, Rabs (h x) ≤ Hb)
  (c : R) (f : R -> R) (cf : forall x, continuity_pt f x) (G : R) (bf : forall x, Rabs (f x) ≤ G)
  : expectation P (fun x => stein_d1 h c f (W x))
    = expectation P (fun x => W x * f (W x)) + (expectation P (fun x => h (W x)) - c).
```

5. L12, F1 (Theorem 3.1), with Ross's class `𝓕`. The proof gives it
   with `|g| ≤ 1` in place of `|g| ≤ 2` (sharper, from (a2)'s F3 sharp
   form); a session may state that.

```coq
Theorem wasserstein_stein (W : X -> R) `{!IsMeasurableMap W} `{!IsIntegrable (pmeasure P) W}
  (K : R)
  (st : forall g g1 g2 : R -> R,
        (forall w, derivable_pt_lim g w (g1 w)) -> (forall w, derivable_pt_lim g1 w (g2 w)) ->
        (forall w, Rabs (g w) ≤ 2) -> (forall w, Rabs (g1 w) ≤ sqrt (2 / pi)) ->
        (forall w, Rabs (g2 w) ≤ 2) ->
        Rabs (expectation P (fun x => g1 (W x)) - expectation P (fun x => W x * g (W x))) ≤ K)
  (h : R -> R) (hl : lipschitz_one h) (B : R) (hb : forall x, Rabs (h x) ≤ B)
  (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c)
  : Rabs (expectation P (fun x => h (W x)) - c) ≤ K.
```

6. L13 (x2, section `Rate`: `SteinStep`'s context without `beta`, plus
   `hint4` for `Xᵢ⁴`). `E|Σ (1 − Xᵢ²)| ≤ √(Σ E Xᵢ⁴)`.

```coq
Lemma abs_sum_one_minus_sq (n : nat)
  : expectation P (fun x => Rabs (sum_range (fun k => 1 - f k x * f k x) n))
    ≤ sqrt (sum_range (fun k => expectation P (fun x => (f k x * f k x) * (f k x * f k x))) n).
```

7. L14. Ross's Lemma 3.4, (3.5).

```coq
Theorem stein_step_fourth (g g1 g2 : R -> R) (B0 B1 B2 : R)
  (hd0 : forall w, derivable_pt_lim g w (g1 w)) (hd1 : forall w, derivable_pt_lim g1 w (g2 w))
  (b0 : forall w, Rabs (g w) ≤ B0) (b1 : forall w, Rabs (g1 w) ≤ B1)
  (b2 : forall w, Rabs (g2 w) ≤ B2) (n : nat) (hn : (0 < n)%nat)
  : Rabs (expectation P (fun x => g1 (normalized_sum f n x))
          - expectation P (fun x => normalized_sum f n x * g (normalized_sum f n x)))
    ≤ B2 / (2 * (INR n * sqrt (INR n)))
        * sum_range (fun k => expectation P (fun x => Rabs (f k x) * (f k x * f k x))) n
      + B1 / INR n
        * sqrt (sum_range (fun k => expectation P (fun x => (f k x * f k x) * (f k x * f k x))) n).
```

8. L15, F2 (Theorem 3.2).

```coq
Theorem wasserstein_clt (h : R -> R) (hl : lipschitz_one h) (B : R) (hb : forall x, Rabs (h x) ≤ B)
  (c : R) (hN : is_expectation (normal_density 0 1 Rlt_0_1) h c) (n : nat) (hn : (0 < n)%nat)
  : Rabs (expectation P (fun x => h (normalized_sum f n x)) - c)
    ≤ / (INR n * sqrt (INR n))
        * sum_range (fun k => expectation P (fun x => Rabs (f k x) * (f k x * f k x))) n
      + sqrt 2 / (sqrt pi * INR n)
        * sqrt (sum_range (fun k => expectation P (fun x => (f k x * f k x) * (f k x * f k x))) n).
```

9. D3 (proposed definition, x3). `Qz` is a zero-bias law of `f` with
   variance `s2`, over test functions `g` with a continuous bounded
   derivative; Ross's Definition 3.10 takes all absolutely continuous `g`.

```coq
Definition is_zero_bias `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  (P : (X -> HProp) -> R) (f : X -> R) (s2 : R) (Qz : (R -> HProp) -> R) : Type
  := forall g g' : R -> R, (forall x, derivable_pt_lim g x (g' x)) -> (forall x, continuity_pt g' x)
     -> forall B, (forall x, Rabs (g' x) ≤ B)
     -> expectation P (fun x => f x * g (f x)) = s2 * expectation Qz g'.
```

10. L16, L17 (x3), in a section with `(f : X -> R)` measurable, `f` and
    `f²` integrable, `hmean : expectation P f = 0`,
    `hs2 : s2 = expectation P (fun x => f x * f x)`, `0 < s2`. The
    distribution function is (3.32) integrated; checked by hand on
    `W = ±1` with probability `½` each, whose zero-bias law is uniform on
    `[-1, 1]` (values `0`, `½`, `1` at `t = −1, 0, 1`).

```coq
Lemma zero_bias_ray (Qz : (R -> HProp) -> R) `{!IsProbabilityMeasure Qz}
  (z : is_zero_bias P f s2 Qz) (t : R)
  : Qz (ray_le t)
    = expectation P (fun x => f x * (f x - t) * rind (fun y => ray_le t (f y)) x) / s2.
Lemma zero_bias_tail (Qz : (R -> HProp) -> R) `{!IsProbabilityMeasure Qz}
  (z : is_zero_bias P f s2 Qz) (eps : R) (he : 0 < eps)
  : s2 * Qz (abs_exceeds (fun u => u) eps)
    = expectation P (fun x => (f x * f x - eps * Rabs (f x)) * rind (abs_exceeds f eps) x).
```

11. L18 (x4). The sandwich of Ross's proof of Theorem 3.22, p. 31, with
    strict `|x| > ε`, as Quince's `lindeberg_sum` has.

```coq
Lemma tail_sandwich (y eps : R) (he : 0 < eps)
  : prod (y * y / 2 * rind (abs_exceeds (fun u => u) (2 * eps)) y
          ≤ (y * y - eps * Rabs y) * rind (abs_exceeds (fun u => u) eps) y)
         ((y * y - eps * Rabs y) * rind (abs_exceeds (fun u => u) eps) y
          ≤ y * y * rind (abs_exceeds (fun u => u) eps) y).
```

Test, with a real proof (the sandwich at `y = 3`, `ε = 1`):

```coq
Example tail_sandwich_three : prod ((3 : R) * 3 / 2 ≤ 3 * 3 - 1 * 3) (3 * 3 - 1 * 3 ≤ (3 : R) * 3).
Proof. split; linarith. Qed.
```

12. L19, F4 (Theorem 3.22 in law form). It needs neither independence
    nor `Var Wₙ = 1`, which Ross assumes; it is stronger than his
    statement in that respect.

```coq
Theorem lindeberg_iff_zero_bias `{HasTrChoice 0 nat}
  (F : nat -> nat -> X -> R) (len : nat -> nat)
  (hm : forall m k, IsMeasurableMap (F m k))
  (hint1 : forall m k, IsIntegrable (pmeasure P) (F m k))
  (hint2 : forall m k, IsIntegrable (pmeasure P) (fun x => F m k x * F m k x))
  (hmean : forall m k, expectation P (F m k) = 0)
  (Qz : nat -> nat -> (R -> HProp) -> R) `{forall m k, IsProbabilityMeasure (Qz m k)}
  (hz : forall m k, is_zero_bias P (F m k) (expectation P (fun x => F m k x * F m k x)) (Qz m k))
  : (forall eps, 0 < eps -> Un_cv (fun m => lindeberg_sum P (F m) (len m) eps) 0)
    <-> (forall eps, 0 < eps -> Un_cv (fun m => sum_range (fun k =>
           expectation P (fun x => F m k x * F m k x) * Qz m k (abs_exceeds (fun u => u) eps))
           (len m)) 0).
```

13. L20, F3 existence (x5, far target), in L16's section.

```coq
Theorem zero_bias_exists
  : {Qz : (R -> HProp) -> R & prod (prod (IsProbabilityMeasure Qz) (is_zero_bias P f s2 Qz))
      (forall t, Qz (ray_le t)
                 = expectation P (fun x => f x * (f x - t) * rind (fun y => ray_le t (f y)) x) / s2)}.
```

Test, with a real proof (the identity is a test function of D1):

```coq
Example lipschitz_one_id : lipschitz_one (fun x => x).
Proof. intros x y. exact (Rle_refl _). Qed.
```

**Already in Quince.**

- `Probability/SteinTransfer`: `stein_transfer` (F1's pattern, with
  `SteinSolution`'s cruder class and `h` derivable).
- `Probability/SteinStep`: `normalized_sum`, `abs_moment_le`,
  `stein_step` (bound `B₂ (1 + β/2)/√n`, third moments only; its header
  says the second term replaces (3.5)'s `‖f'‖ √(Σ E Xᵢ⁴)/n`).
- `Probability/SteinRow`: `row_sum`, `stein_row_term`, `stein_row_sum`;
  `Probability/IndependentLeaveOut`: `leave_out_sum`,
  `leave_out_sum_independent`, `expectation_leave_out_product`.
- `Probability/VarianceSum`: `variance_sum`, `expectation_sum_range`;
  `Measure/Holder`: `holder`; `Probability/LpRandom`:
  `expectation_abs_le_lp_norm`.
- `Probability/Lindeberg`: `lindeberg_clt`; `Probability/LindebergBound`:
  `lindeberg_sum` (strict `|Xₖ| > ε`); `Probability/TailSplit`:
  `abs_exceeds`.
- `Analysis/IntegralContinuous`: `continuity_implies_RiemannInt`;
  `Analysis/LipschitzIntegrable`: `lipschitz_on` (on an interval only;
  no global Lipschitz notion exists, hence D1).
- `Measure/WithDensity`: `with_density`, `integral_with_density`;
  `Measure/Tonelli`: `tonelli` (under `HasTrChoice 0 nat`).
- `Probability/Ramp`: `ramp`, `continuity_pt_ramp`, for L16's
  approximants.

**Obstacles.** x1 needs (a2) x2 and x3 (`stein_solution_sharp` with a
continuous `h'`); with Quince's present `stein_solution` the class would
be the cruder one depending on `B`. L16 approximates an indicator by
continuous `g'`: monotone or dominated convergence on both sides, and
`E[f · const] = 0`. x4 and x5 use `HasTrChoice 0 nat` (through Tonelli
and `lindeberg_sum`'s files); pitfalls, "Universes: measures and
σ-algebras", section "Integrals and choice on `R`", entry on
`HasTrChoice 0 nat` at the wrong level: give each lemma its own binder,
not the section. `lindeberg_clt` refusing `forall m k, IsMeasurableMap
(F m k)` built by `exact _` is an entry of section "Measurable maps on
`R`"; build it by `measurable_compose`. x5's density `w ↦ E[W 1(W > w)]`
must be shown measurable in `w` (it is right-continuous and of bounded
variation); expect universe trouble in `with_density` (same pitfalls
file, entries on `lintegral_undilate` and `quotient_density`).

**Split.**

- (x1) D1, L10, D2, L11, L12 (F1). Ross Theorem 3.1, p. 10. After (a2).
- (x2) L13, L14, L15 (F2). Ross Theorem 3.2, Lemmas 3.3 and 3.4,
  pp. 10–11. After x1.
- (x3) D3, L16, L17. Ross Definition 3.10, p. 28; (3.32), p. 28.
- (x4) L18, L19 (F4). Ross Theorem 3.22 and its proof, pp. 31–32;
  (3.34), p. 30. After x3.
- (x5) L20, existence. Ross Proposition 3.19, p. 28, proof p. 29. Far
  target: a new law by density, Tonelli and the universe pitfalls above.

**Faults in the source.**

- Theorem 3.22, p. 31, and the array of p. 30: no hypothesis
  `E X_{i,n} = 0`, but the zero-bias variables the theorem takes need it
  (Definition 3.10, p. 28). The mean-zero hypothesis is implicit;
  Quince's `lindeberg_clt` states it, and L19 takes `hmean`. Checked on
  the rendered pages 28, 30 and 31.
- Proof of Theorem 3.22, p. 31: it uses `1(|x| ≥ ε)` while (3.34) has
  `1(|X| > ε)`. Harmless: `(x² − ε|x|)` vanishes at `|x| = ε`, and the
  sandwich holds with strict inequalities (L18). Checked on the rendered
  page.
- p. 30, after (3.34): "the condition is not sufficient as we could take
  `X_{1,n}` to be standard normal and the rest of the terms zero". That
  example satisfies the CLT and fails (3.34), so it shows the condition
  is not necessary. Found by the working session on the rendered page.

**Checked against.** Ross, pp. 10–11, 28, 30–32 (rendered pages), pp. 5, 29
(page text). The Quince declarations named were found by `git grep` at
`ff165b0d`; the statements typecheck at `2c4ebfcd`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The central limit theorem (c2)

A short hint: Ross's proof, p. 30, is complete apart from the misprint
below, and a session can follow it.

**Statement.** Ross, arXiv 1109.1880v1, Proposition 3.21, p. 30, with
the recipe of items 1 to 3 on p. 30 and the setting at the foot of p. 29:
`X₁, …, Xₙ` independent, `E Xᵢ = 0`, `Var Xᵢ = σᵢ²`, `Σ σᵢ² = 1`,
`W = Σ Xᵢ`; `X_i^z` zero-bias for `Xᵢ`, independent of the rest; `I` with
`P(I = i) = σᵢ²`; then `W^z = Σ_{j≠I} Xⱼ + X_I^z` has the zero-bias
distribution of `W`.

The Quince form integrates `I` and `X_I^z` out: for `g` with a
continuous bounded derivative,
`E[W g(W)] = Σᵢ σᵢ² E_x[E_{Qzᵢ} g'(leave_out_sum f n i x + u)]`, the
right side being `E g'(W^z)`. It uses D3, `is_zero_bias`, of (c) x3.

```coq
Theorem zero_bias_sum `{HasTrChoice 0 nat} (f : nat -> X -> R)
  (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
  (hint1 : forall k, IsIntegrable (pmeasure P) (f k))
  (hint2 : forall k, IsIntegrable (pmeasure P) (fun x => f k x * f k x))
  (hmean : forall k, expectation P (f k) = 0) (n : nat)
  (hvar : sum_range (fun k => expectation P (fun x => f k x * f k x)) n = 1)
  (Qz : nat -> (R -> HProp) -> R) `{forall k, IsProbabilityMeasure (Qz k)}
  (hz : forall k, is_zero_bias P (f k) (expectation P (fun x => f k x * f k x)) (Qz k))
  (g g' : R -> R) (hd : forall x, derivable_pt_lim g x (g' x)) (hc : forall x, continuity_pt g' x)
  (B : R) (hb : forall x, Rabs (g' x) ≤ B)
  : expectation P (fun x => row_sum f n x * g (row_sum f n x))
    = sum_range (fun i => expectation P (fun x => f i x * f i x)
        * expectation P (fun x => expectation (Qz i) (fun u => g' (leave_out_sum f n i x + u)))) n.
```

**Route in brief.** Expand `E[W g(W)] = Σ E[Xᵢ g(Lᵢ + Xᵢ)]` with
`Lᵢ = leave_out_sum f n i`. Freeze `Lᵢ` (`Probability/Freezing`'s
`freeze_expectation`, with `φ(l, y) = y g(l + y)`), apply `is_zero_bias`
to `y ↦ g(l + y)` for each frozen `l`, and integrate back. Integrability:
`|g(y)| ≤ |g(0)| + B |y|`, so second moments suffice.

**Quince declarations to start from.** `Probability/IndependentLeaveOut`:
`leave_out_sum`, `leave_out_sum_independent`; `Probability/Freezing`:
`freeze_expectation`; `Probability/SteinRow`: `row_sum`;
`Probability/Independence`: `IndependentRVSeq`.

**Block.** Needs (c) x3's D3 only, not the existence x5. The map puts
(c2) over (c); within (c), only x3.

**Faults in the source.** Proof of Proposition 3.21, p. 30, the
displayed chain: the first two lines lack the expectation and the second
lacks the derivative. As printed they read
`E[W f(W)] = Σ Xᵢ f(W − Xᵢ + Xᵢ) = Σ σᵢ² f(W − Xᵢ + X_i^z)`; they should
read `Σ E[Xᵢ f(W)] = Σ σᵢ² E[f'(W − Xᵢ + X_i^z)]`. The last line,
`E[f'(W − X_I + X_I^z)]`, is right. Checked on the rendered page.

**Checked against.** Ross, p. 30 (rendered pages), p. 29 (page text). The
Quince declarations named were found by `git grep` at `ff165b0d`; the
statements typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The central limit theorem (c3)

A short hint: Ross's proof of Proposition 1.2 item 2, p. 6, is complete
apart from the two gaps below.

**Statement.** Ross, arXiv 1109.1880v1, Proposition 1.2 item 2, p. 5:
if `Z` has Lebesgue density bounded by `C`, then for any `W`,
`d_K(W, Z) ≤ √(2 C d_W(W, Z))`. With `C = 1/√(2π)` for `N(0, 1)`, p. 9:
`d_K(W, Z) ≤ (2/π)^{1/4} √(d_W(W, Z))`; `2C = √(2/π)`, so the two agree
(checked by hand). `d_K`, `d_W` are defined through (1.1) on p. 5.

The Quince form takes the Wasserstein bound as a hypothesis over bounded
1-Lipschitz `h` (D1 of (c)), so it does not need (c)'s theorems:

```coq
Theorem kolmogorov_of_wasserstein (W : X -> R) `{!IsMeasurableMap W}
  (F : R -> R) (hF : is_cdf (normal_density 0 1 Rlt_0_1) F) (delta : R)
  (hW : forall h : R -> R, lipschitz_one h -> forall B, (forall x, Rabs (h x) ≤ B)
        -> forall c, is_expectation (normal_density 0 1 Rlt_0_1) h c
        -> Rabs (expectation P (fun x => h (W x)) - c) ≤ delta)
  (t : R)
  : Rabs (distribution_function (law P W) t - F t) ≤ sqrt (sqrt (2 / pi)) * sqrt delta.
```

Helper lemmas (typechecked):

```coq
Lemma ramp_lipschitz `{ExcludedMiddle} (a b x y : R) (hab : a < b)
  : Rabs (ramp a b x - ramp a b y) ≤ Rdist x y / (b - a).
Lemma std_normal_max `{ExcludedMiddle} (x : R) : std_normal x ≤ / sqrt (2 * pi).
```

**Route in brief.** Ross's: for `ε > 0`, `ε · ramp t (t + ε)` is bounded
and 1-Lipschitz (`ramp_lipschitz`), `1((-∞, t]) ≤ ramp t (t + ε)`
(`rind_le_ramp`), and its normal expectation exceeds `F(t)` by at most
`C ε/2` (`std_normal_max`); so `P(W ≤ t) − F(t) ≤ δ/ε + C ε/2`. The
other side uses `ramp (t − ε) t` (`ramp_le_rind`). Take
`ε = √(2δ/C)`.

**Quince declarations to start from.** `Probability/Ramp`: `ramp`,
`ramp_left`, `ramp_right`, `rind_le_ramp`, `ramp_le_rind`,
`continuity_pt_ramp`; `Probability/SteinSolution`:
`normal_expectation_exists`; `Probability/Density`: `is_cdf`,
`cdf_unique`; `Probability/DistributionFunction`:
`distribution_function`; `Probability/RandomVariable`: `law`.

**Block.** None; the map's "over (c)" is not needed for this form, which
can land now. D1 `lipschitz_one` is shared with (c) x1; whichever lands
first defines it.

Numerical check of the bound (`c3_check.py`): for `W = Z + a`
(`d_W = a`, `d_K = 2Φ(a/2) − 1`) at `a = 0.01, 0.1, 1, 3`, and for
`W = 0` (`d_W = √(2/π)`, `d_K = ½`), `d_K` is below the bound
(`0.383 ≤ 0.893` at `a = 1`; `0.5 ≤ 0.798` at `W = 0`).

**Gaps in the source.** Proof, p. 6: `ε = √(2 d_W/C)` is `0` when
`d_W = 0`, where the smoothing fails; take every `ε > 0` instead and let
it tend to `0`. The second half is "a similar argument"; it uses the
ramp below the indicator. Checked on the rendered page.

**Checked against.** Ross, pp. 5–6, 9 (rendered pages). The Quince
declarations named were found by `git grep` at `ff165b0d`; the statements
typecheck at `2c4ebfcd`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.
