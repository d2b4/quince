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
