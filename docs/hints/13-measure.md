# Hints: 13. Measure theory

Hints for the absent original nodes of section 13 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. Shapes marked "proposed" are new
declarations; the rest name what a batch proves.

## The Carathéodory extension theorem

(a) and (b) landed on 2026-10-24 as `Measure/SetAlgebra`,
`HahnKolmogorov` and `HahnKolmogorovUnique`, close to the route and
lemmas below. (c1) landed the same day as `Measure/SetSemiring` and
`SemiringExtension`: the extension from a semiring, through the same
`hk_outer`, for a pre-measure that is countably subadditive on the
semiring (`SigmaSubadditive`). (c2) landed the same day as
`Measure/SemiringSubadditive`, along the route in the first obstacle,
except that the bound in (ii) went by induction on the number of
terms, splitting along the first.

**Statements.** Tao, *An Introduction to Measure Theory* (AMS Graduate
Studies in Mathematics 126, 2011), section 1.7.2, read in the author's
preliminary version from his site; pages are that version's printed
page numbers:

- Definition 1.7.7, p. 185: a pre-measure on a Boolean algebra `B₀` is
  a finitely additive `μ₀ : B₀ → [0, +∞]` with
  `μ₀(⋃ Eₙ) = Σ μ₀(Eₙ)` for disjoint `Eₙ ∈ B₀` whose union lies in
  `B₀`. Exercise 1.7.4 (i): `μ₀(∅) = 0` may replace finite additivity.
- Theorem 1.7.8 (Hahn–Kolmogorov), p. 185: every pre-measure on a
  Boolean algebra extends to a countably additive measure on a
  σ-algebra containing it. The proof, pp. 186–187, takes the outer
  measure `μ*(E) = inf Σ μ₀(Eₙ)` over covers of `E` by members of
  `B₀`, and the Carathéodory measurable sets.
- Exercise 1.7.7, p. 187: if `μ₀` is σ-finite (`X` a countable union of
  members of finite measure), the extension agrees with every other
  countably additive extension on their common domain. Tao's hint:
  first show `μ'(E) ≤ μ*(E)`. Exercise 1.7.8, p. 188: σ-finiteness
  cannot be dropped.

Tao's own "Carathéodory extension theorem" is Theorem 1.7.3 (p. 181),
outer measure to measure, which Quince already has as
`Measure/CaratheodoryMeasure`. This node is Theorem 1.7.8 with
Exercise 1.7.7.

**Route.**

1. Algebra laws. Meets and differences stay in `A`. Padding a pair with
   `⊥` (`seq_two`) turns countable additivity into finite additivity,
   so `μ₀` is monotone on `A`. Countable subadditivity inside `A`: if
   `E ∈ A` is covered by `Fₙ ∈ A`, the pieces `E ⊓ Fₙ` minus the earlier
   `Fₖ` lie in `A`, are disjoint and have union `E`, so `μ₀ E` is the sum
   of their measures, each below `μ₀ Fₙ`.
2. The outer measure `hk_outer E`: the infimum of `esum (μ₀ ∘ F)` over
   covers `F`, written as the `sup_set` of its lower bounds, the way
   `ExtendedSupSet.inf_e` writes the infimum of a sequence. Its two laws
   come from `le_sup_set` and `sup_set_le`. Approximation: when
   `hk_outer E = fin r`, for each `ε > 0` there merely is a cover within
   `r + ε`; otherwise `r + ε` would be a lower bound (`ExcludedMiddle`).
3. An outer measure. `⊥` is covered by `⊥`s, and monotonicity is clear.
   Countable subadditivity copies `LebesgueOuter`: choose a cover of
   each `Uₙ` within `ε / 2ⁿ⁺¹` (countable choice), list the covers along
   `diag_pair`, and bound the partial sums with `fold_range_diag` and
   `sum_halves_le`.
4. Members of `A` are Carathéodory measurable. By `caratheodory_of_ge`,
   whose section asks for the outer measure of step 3, it is enough that `μ*(T ⊓ E) + μ*(T ⊓ Eᶜ) ≤ μ*(T)`. This is trivial at
   `∞`. Otherwise take a cover `F` of `T` within `ε`. Then `Fₙ ⊓ E` and
   `Fₙ ⊓ Eᶜ` cover the two parts, `μ₀ Fₙ` splits additively between
   them, and `esum_plus` with `ennreal_le_of_le_plus` finishes.
5. `hk_outer = μ₀` on `A`: `≤` by the cover `E, ⊥, ⊥, …`
   (`esum_eventually_zero`), `≥` by step 1's subadditivity.
6. The extension: `issigmaalgebra_caratheodory` and
   `ismeasure_caratheodory` apply to `hk_outer`. Then `generated_least`
   at `caratheodory hk_outer` puts the σ-algebra that `A` generates
   inside it. Checked: that proof typechecks at `05b6a89` without a
   universe problem.
7. Uniqueness, Tao's way, without Dynkin's theorem. Let `μ` be any
   measure on a σ-algebra `M ⊇ A` with `μ = μ₀` on `A`. For `E ∈ M` and
   any cover `F`, `μ E ≤ μ (sup F) ≤ esum (μ₀ ∘ F)`, so `μ ≤ hk_outer`
   on `M`; this step needs no choice. Given an exhaustion `Xₖ ∈ A` of finite
   measure, `μ(E ⊓ Xₖ)` and `μ(Xₖ ⊓ Eᶜ)` are each at most the `hk_outer`
   value, and both pairs sum to the finite `μ₀ Xₖ`, so both inequalities
   are equalities. Continuity from below for both measures, `hk_outer`
   being a measure by step 6, gives `μ E = hk_outer E`.

**Lemmas in build order.**

```coq
(* proposed: a Boolean algebra of sets, over an explicit family as IsPiSystem is *)
Class IsSetAlgebra {X : Type} (A : (X -> HProp) -> Type) := {
  setalg_hprop :: forall U : X -> HProp, IsHProp (A U) ;
  setalg_bot : A ⊥ ;
  setalg_complement_of : forall U V : X -> HProp, A U -> (forall x, V x <-> ~ U x) -> A V ;
  setalg_join : forall U V : X -> HProp, A U -> A V -> A (U ⊔ V) }.
Global Instance issetalgebra_sigma `{Univalence} {X : Type} `{IsSigmaAlgebra X}
  : IsSetAlgebra (fun U : X -> HProp => is_measurable U).

(* proposed: a pre-measure, IsMeasure's law restricted to unions that lie in A *)
Class IsPreMeasure {X : Type} (A : (X -> HProp) -> Type) (mu0 : (X -> HProp) -> ennreal) := {
  premeasure_bot : mu0 ⊥ = 0 ;
  premeasure_sigma_additive : forall E : nat -> X -> HProp,
    (forall n, A (E n)) -> Disjoint E -> A (sup E) ->
    is_sup (sum_range (fun n => mu0 (E n))) (mu0 (sup E)) }.

(* in a section over `{Univalence} `{ExcludedMiddle} {X : Type} (A : (X -> HProp) -> Type)
   `{!IsSetAlgebra A} (mu0 : (X -> HProp) -> ennreal) `{!IsPreMeasure A mu0} *)
Lemma setalg_meet (U V : X -> HProp) (aU : A U) (aV : A V) : A (U ⊓ V).
Lemma premeasure_join (U V : X -> HProp) (aU : A U) (aV : A V)
  (d : forall x, U x -> V x -> Empty)
  : mu0 (U ⊔ V) = mu0 U + mu0 V.
Lemma premeasure_mono (U V : X -> HProp) (aU : A U) (aV : A V) (p : subset U V)
  : mu0 U ≤ mu0 V.
Lemma premeasure_countable_subadditive (E : X -> HProp) (aE : A E)
  (F : nat -> X -> HProp) (aF : forall n, A (F n)) (c : subset E (sup F))
  : mu0 E ≤ esum (fun n => mu0 (F n)).

Definition IsAlgebraCover (E : X -> HProp) (F : nat -> X -> HProp) : Type
  := ((forall n, A (F n)) * subset E (sup F))%type.
Definition hk_outer (E : X -> HProp) : ennreal
  := sup_set (fun a => forall F, IsAlgebraCover E F -> a ≤ esum (fun n => mu0 (F n))).
Lemma hk_outer_le_cover (E : X -> HProp) (F : nat -> X -> HProp) (c : IsAlgebraCover E F)
  : hk_outer E ≤ esum (fun n => mu0 (F n)).
Lemma le_hk_outer (E : X -> HProp) (t : ennreal)
  (h : forall F, IsAlgebraCover E F -> t ≤ esum (fun n => mu0 (F n)))
  : t ≤ hk_outer E.
Lemma hk_outer_approx (E : X -> HProp) (r : R) (hr : 0 ≤ r) (e : hk_outer E = fin r hr)
  (eps : R) (he : 0 < eps)
  : merely {F : nat -> X -> HProp
            & (IsAlgebraCover E F * (esum (fun n => mu0 (F n)) ≤ of_real (r + eps)%hierarchy))%type}.
Global Instance isoutermeasure_hk_outer `{HasTrChoice 0 nat} : IsOuterMeasure hk_outer.
Theorem caratheodory_of_algebra `{HasTrChoice 0 nat} (E : X -> HProp) (aE : A E)
  : caratheodory hk_outer E.
Theorem hk_outer_algebra (E : X -> HProp) (aE : A E) : hk_outer E = mu0 E.
Theorem hahn_kolmogorov `{HasTrChoice 0 nat}
  : (@IsMeasure X (caratheodory hk_outer) hk_outer
     * (forall E, A E -> caratheodory hk_outer E * (hk_outer E = mu0 E)))%type.
Corollary caratheodory_generated `{HasTrChoice 0 nat} (E : X -> HProp)
  (g : measurable_generated A E)
  : caratheodory hk_outer E.

(* proposed: SigmaFinite's Exhaustion, with members of A and finite mu0 *)
Record AlgebraExhaustion := {
  aexh_set : nat -> X -> HProp ;
  aexh_mem : forall k, A (aexh_set k) ;
  aexh_increasing : forall k, subset (aexh_set k) (aexh_set (S k)) ;
  aexh_cover : forall x, merely {k : nat & aexh_set k x} ;
  aexh_finite : forall k, mu0 (aexh_set k) <> infty }.

(* with (M : Measurable X) `{!@IsSigmaAlgebra X M} (mu : (X -> HProp) -> ennreal)
   `{!@IsMeasure X M mu} (hA : forall U, A U -> M U) (agree : forall U, A U -> mu U = mu0 U) *)
Lemma hk_outer_ge (E : X -> HProp) (mE : M E) : mu E ≤ hk_outer E.
Theorem hk_unique `{HasTrChoice 0 nat} (ex : AlgebraExhaustion) (E : X -> HProp) (mE : M E)
  (cE : caratheodory hk_outer E)
  : mu E = hk_outer E.
Corollary hk_unique_generated `{HasTrChoice 0 nat} (ex : AlgebraExhaustion)
  (E : X -> HProp) (g : measurable_generated A E)
  : mu E = hk_outer E.
```

**Already in Quince.**

- `Caratheodory`: `IsOuterMeasure`, `caratheodory`, `caratheodory_of_ge`,
  `outer_split_le`. `CaratheodoryMeasure`: `issigmaalgebra_caratheodory`,
  `ismeasure_caratheodory`, `caratheodory_complete`. Steps 4 to 6 feed
  these; nothing about outer measures is re-proved.
- `ExtendedSupSet`: `sup_set`, `le_sup_set`, `sup_set_le`; `inf_e` is the
  model for step 2. `ExtendedSeries`: `esum`, `le_esum`, `esum_le`,
  `esum_mono`, `esum_plus`, `esum_eventually_zero`.
  `LebesgueHalfLine.ennreal_le_of_le_plus` closes an ε argument.
- `LebesgueOuter`: `halves`, `sum_halves_le`, `diag_cover` and
  `lebesgue_outer_sigma_subadditive` are the model for step 3;
  `Hierarchy/DiagonalSum` has `diag_pair` and `fold_range_diag`.
- `DisjointDifferences`: `seq_diff`, `disjoint_seq_diff`, `seq_diff_cover`.
  `Subsets.union_upto`; `MeasureLimits`: `emeasure_continuous_below`,
  `emeasure_countable_subadditive`. `Measure.emeasure_mono`.
- `SigmaGenerated`: `measurable_generated`, `generated_least`.
  `SigmaAlgebra`: `seq_two`, `path_sup_seq_two`, `measurable_join` (for
  `issetalgebra_sigma`).
- `PiLambda`'s `IsPiSystem` and `islambdasystem_sigma` show the style
  of a class over an explicit family. `SigmaFinite.Exhaustion` is the
  model for `AlgebraExhaustion`. It cannot be reused: its sets must be
  measurable for a σ-algebra, and its finiteness is for a measure.

**Obstacles.**

- Scope. Folland's numbers, cited from memory, were never read and
  were dropped. (c1) follows Durrett, *Probability: Theory and
  Examples*, 5th ed. (version of 11 January 2019), Theorem 1.1.9, p. 5
  (read on the rendered page), whose hypothesis (ii) is countable
  subadditivity over disjoint unions, and Mathlib's
  `OuterMeasure/OfAddContent.lean`, which takes `IsSigmaSubadditive`
  as a hypothesis, as (c1) does. Durrett proves the rest in his
  appendix A.1 (not read). `IsSetSemiring` asks that a difference be
  the union of a disjoint *sequence* of members, the usual finite
  family padded with `⊥`; that keeps every decomposition a sequence.
- (c2), the route taken: `SigmaSubadditive C μ₀` for every pre-measure
  on a semiring, under `HasTrChoice 0 nat`. (i) By induction on `m`,
  `U \ (V₀ ∪ ... ∪ Vₘ₋₁)` splits into a disjoint sequence of members:
  split each piece of the step before along `Vₘ₋₁` (`setsemi_diff`),
  choose the splits (countable choice), and list them along
  `diag_pair`. Disjointness of that list needs `diag_pair` injective,
  now `Hierarchy/DiagonalSum.diag_pair_injective`. (ii) Disjoint
  members `Dₖ` inside a member `F` sum to at most `μ₀ F`: for each `N`,
  `F` is the disjoint union of `D₀, ..., Dₙ₋₁` and the pieces of
  `F \ (D₀ ∪ ... ∪ Dₙ₋₁)`, so `le_esum` at `N` bounds the partial sum.
  (iii) For `sup F` a member, split each `Fₙ \ (F₀ ∪ ... ∪ Fₙ₋₁)` by
  (i), list all the pieces along `diag_pair`, apply the pre-measure
  law, and bound rows by (ii) with `HahnKolmogorov.diag_partial_le`.
- Naming. `Measure/Caratheodory` is taken. `Measure/HahnKolmogorov`
  is free and matches Tao's name for the theorem.
- Hierarchy. `IsSetAlgebra` is a new property class over an explicit
  family. `IsSigmaAlgebra` is not refounded on it; the instance
  `issetalgebra_sigma` relates the two, as `islambdasystem_sigma` does
  for λ-systems. `IsPreMeasure` is not `IsMeasure`: its law applies
  only when the union lies in `A`.
- Choice. Step 3 needs `HasTrChoice 0 nat`, as `LebesgueOuter` does,
  and steps 4, 6 and 7 inherit it through `IsOuterMeasure`. Only
  `hk_outer_ge` is free of it. Step 7 needs neither Dynkin's theorem
  nor `SigmaTree`, unlike `MeasureUnique` and `ProductSigmaUnique`.
  `ExcludedMiddle` runs throughout (`sup_set`, `esum`), and Univalence
  as in `Caratheodory`.
- In a statement, `*` and `+` inside `(...)%type` are the type
  formers. Write real or `[0, ∞]` arithmetic there as `(...)%hierarchy`,
  as `hk_outer_approx` does (met in this hint's scratch files).

**Split.** (a) Steps 1–6, the extension, one batch. (b) Step 7,
uniqueness, small; it joins (a) if the batch has room. (c) The
semiring step, split into (c1) and (c2), both landed.

**Checked against.** Tao, preliminary version of the 2011 edition,
pp. 181 and 185–188, the text and the rendered pp. 185 and 187; the
statements typechecked at `05b6a89`, and so did the proofs of
`caratheodory_generated` and `hk_unique_generated` from the lemmas
above them.

## Integration on `R`ⁿ (a)

**Statements.** Spivak, *Calculus on Manifolds*, is not openly
available and was not read. The statements come from two open texts:

- Tao, *An Introduction to Measure Theory* (2011), preliminary version:
  Exercise 1.2.22 (ii), p. 41: for Lebesgue measurable `E ⊂ R^d`,
  `F ⊂ R^d'`, `m^{d+d'}(E × F) = m^d(E) m^{d'}(F)`. Example 1.7.13,
  p. 199: `m^d × m^{d'}` agrees with `m^{d+d'}` on the product
  σ-algebra. Exercise 1.7.19 (iv), p. 195: the product of the Borel
  σ-algebras of `R^d` and `R^d'` is the Borel σ-algebra of `R^{d+d'}`.
- Tao, Exercise 1.2.21, p. 41: for a linear `T : R^d → R^d`,
  `m(T(E)) = |det T| m(E)`. Exercise 1.3.16, p. 66: for invertible `T`
  and measurable `f ≥ 0`, `∫ f(T x) dx = (1 / |det T|) ∫ f(x) dx`.
  Exercise 1.1.11 (3), pp. 11–12, for Jordan measure, hints at the
  route: Gaussian elimination into elementary transformations.
- Lebl, *Basic Analysis II*, version 6.3 (2026-05-15), Theorem 10.2.3
  (Fubini version B) and the corollary after it, p. 106: for continuous
  `f` on a closed rectangle `[a₁, b₁] × ⋯ × [aₙ, bₙ]`, `∫_R f` is the
  iterated integral `∫_{a₁}^{b₁} ⋯ ∫_{aₙ}^{bₙ} f dxₙ ⋯ dx₁`. Lebl's
  integral is the Riemann integral on rectangles.

**Route.**

1. The σ-algebra on `Fin n -> R` generated by coordinate cylinders,
   as `SequenceSigma.measurable_seq` is for `nat -> A`. A batch may
   generalise `SequenceSigma`'s cylinders to any index type instead of
   writing a second copy. Coordinates are measurable, a map into
   vectors is measurable when its coordinates are, and so `vec_snoc`
   and `vec_unsnoc` are measurable both ways (`measurable_pair`,
   `measurable_fst`, `measurable_snd`).
2. `λⁿ` by recursion on `n`: the unit mass at the empty vector for
   `n = 0`, and for `n + 1` the image of `λⁿ × λ` under `vec_snoc`
   (`epushforward` of `prod_measure`). Each stage is a measure by
   `ismeasure_epushforward` and `ismeasure_prod_measure_sf`, which needs
   an exhaustion of `λ` on `R` (`[-(k+1), k+1]`, finite by
   `lebesgue_closed_interval`). Cubes `[-(k+1), k+1]ⁿ` exhaust `λⁿ`, by
   step 3.
3. Boxes. The preimage of `vec_box a b` under `vec_snoc` is the
   rectangle of the first `n` coordinates' box and the last closed
   interval. So `prod_measure_rect_sf` and induction give the product of
   the side lengths, since `prod_fin (S n) f` unfolds to
   `prod_fin n (f ∘ inl) * f (inr tt)`.
4. The iterated integral: `integral_pushforward`, then `fubini_l`, which
   integrates the last coordinate inside and takes no choice.
5. Continuous functions. Measurability: an open set of the sup metric
   is the union of the products of `RealGrid` intervals inside it. The
   products are indexed by `Fin n -> nat`, enumerated through
   `diag_pair`, and the argument is `RealGrid.open_sup_grid_piece`'s in
   one dimension. This is Tao's Exercise 1.7.19 (iv) for this
   σ-algebra. Integrability on a box: `compact_box`, `compact_image` and
   `compact_bounded` bound `f`, and the box has finite measure.
   `t ↦ vec_snoc (y, t)` does not increase distances, so the sections are
   continuous. Step 4 applied to `f` times the box indicator, which
   splits as a product of indicators, together with
   `lebesgue_riemann_closed` and `lebesgue_riemann_continuous`, gives
   the one-step identity. Induction gives Lebl's corollary.
6. Translations and dilations on `R`. Shifting or scaling a cover by
   `c > 0` shifts or scales its lengths, so `lebesgue_outer` of
   `A + t` is that of `A`, and of `A / c` it is `1/c` times. The
   reflection is the same argument.
7. Uniqueness by boxes: a generic `measure_unique_sf`, two measures
   agreeing on a π-system with an exhaustion inside it. It restricts to
   the exhaustion's pieces, uses `MeasureUnique.measure_unique_choice`
   on each, and takes suprema (`emeasure_sup_restrict`), exactly as
   `ProductSigmaUnique.prod_measure_unique_sf` does for rectangles.
   Boxes generate the cylinder σ-algebra, since `{x | xᵢ ≤ t}` is a
   countable union of boxes. A coordinate permutation and a
   translation send boxes to boxes of the same volume (`prod_fin_equiv`),
   so `λⁿ` is invariant under both.
8. Factoring an invertible matrix. `Elimination.elimination_found`'s
   multiplier is literally `matrix_mult (clear_matrix …)
   (switch_row_matrix …)` (`elimination_found_def`). Following
   `elimination_pivoted`'s induction on columns therefore lists the
   factors. A switch is its own inverse, and the inverse of
   `clear_matrix c k` is `matrix_of_hom (unclear_map c k)`, which is
   `clear_matrix (- c) k`. `Invertible.pivoted_full_upper` makes the
   echelon form of an invertible matrix upper triangular with non-zero
   diagonal. So `A = P U`, with `P` a product of switches and clearings.
9. The factors. A switch permutes coordinates (step 7). `clear_map c k`
   fixes coordinate `k` and translates the others by a vector that
   depends on `xₖ`. Permute `k` to the last place, integrate the other
   coordinates first (`tonelli_r`), and use translation invariance of
   `λⁿ`. Both have determinant `±1`: `det_swap_rows` at the identity,
   and `det_row_plus`, `det_row_scale` with `det_repeated_row`. For upper triangular
   `U`, `vec_unsnoc` turns `x ↦ U x` into
   `(y, t) ↦ (U' y + t u, U_nn t)`. Integrate `y` first (translation by
   `t u`, then induction for `U'`), then `t` (dilation or reflection by
   `U_nn`); `det_upper_triangular` gives `det U` as the diagonal's
   product.
10. Compose: `lintegral_linear` from the factors and `det_mult`. The
    image form is the indicator case with `B = A⁻¹`.

**Lemmas in build order.**

```coq
(* proposed: the σ-algebra and the measure *)
Definition is_vec_cylinder {n : nat} (E : (Fin n -> R) -> HProp) : Type
  := {i : Fin n & {U : R -> HProp & {_ : measurable_R U & (fun x => U (x i)) = E}}}.
Definition measurable_vec (n : nat) : Measurable (Fin n -> R)
  := measurable_generated is_vec_cylinder.
Definition vec_unsnoc {n : nat} (x : Fin n.+1 -> R) : (Fin n -> R) * R
  := (fun i => x (inl i), x (inr tt)).
Definition vec_point_mass `{ExcludedMiddle} (E : (Fin 0 -> R) -> HProp) : ennreal
  := match LEM (E (fun i => Empty_rec i)) _ with inl _ => 1 | inr _ => 0 end.
Fixpoint lebesgue_vec `{Univalence} `{ExcludedMiddle} (n : nat)
  : ((Fin n -> R) -> HProp) -> ennreal
  := match n with
     | O => vec_point_mass
     | S n => epushforward vec_snoc (prod_measure (lebesgue_vec n) lebesgue)
     end.

(* in a section over `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}, with
   measurable_vec, measurable_prod and issigmaalgebra_prod as local instances *)
Global Instance issigmaalgebra_vec (n : nat) : IsSigmaAlgebra (Fin n -> R).
Lemma measurable_vec_coord (n : nat) (i : Fin n) : IsMeasurableMap (fun x : Fin n -> R => x i).
Lemma measurable_into_vec {Y : Type} `{IsSigmaAlgebra Y} (n : nat) (f : Y -> Fin n -> R)
  (hf : forall i, IsMeasurableMap (fun y => f y i))
  : IsMeasurableMap f.
Global Instance measurable_vec_snoc (n : nat) : IsMeasurableMap (@vec_snoc n).
Global Instance measurable_vec_unsnoc (n : nat) : IsMeasurableMap (@vec_unsnoc n).
Definition exhaustion_lebesgue : Exhaustion lebesgue.
Global Instance ismeasure_lebesgue_vec (n : nat) : IsMeasure (lebesgue_vec n).
Definition exhaustion_lebesgue_vec (n : nat) : Exhaustion (lebesgue_vec n).
Theorem lebesgue_vec_box (n : nat) (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
  : lebesgue_vec n (vec_box a b) = of_real (prod_fin n (fun i => b i - a i)).
Theorem integral_lebesgue_vec_S (n : nat) (f : (Fin n.+1 -> R) -> R)
  `{!IsIntegrable (lebesgue_vec (S n)) f}
  : integral (lebesgue_vec (S n)) f
    = integral (lebesgue_vec n) (fun y => integral lebesgue (fun t => f (vec_snoc (y, t)))).

(* continuous functions on a box; open_vec n := open_metric sup_dist, as in CompactBox *)
Theorem measurable_vec_continuous (n : nat) (f : (Fin n -> R) -> R) `{!IsContinuous f}
  : IsMeasurableMap f.
Lemma continuous_last (n : nat) (f : (Fin n.+1 -> R) -> R) `{!IsContinuous f}
  (y : Fin n -> R) (t : R)
  : continuity_pt (fun s => f (vec_snoc (y, s))) t.
Lemma integrable_box_continuous (n : nat) (f : (Fin n -> R) -> R) `{!IsContinuous f}
  (a b : Fin n -> R)
  : IsIntegrable (lebesgue_vec n) (fun x => rind (vec_box a b) x * f x).
Theorem integral_box_continuous_S (n : nat) (f : (Fin n.+1 -> R) -> R) `{!IsContinuous f}
  (a b : Fin n.+1 -> R) (hab : a (inr tt) ≤ b (inr tt))
  : integral (lebesgue_vec (S n)) (fun x => rind (vec_box a b) x * f x)
    = integral (lebesgue_vec n)
        (fun y => rind (vec_box (fun i => a (inl i)) (fun i => b (inl i))) y
                  * RiemannInt (fun s => f (vec_snoc (y, s))) (a (inr tt)) (b (inr tt))
                      (continuity_implies_RiemannInt _ _ _ hab
                         (fun s _ _ => continuous_last n f y s))).

(* translations, dilations, permutations, uniqueness *)
Lemma lebesgue_outer_translate (A : R -> HProp) (t : R)
  : lebesgue_outer (fun x => A (x + t)) = lebesgue_outer A.
Lemma lebesgue_outer_dilate (A : R -> HProp) (c : R) (hc : 0 < c)
  : lebesgue_outer (fun x => A (c * x)) = of_real (/ c) * lebesgue_outer A.
Lemma lebesgue_outer_reflect (A : R -> HProp)
  : lebesgue_outer (fun x => A (- x)) = lebesgue_outer A.
Theorem measure_unique_sf {X : Type} `{IsSigmaAlgebra X} (C : (X -> HProp) -> Type)
  `{!IsPiSystem C} (hC : forall U, C U -> is_measurable U)
  (hgen : forall U, is_measurable U -> measurable_generated C U)
  (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu}
  (T : nat -> X -> HProp) (cT : forall k, C (T k)) (inc : forall k, subset (T k) (T (S k)))
  (cover : forall x, merely {k : nat & T k x}) (fin : forall k, mu (T k) <> infty)
  (agree : forall U, C U -> mu U = nu U)
  (U : X -> HProp) (mU : is_measurable U)
  : mu U = nu U.
Definition is_vec_box {n : nat} (E : (Fin n -> R) -> HProp) : Type
  := {a : Fin n -> R & {b : Fin n -> R & vec_box a b = E}}.
Lemma generated_vec_box (n : nat) (E : (Fin n -> R) -> HProp) (mE : measurable_vec n E)
  : measurable_generated is_vec_box E.
Theorem measure_vec_unique (n : nat) (rho : ((Fin n -> R) -> HProp) -> ennreal)
  `{!IsMeasure rho}
  (hbox : forall a b, (forall i, a i ≤ b i) -> rho (vec_box a b) = lebesgue_vec n (vec_box a b))
  (E : (Fin n -> R) -> HProp) (mE : measurable_vec n E)
  : rho E = lebesgue_vec n E.
Theorem lebesgue_vec_permute (n : nat) (e : Fin n <~> Fin n)
  (E : (Fin n -> R) -> HProp) (mE : measurable_vec n E)
  : lebesgue_vec n (fun x => E (fun i => x (e i))) = lebesgue_vec n E.
Lemma lebesgue_vec_translate (n : nat) (v : Fin n -> R) (E : (Fin n -> R) -> HProp)
  (mE : measurable_vec n E)
  : lebesgue_vec n (fun x => E (fun i => x i + v i)) = lebesgue_vec n E.

(* the factors of elimination and the linear change of variables *)
Lemma det_switch_row_matrix (n : nat) (r1 r2 : Fin n) (ne : r1 <> r2)
  : det (switch_row_matrix (R := R) r1 r2) = - 1%hierarchy.
Lemma det_clear_matrix (n : nat) (c : Fin n -> R) (k : Fin n) (h : c k = 0)
  : det (clear_matrix c k) = 1.
Definition is_switch_or_clear {n : nat} (E : matrix (R := R) n n) : Type
  := ({r1 : Fin n & {r2 : Fin n & E = switch_row_matrix r1 r2}}
      + {c : Fin n -> R & {k : Fin n & (c k = 0) * (E = clear_matrix c k)}})%type.
Definition matrix_product {n : nat} (l : list (matrix (R := R) n n)) : matrix (R := R) n n
  := fold_right matrix_mult (identity_matrix n) l.
Theorem invertible_factor (n : nat) (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  : {l : list (matrix (R := R) n n) & {U : matrix (R := R) n n
      & ((forall E, InList E l -> is_switch_or_clear E) * is_upper_triangular U
         * diagonal_nonzero U * (A = matrix_mult (matrix_product l) U))%type}}.
Theorem lintegral_switch_or_clear (n : nat) (E : matrix (R := R) n n) (h : is_switch_or_clear E)
  (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
  : lintegral (lebesgue_vec n) (fun x => f (matrix_apply E x)) = lintegral (lebesgue_vec n) f.
Theorem lintegral_upper_triangular (n : nat) (U : matrix (R := R) n n)
  (u : is_upper_triangular U) (d : diagonal_nonzero U)
  (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
  : lintegral (lebesgue_vec n) (fun x => f (matrix_apply U x))
    = of_real (/ Rabs (prod_fin n (fun i => U i i))) * lintegral (lebesgue_vec n) f.
Theorem lintegral_linear (n : nat) (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
  : lintegral (lebesgue_vec n) (fun x => f (matrix_apply A x))
    = of_real (/ Rabs (det A)) * lintegral (lebesgue_vec n) f.
Corollary lebesgue_vec_linear_image (n : nat) (A B : matrix (R := R) n n)
  (inv : matrix_inverse A B) (E : (Fin n -> R) -> HProp) (mE : measurable_vec n E)
  : lebesgue_vec n (fun x => E (matrix_apply B x)) = of_real (Rabs (det A)) * lebesgue_vec n E.
```

**Already in Quince.**

- `Topology/CompactBox`: `vec_box`, `vec_snoc`, `compact_box`; `Compact`'s
  `compact_image`, `MetricCompact.compact_bounded`.
- `SequenceSigma`: `measurable_seq`, `measurable_into_seq` (the model for
  step 1), `measurable_pair`; `ProductSigma`: `measurable_prod`,
  `measurable_fst`, `measurable_snd`, `rect`.
- `ChangeOfVariables`: `epushforward`, `ismeasure_epushforward`,
  `lintegral_pushforward`, `integral_pushforward`. `ProductMeasure`,
  `ProductSigmaFinite`: `prod_measure`, `ismeasure_prod_measure_sf`,
  `prod_measure_rect_sf`. `Fubini.fubini_l`, `Tonelli.tonelli_r`.
- `LebesgueBorel`: `lebesgue`, `lebesgue_closed_interval`;
  `ExtendedSup.lebesgue_outer`; `OuterMeasure`'s covers for step 6.
  `LebesgueRiemann.lebesgue_riemann_closed`,
  `LebesgueContinuous.lebesgue_riemann_continuous`.
- `RealGrid`: `grid`, `grid_near`, `grid_piece`, `open_sup_grid_piece`;
  `Hierarchy/DiagonalSum.diag_pair`.
- `SigmaFinite`: `Exhaustion`, `restrict`, `emeasure_sup_restrict`;
  `MeasureUnique.measure_unique_choice`; `ProductSigmaUnique` is the
  model for `measure_unique_sf`.
- `LinearAlgebra`: `Elimination.elimination_pivoted`,
  `elimination_found_def`, `ClearColumn.clear_matrix`, `clear_map`,
  `unclear_map`, `clear_matrix_inverse`, `RowSwitch.switch_row_matrix`,
  `Invertible.pivoted_full_upper`, `BackSubstitution.is_upper_triangular`,
  `Determinant.det_swap_rows`, `det_row_plus`, `det_row_scale`, `det_repeated_row`,
  `DetInvertible.det_upper_triangular`, `DetMult.det_mult`,
  `PermSum.prod_fin`, `prod_fin_equiv`; `Algebra/MatrixRing.matrix_apply`.

**Obstacles.**

- Quince has no multivariable Riemann integral. "The integral of a
  continuous function on a box the iterated one" therefore becomes:
  the `λⁿ` integral equals the iterated section 5 integrals. Lebl's
  statement is about the Riemann integral on rectangles; the lead
  should confirm the reading.
- Borel sets only, with no completion. Tao's Example 1.7.13 needs the
  completion to reach the whole Lebesgue σ-algebra. Tao's Exercise
  1.2.21 also covers singular `T`, whose images of Borel sets need not
  be Borel. The statements here take `A` invertible, and the image is
  the preimage under `B`.
- `CompactBox`'s `open_vec` is a `#[local]` instance. A file that
  states continuity on `Fin n -> R` declares it again, or the lead
  moves one shared instance to `SupMetric`. `measurable_vec`'s instance
  goes in the file that defines it (`hierarchy.md`).
- `Measure/` cannot import `Probability/`, where `dirac` lives, so the
  point mass at `n = 0` gets its own name, `vec_point_mass`. The
  recursion could start at `n = 1` instead, at the cost of an index
  shift.
- `R_decpaths` is not an instance (`Reals/Order`), and elimination
  takes `DecidablePaths F`. Pass it locally where `invertible_factor`
  uses `elimination_pivoted`. `IsCommutativeRing R` needs the imports
  `Field`, `OrderedRing` and `OrderedField` (`pitfalls.md`, Instance
  search).
- `pitfalls.md`, Universes: build measurability of `t ↦ t + v` and
  `t ↦ c t` where it is used, with `borel_continuous_R`. Numerals: write
  `- 1` against `R` as `- 1%hierarchy` or `- (1 : R)`.
- Choice: `lebesgue` already carries `HasTrChoice 0 nat`, and so does
  `tonelli_r` in step 9.

**Split.** (a1) Steps 1–4, with the box values and exhaustions.
(a2) Step 5, continuous functions on boxes, including the Borel
inclusion. (a3) Steps 6–7, invariance and uniqueness by boxes.
(a4) Steps 8–10, the factorisation (a `LinearAlgebra/` lemma) and the
change of variables. (a2) and (a3) both need (a1); (a4) needs (a3).

**Checked against.** Tao, preliminary version of the 2011 edition,
pp. 11–12, 41, 66, 195 and 199, the text and the rendered pp. 41, 66
and 199; Lebl, *Basic Analysis II*, version 6.3, p. 106, the text and
the rendered page; Spivak not read; the statements typechecked at
`05b6a89`.

**Route taken for (a1) (2026-10-24).** `Measure/VecSigma`,
`LebesgueVec`, `IteratedVec`. Departures from the proposal above:

- `measurable_vec n` is not `measurable_generated is_vec_cylinder` but
  that σ-algebra (`vec_generated n`) resized by `DistSet.resize_hprop`,
  with `measurable_vec_iff` between them. Generated as it is, the
  σ-algebra on `Fin n.+1 -> R` lies strictly above the product one on
  `(Fin n -> R) * R` (`measurable_vec_snoc` pulls the target's
  generation back to the source), which lies above the one on
  `Fin n -> R`; `IsMeasure (lebesgue_vec n)` by induction on `n` then
  fails with a universe inconsistency. Resized, all `n` share one
  universe instance. `measurable_vec` and `issigmaalgebra_vec` are
  global instances and take `Funext`/`Univalence` and `ExcludedMiddle`.
- Boxes are measurable as a finite meet of cylinders
  (`measurable_fin_meet`), in one σ-algebra; `vec_box_snoc` gives the
  preimage under `vec_snoc` as a rectangle over `vec_init`.
- `vec_point_mass` is defined by `LEM`, and is a measure because it is
  the image of `restrict lebesgue (closed_interval 0 1)` under the
  constant map at `vec_zero`.
- `exhaustion_lebesgue` (`[-(k+1), k+1]`) and `exhaustion_lebesgue_vec`
  (`vec_cube n k`) are in `LebesgueVec`; `prod_fin_nonneg` is there too.
- `lintegral_lebesgue_vec_S` and `integral_lebesgue_vec_S` take no
  choice beyond `lebesgue`'s own `HasTrChoice 0 nat`.

**Route taken for (a2) (2026-10-24).** `Measure/VecGrid`,
`BoxContinuous`. Index vectors are listed by `vec_index` along
`diag_pair` (`vec_index_onto`), grid boxes are `vec_grid_box`, and
`fin_merely_choice` picks one grid interval per coordinate.
`integrable_box_continuous` and `integral_box_continuous_S` take
`hab : forall i, a i ≤ b i`, since the box's measure is computed by
`lebesgue_vec_box`. The full `n`-fold iterated formula (Lebl's
corollary) is not stated; `integral_box_continuous_S` is its step.
Each file declares `open_vec` locally again, as `CompactBox` does.

**Route taken for (a3) (2026-10-24).** `Measure/SigmaFiniteUnique`,
`VecBoxUnique`, `LebesgueVecInvariant`. Step 6 was already present:
`LebesgueTranslate.lebesgue_outer_reflect` and `IntegralTranslate`'s
`lebesgue_translate` and `lebesgue_dilate`; `lebesgue_reflect` restates
the reflection for `lebesgue`. Departures from the proposal above:

- `is_vec_box` is a box with ordered ends or the empty set, so that it
  is a π-system (`ispisystem_vec_box`, through `vec_box_meet` and
  `vec_box_empty`); `measure_vec_unique`'s hypothesis is on ordered boxes.
- `generated_vec_box` takes `vec_generated n E`, not `measurable_vec n E`.
  It eliminates into the box σ-algebra resized (`box_generated`), and
  converts that σ-algebra between two universes: `vec_generated`'s and
  the Borel sets', which differ where `lebesgue_vec` is a measure
  (`pitfalls.md`, Universes).
- The translation is `vec_shift v x = x - v`, as `translate` is on `R`,
  so `preimage (vec_shift v) E` is `E + v`; its coordinates are
  measurable as composites with `measurable_translate`.
- The integral forms, `lintegral_lebesgue_vec_translate`,
  `integral_lebesgue_vec_permute` and the other two, are in
  `LebesgueVecInvariant`, for step 9.

**Route taken for (a4a) (2026-10-24).** (a4) was split into (a4a), step
8 with the determinants of step 9, and (a4b), steps 9–10's change of
variables. `LinearAlgebra/ElementaryFactor`: `elimination_factored`
repeats `elimination_pivoted`'s induction keeping the list of factors
and the list of their inverses, the clearing's inverse rewritten as the
clearing by `- c` (`unclear_matrix`); `invertible_factor` states
`A = matrix_product l * U` with `all_switch_or_clear l`, a `Fixpoint`
in place of the proposal's `InList`. `LinearAlgebra/ElementaryDet`:
`det_switch_row_matrix` and `det_clear_matrix`, through
`det_row_replace`. For (a4b), over `R` pass `R_decpaths` locally
(Obstacles above); a switch with `r1 = r2` is the identity, so
`lintegral_switch_or_clear` needs no case for it beyond `det` being
`1` there.

**Route taken for (a4b) (2026-10-24).** The route that applies the
section formula to both sides of one equation and dilates the integral
over the last coordinate fails on universes: the measures of the
sections, measurable as a function of `t` by `measurable_section_measure_r`,
are measurable only at a universe below the product σ-algebra, and
`lintegral_pushforward` wants them at that of the integral. What landed
avoids that measurability. `Measure/LinearUpper` proves
`λⁿ(U⁻¹ E) = |det U|⁻¹ λⁿ(E)` for upper triangular `U` by induction on
`n`, through `measure_vec_unique` on boxes: the preimage of a box
`B × [α, β]` has sections `U'⁻¹(B - t u)` or `∅`, read pointwise by the
hypothesis, so their integral is `lintegral_indicator` of a constant on
`{t | δ t ∈ [α, β]}`. `Measure/LinearElementary` adds switches,
clearings (conjugated by a swap to the last column, upper triangular)
and `invertible_factor`. `Measure/MeasureScale` holds the scaled measure
that `measure_vec_unique` compares with `λⁿ`.

**Route taken for (a4c) (2026-10-24).** `LinearIntegral.lintegral_linear`
rewrites `∫ f(A x) dx` as the integral of `f` against the pushforward
of `λⁿ` along `A` (`lintegral_pushforward`), replaces that measure by
`|det A|⁻¹ λⁿ` with `LintegralCongr.lintegral_measure_congr`, which
needs agreement only on measurable sets (where (a4b) gives it), and
takes the constant out with `IntegralScaling.lintegral_measure_scale`.
The one universe step: `lintegral_measure_congr` hands over
measurability at its own σ-algebra instance, and `lebesgue_vec_linear`
takes it through `LinearChange.measurable_vec_change`.

## The Radon–Nikodym theorem and the Lebesgue decomposition

**Statements.** Axler, *Measure, Integration & Real Analysis* (Springer
GTM 282, 2020), section 9B, read in the author's open PDF (dated
2026-06-12 on its first page):

- 9.28, p. 268: `ν ⊥ μ` when `X` splits into disjoint measurable `A`,
  `B` with `ν(E) = ν(E ∩ A)` and `μ(E) = μ(E ∩ B)`. 9.32, p. 270:
  `ν ≪ μ` when `μ(E) = 0` implies `ν(E) = 0`. 9.34, p. 270: a measure
  that is both is `0`.
- 9.35 (Lebesgue Decomposition Theorem), p. 271: for a positive
  measure `μ` and a complex (so finite) measure `ν`, there are unique
  `ν_a ≪ μ` and `ν_s ⊥ μ` with `ν = ν_a + ν_s`. Axler proves it
  directly, by taking a `μ`-null set of maximal `|ν|`-measure.
- 9.36 (Radon–Nikodym Theorem), p. 272: for σ-finite `μ` and complex
  `ν ≪ μ` there is `h ∈ L¹(μ)` with `dν = h dμ`. The proof,
  pp. 272–274, uses von Neumann's argument: for finite positive `μ` and
  `ν`, `f ↦ ∫ f dν` is a bounded functional on `L²(ν + μ)` (9.37, 9.38).
  Riesz (8.47, p. 233) gives `g` with
  `∫ f (1 − g) dν = ∫ f g dμ` (9.39). Then come σ-finite `μ`, then
  real `ν`, then complex `ν`.
- Rudin, *Real and Complex Analysis*, Theorem 6.10, from memory and not
  read: von Neumann's proof gives the decomposition and the derivative
  together, with `B = {g = 1}` carrying the singular part and the test
  functions `(1 + g + ⋯ + gⁿ) χ_E`.

**Route.**

1. The sum `ρ = μ + ν` of two `[0, ∞]`-valued measures is a measure.
   Its partial sums are sums of increasing partial sums
   (`sup_seq_plus`). Its `lintegral` is the sum of the two: first for
   representations, then by monotone convergence, as `WithDensity` and
   `ChangeOfVariables` do. A `ρ`-null set is `ν`-null.
2. Finite `μ` and `ν`. On `LpFun ρ 2`, the map `f ↦ ∫ f dν` respects
   `ρ`-a.e. equality (`integral_ae_eq`), so it descends to `Lp ρ 2` by
   `Quotient_rec`, as `l2_qinner` does by `Quotient_rec2`. It is linear.
   It is bounded with constant `√ρ(X)`, since
   `|∫ f dν| ≤ ∫ |f| dρ = ⟨|f|, 1⟩ ≤ ‖f‖ ‖1‖`, where `1 ∈ L²(ρ)` by
   `islp_rind` at `⊤`, and `inner_abs_le_norm` bounds the inner product.
   Axler uses Hölder's inequality for the same bound.
3. `riesz` with `ishilbert_l2` gives a class. A representative `g`
   (strip the truncation, since the goal is `merely`) has
   `∫ f dν = ∫ f g dρ` for `f ∈ L²(ρ)`.
4. `0 ≤ g ≤ 1` almost everywhere, without `ν ≪ μ`. With `f` the
   indicator of `{g < 0}`, `ν{g < 0} = ∫_{g<0} g dρ ≤ 0`, so both
   vanish and `ρ{g < 0} = 0`. With `{g > 1}`,
   `ν{g > 1} = ∫_{g>1} g dρ ≥ ρ{g > 1} ≥ ν{g > 1}`, so
   `∫_{g>1} (g − 1) dρ = 0` and `ρ{g > 1} = 0` (`ae_zero_of_lintegral`).
   Replace `g` by its clamp to `[0, 1]`, which is equal almost
   everywhere. Axler moves `g` into `[0, 1)` using `ν ≪ μ` at this
   point. Keeping `{g = 1}` instead gives the decomposition; this
   change is the hint's own reading of Axler's proof, and it agrees
   with Rudin's 6.10 as remembered.
5. `B = {g = 1}`. The identity with `f = 1_B` gives
   `0 = ∫_B (1 − g) dν = ∫_B g dμ = μ(B)`.
6. With `f = (1 + g + ⋯ + gⁿ) 1_U`, bounded since `0 ≤ g ≤ 1`, the
   identity reads `∫_U (1 − gⁿ⁺¹) dν = ∫_U (g + ⋯ + gⁿ⁺¹) dμ`. On the
   left, `1 − gⁿ⁺¹` increases to the indicator of `Bᶜ`. On the right,
   off `B` the sums increase to `h = g / (1 − g)` (`GP_infinite`), and
   `μ(B) = 0`. Monotone convergence (`lintegral_sup_seq`) on both sides
   gives `ν(U ⊓ Bᶜ) = with_density μ h U`, with `h := 0` on `B`;
   `measurable_real_lim` gives its measurability. Work in `lintegral`
   throughout, as all terms are non-negative. Then `emeasure_split`
   adds `ν(U ⊓ B)`.
7. σ-finite `μ`. Let `Dₖ` be the disjoint differences of the
   exhaustion. Apply step 6 to `μ` and `ν` restricted to `Dₖ`, picking
   the `(Bₖ, hₖ)` by countable choice. Set `B = ⋃ (Bₖ ⊓ Dₖ)` and
   `h = Σ hₖ 1_{Dₖ}`, and use the countable additivity of
   `with_density`. Axler glues increasing restrictions instead and
   compares the `hₖ` almost everywhere; disjoint pieces avoid that
   comparison.
8. Radon–Nikodym: `ν ≪ μ` and `μ(U ⊓ B) = 0` give `ν(U ⊓ B) = 0`.
9. Uniqueness of `h`. On each piece of the exhaustion, `h` and `h'`
   are integrable and have the same integral over every measurable
   set, so they agree almost everywhere there (`ae_eq_of_sets`);
   `ae_countable` gathers the pieces. Uniqueness of the decomposition
   follows Axler's 9.34.

**Lemmas in build order.**

```coq
(* proposed *)
Definition abs_cont {X : Type} `{Measurable X} (nu mu : (X -> HProp) -> ennreal) : Type
  := forall U, is_measurable U -> mu U = 0 -> nu U = 0.
Definition mutually_singular `{Funext} {X : Type} `{Measurable X}
  (nu mu : (X -> HProp) -> ennreal) : HProp
  := merely {S : X -> HProp & (is_measurable S * (mu S = 0) * (nu (complement S) = 0))%type}.
Definition measure_plus {X : Type} (mu nu : (X -> HProp) -> ennreal) (U : X -> HProp) : ennreal
  := mu U + nu U.

(* over `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
   (mu nu : (X -> HProp) -> ennreal) `{!IsMeasure mu} `{!IsMeasure nu} *)
Global Instance ismeasure_plus : IsMeasure (measure_plus mu nu).
Theorem lintegral_measure_plus (f : X -> ennreal) `{!IsMeasurableMap f}
  : lintegral (measure_plus mu nu) f = lintegral mu f + lintegral nu f.
Lemma integrable_plus_l (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
  : IsIntegrable nu f.
Lemma integral_measure_plus (f : X -> R) `{!IsIntegrable (measure_plus mu nu) f}
  : integral (measure_plus mu nu) f = integral mu f + integral nu f.
Lemma ae_plus_r (P : X -> Type) (a : ae (measure_plus mu nu) P) : ae nu P.

(* adding `{HasTrChoice 0 nat}, (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty), and
   Local Notation rho := (measure_plus mu nu) *)
Definition vn_functional : Lp rho 2 -> R.   (* Quotient_rec of f ↦ integral nu f *)
Lemma vn_functional_class (f : LpFun rho 2)
  : vn_functional (lp_class rho 2 f) = integral nu f.
Global Instance ismodulehom_vn_functional : IsModuleHom (R := R) vn_functional.
Lemma isbounded_vn_functional : IsBounded (l2_qinner rho) vn_functional.
Theorem vn_density
  : merely {g : X -> R & (IsMeasurableMap g * (forall x, (0 ≤ g x) * (g x ≤ 1))
      * (forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => (f x * g x)%hierarchy)))%type}.
Theorem lebesgue_decomposition_finite
  : merely {B : X -> HProp & {h : X -> R & (is_measurable B * (mu B = 0) * IsMeasurableMap h
      * (forall x, 0 ≤ h x)
      * (forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy))%type}}.

(* σ-finite mu: (em : Exhaustion mu) (hnu : nu ⊤ <> infty), with `{HasTrChoice 0 nat} *)
Theorem lebesgue_decomposition
  : merely {B : X -> HProp & {h : X -> R & (is_measurable B * (mu B = 0) * IsMeasurableMap h
      * (forall x, 0 ≤ h x)
      * (forall U, is_measurable U -> nu U = (with_density mu h U + nu (U ⊓ B))%hierarchy))%type}}.
Corollary lebesgue_decomposition_singular (B : X -> HProp) (mB : is_measurable B)
  (z : mu B = 0)
  : mutually_singular (fun U => nu (U ⊓ B)) mu.
Theorem radon_nikodym (ac : abs_cont nu mu)
  : merely {h : X -> R & (IsMeasurableMap h * (forall x, 0 ≤ h x)
      * (forall U, is_measurable U -> nu U = with_density mu h U))%type}.
Theorem radon_nikodym_unique (h h' : X -> R) `{!IsMeasurableMap h} `{!IsMeasurableMap h'}
  (hh : forall x, 0 ≤ h x) (hh' : forall x, 0 ≤ h' x)
  (e : forall U, is_measurable U -> with_density mu h U = with_density mu h' U)
  (fin : forall U, is_measurable U -> with_density mu h U <> infty)
  : ae_eq mu h h'.
```

**Already in Quince.**

- `WithDensity`: `with_density`, `ismeasure_with_density`,
  `lintegral_with_density`, `integral_with_density`;
  `srep_integral_with_density` is the model for `lintegral_measure_plus`.
- `L2Hilbert`: `l2_qinner`, `isinnerproduct_l2`, `ishilbert_l2` (under
  countable choice). `L2Inner.islp_rind`. `LpSpace`: `LpFun`, `Lp`,
  `lp_class`, `lp_class_eq`, `ae_eq_of_lp_class`.
- `Topology/Riesz.riesz`, `LinearFunctional.IsBounded`,
  `InnerNorm.inner_abs_le_norm`.
- `Integral.lintegral_sup_seq` (monotone convergence),
  `IntegralAE`: `integral_ae_eq`, `ae_zero_of_lintegral`;
  `AELimit.ae_countable`; `IntegrableSets.ae_eq_of_sets`;
  `MeasurableLimit.measurable_real_lim`; `Analysis/GeometricSeries.GP_infinite`.
- `SigmaFinite`: `Exhaustion`, `restrict`, `ismeasure_restrict`,
  `restrict_finite`; `DisjointDifferences.seq_diff`; `Measure.emeasure_split`;
  `ExtendedSeries.sup_seq_plus`.
- `FiniteMeasure.isfinitemeasure_plus` is the real-valued sum; the
  `[0, ∞]` sum is new.
- Not a copy: `CondExpL1Exists` and `CondExpPosExists` build, by
  projection, a density for `ν = f μ` on a sub-σ-algebra; they do not
  give a density for an arbitrary `ν ≪ μ`.

**Obstacles.**

- Scope. Quince has no signed or complex measures, so Axler's last two
  cases (real and complex `ν`, pp. 273–274) wait for them. The node is
  read here as finite positive `ν` and σ-finite `μ`. A σ-finite `ν`
  would follow through an exhaustion of `ν`, which is not stated.
- `riesz` and `ishilbert_l2` take `HasTrChoice 0 nat`, as does step 7's
  choice of the `(Bₖ, hₖ)`. `ExcludedMiddle` runs throughout.
- `pitfalls.md`, Universes: a section `Let` over `lintegral` is slow,
  so `ρ` is a `Local Notation`. Build the measurability of the clamp
  with `borel_continuous_R` where it is used.
- Statements mixing type formers with arithmetic need `%type` and
  `%hierarchy`, as above.

**Split.** (a) Steps 1–6: the measure sum and the finite
decomposition. (b) Steps 7–9: σ-finite `μ`, Radon–Nikodym, uniqueness.

**Landed (a), 2026-10-24.** `Measure/MeasurePlus` (`measure_plus`,
`ismeasure_plus`, `lintegral_measure_plus`, `integral_measure_plus`,
`ae_plus_l`/`_r`), `VonNeumann` (`vn_functional`, `vn_density`, whose
`g` is in `L²(ρ)` but not clamped, and `vn_identity`:
`∫ f (1 − g) dν = ∫ f g dμ`), `VonNeumannNull` (`vn_big_null`,
`vn_neg_null`), `LebesgueDecompositionFinite`
(`lebesgue_decomposition_finite`). Step 4 changed: no clamp. Following
Axler, `B = vn_big g = {g ≥ 1}` has `μ(B) = 0` and `N = {g < 0}` has
`ν(N) = 0` directly from the identity, and `h = vn_h g` is
`g / (1 − g)` on `{0 ≤ g < 1}`, `0` elsewhere, measurable as the limit
of the right-hand partial sums. For (b), `vn_decomposition g lg hg U mU`
is step 6's identity for one `g`; the σ-finite step can apply
`lebesgue_decomposition_finite` to `restrict` on each piece. In a
section whose `Context` holds `(lg : IsLp rho 2 g)`, instance search
does not find `lg`: pass it by name (`(IsLp1 := lg)`).

**Landed (b1), 2026-10-24.** Step 7 changed: no gluing and no choice
of the `(Bₖ, hₖ)`. `Measure/SigmaFiniteWeight` builds `sf_weight mu em`,
positive, constant on the disjoint differences of the exhaustion, with
`with_density mu (sf_weight mu em) ⊤ ≤ 1` (`sf_weight_finite`) and the
same null sets (`sf_weight_null`); `Measure/RadonNikodym` applies
`lebesgue_decomposition_finite` to that finite measure and `ν`
(`lebesgue_decomposition`, `lebesgue_decomposition_singular`,
`radon_nikodym`, with `abs_cont` and `mutually_singular`). Step 9,
uniqueness, is row (b2).

**Landed (b2), 2026-10-24.** `Measure/RadonNikodymUnique`. Step 9
changed: no pieces of the exhaustion and no `ae_countable`. When the
measure `h μ` is finite, `h` is integrable over `μ`, so
`ae_eq_of_sets` (with `G` the ambient σ-algebra) gives
`radon_nikodym_unique` with `fin` at `⊤` only. For the decomposition,
each singular part equals `ν(U ∩ B ∩ B')`, since `h μ` vanishes on
`μ`-null sets (`with_density_null`), and the finite singular part
cancels (`ennreal_plus_cancel_r`), in place of Axler's subtraction of
signed measures and 9.34 (pp. 270–271, rendered).

**Checked against.** Axler, GTM 282, pp. 233, 268 and 270–274, the text
and the rendered pp. 271 and 272; Rudin from memory only; the
statements typechecked at `05b6a89`.
