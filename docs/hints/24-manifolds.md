# Hints: 24. Calculus on manifolds

Hints for the absent original nodes of section 24 of the
[concept map](../concept-map/24-manifolds.md); [README.md](README.md)
says what a hint holds. The statements below typecheck, with their
proofs `Admitted`, against `05b6a89`.

The section builds on three nodes that were hints when it was written
and have since landed, and reuses their shapes: section 16's tensor
calculus (b′) (`Analysis/OpenVec`'s `IsOpenVec`,
`Tensor/IteratedPartialsOpen`'s `IsIteratedPartialsOn` and
`PartialsContinuousOn`), section 13's integration on `R`ⁿ (a)
(`Measure/LebesgueVec`'s `lebesgue_vec`, `LinearIntegral`'s
`lintegral_linear`, `SigmaFiniteUnique`'s `measure_unique_sf`, the
box and permutation lemmas) and section 12's compact metric spaces
(`Topology/CompactMetric`'s `lebesgue_number`). The scratch files
stated those shapes as definitions or admitted lemmas, as the hints
gave them; a landed name or statement may differ, and wins.
Everything below marked "proposed" is new here.

Three conventions run through the section and should be fixed by the
first batch:

- Maps are total on `Rⁿ` (`fvec (R := R) n`), and a set `U` with
  `IsOpenVec U` says where hypotheses hold, as in (b′). Derivatives are
  passed as data beside the map (a Jacobian `D`, a partials family
  `P`), as section 5 and section 16 do; nothing below defines a total
  derivative operator.
- A `k`-form on `Rⁿ` is a field of maps `(Fin k -> fvec n) -> R`,
  alternating and multilinear at each point of `U` (`Tensor/Alternating`,
  `Tensor/Multilinear`). Index `i : Fin k.+1` counts from `0` with
  `fin_to_nat`, and `inr tt` is the last index (`fin_last`).
- `Combinatorics/FinArith.equiv_fin_add l k` sends `Fin k` (its `inr`)
  to the first `k` places of `Fin (l + k)` and `Fin l` to the last `l`.
  So the wedge of a `k`-form and an `l`-form has degree `l + k`, and
  reads its first factor through `inr`. This follows from the recursion
  in `equiv_fin_add`, read for this hint, not from a lemma; a batch
  should prove it as `fin_to_nat (equiv_fin_add l k (inr i)) =
  fin_to_nat i` before relying on it.

## Calculus on open subsets of `R`ⁿ

**Statements.** Lebl, *Basic Analysis II*, version 6.3 (dated
2026-05-15), chapter 8, read in the author's PDF:

- Definition 8.3.1, p. 35: `f : U → Rᵐ`, `U` open, is differentiable at
  `x ∈ U` when some linear `A` has `‖f(x + h) - f(x) - A h‖ / ‖h‖ → 0`.
- Theorem 8.3.7 (chain rule), p. 38: for `U ⊂ Rⁿ`, `V ⊂ Rᵐ` open,
  `f(U) ⊂ V`, `f` differentiable at `p` and `g` at `f(p)`, `g ∘ f` is
  differentiable at `p` with derivative `g'(f(p)) f'(p)`.
- Definition 8.4.5 and Proposition 8.4.6, p. 48: `f` is `C¹` on open
  `U` when it is differentiable and `f'` is continuous, which holds if
  and only if all partials exist and are continuous on `U`.
- Definition 8.6.1, p. 60: `Cᵏ` on open `U`, all partials up to order
  `k` existing and continuous on `U`.

Sjamaar, *Manifolds and Differential Forms*, revised edition (Cornell,
2017), read in the author's PDF: Theorem B.2, p. 148 (chain rule): for
`U ⊆ Rⁿ`, `V ⊆ Rᵐ` open and `φ : U → V`, `ψ : V → Rˡ` of class `Cʳ`,
`ψ ∘ φ` is `Cʳ`, with `D(ψ ∘ φ)(x) = Dψ(φ(x)) Dφ(x)`. This is the
node's "smooth maps closed under composition". Sjamaar's "smooth" is
`C^∞`.

**Route.**

1. Open sets: `IsOpenVec` from section 16's (b′), now in
   `Analysis/OpenVec`, with `isopenvec_iff_open` in
   `Topology/EuclideanCompact`. Add the meet of two open sets and the
   preimage of an open set under a map continuous at each point of an
   open set (`continuous_at_vec`), intersected with that set.
2. Locality of the derivative: `HasDerivativeAt` already looks only near
   `x`, but a lemma saying so is needed whenever a map is changed off
   `U`: maps equal on a ball `dot k k < r` have the same derivatives.
   The remainder bound is unchanged for `dot h h < min r d`.
3. `C¹` on `U`: `ContinuousPartials.continuous_partials_deriv` is
   already local (it takes the partials on a ball `dot k k < r` and
   their continuity at `x`); with the radius from openness it gives
   Lebl's Proposition 8.4.6 (⇐) at every point of `U`.
4. The chain rule for partials on open sets: from step 3,
   `VecChainRule.deriv_compose` and `DirectionalDerivative.deriv_partial`,
   `∂ⱼ(g ∘ f) = Σₗ (∂ₗ g ∘ f) ∂ⱼ fₗ`.
5. `Cᵏ` on `U`, proposed as section 16's two `On` predicates under a
   truncated existential (`IsCkOn`), coordinatewise for maps into `Rᵐ`
   (`IsCkMapOn`), and `C^∞` with one family good for every order
   (`IsSmoothOn`). (b′)'s `iterated_partials_on_unique` makes the
   family unique on `U`, so the truncation costs nothing when the goal
   is an equation in `R`.
6. The recursion: `C^{K+1}` from first partials that are continuous and
   `Cᴷ` (`isckon_of_partials`, building the family `w ↦ D_j`-family
   with `j` appended, since `P (i :: w)` is `∂ᵢ` of `P w`), and back
   (`partials_isckon`).
7. Closure: constants, coordinates, sums, and products (the Leibniz
   rule for words, by induction on `K` with step 6).
8. Composition by induction on `K` with steps 4, 6 and 7, the argument
   of Sjamaar's B.2: `∂ⱼ(g ∘ f)` is a sum of products of `(∂ₗ g) ∘ f`,
   which is `Cᴷ` by the induction hypothesis, and `∂ⱼ fₗ`, which is
   `Cᴷ` since `f` is `C^{K+1}`. Smooth maps follow for every `K`.

**Lemmas in build order.**

```coq
(* section 16's (b′) shapes, as proposed in its hint *)
Definition IsOpenVec {n : nat} (U : fvec (R := R) n -> HProp) : Type := ...
Definition IsIteratedPartialsOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R) : Type := ...
Definition PartialsContinuousOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (P : list (Fin n) -> fvec (R := R) n -> R) : Type := ...

(* proposed: Analysis/OpenSubsets *)
Definition IsCkOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) : Type
  := merely {P : list (Fin n) -> fvec (R := R) n -> R
             & prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}.
Definition IsSmoothOn {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R) : Type
  := merely {P : list (Fin n) -> fvec (R := R) n -> R
             & forall K, prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}.
Definition IsCkMapOn {n m : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall i, IsCkOn U K (fun y => f y i).
Definition IsSmoothMapOn {n m : nat} (U : fvec (R := R) n -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall i, IsSmoothOn U (fun y => f y i).
Definition MapsInto {n m : nat} (U : fvec (R := R) n -> HProp) (V : fvec (R := R) m -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall x, U x -> V (f x).

Lemma isopenvec_meet {n : nat} (U V : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (oV : IsOpenVec V) : IsOpenVec (U ⊓ V).
Lemma isopenvec_preimage {n m : nat} (U : fvec (R := R) n -> HProp) (V : fvec (R := R) m -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) (oU : IsOpenVec U) (oV : IsOpenVec V)
  (hc : forall x, U x -> continuous_at_vec f x)
  : IsOpenVec (U ⊓ preimage f V).
Lemma hasderivativeat_local {n m : nat} (f g : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m) (r : R) (pr : 0 < r)
  (h : forall k, dot k k < r -> f (x + k) = g (x + k))
  : HasDerivativeAt f x L -> HasDerivativeAt g x L.

(* in a section over `{Funext} *)
Theorem deriv_of_partials_on {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (f : fvec (R := R) n -> fvec (R := R) m) (D : fvec n -> matrix (R := R) m n)
  (hD : forall y, U y -> forall i j, rpartial (fun z => f z i) y j (D y i j))
  (hc : forall y, U y -> forall i, continuous_at_vec (fun z => D z i) y)
  : forall x, U x -> HasDerivativeAt f x (matrix_apply (D x)).
Lemma rpartial_compose_on {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R) (hfU : MapsInto U V f)
  (Df : fvec n -> matrix (R := R) m n) (Dg : fvec m -> fvec (R := R) m)
  (hDf : forall y, U y -> forall i j, rpartial (fun z => f z i) y j (Df y i j))
  (hcf : forall y, U y -> forall i, continuous_at_vec (fun z => Df z i) y)
  (hDg : forall y, V y -> forall l, rpartial g y l (Dg y l))
  (hcg : forall y, V y -> continuous_at_vec Dg y)
  (x : fvec n) (u : U x) (j : Fin n)
  : rpartial (fun z => g (f z)) x j (sum_fin m (fun l => Dg (f x) l * Df x l j)).
Lemma isckon_of_partials {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
  (f : fvec (R := R) n -> R) (D : Fin n -> fvec (R := R) n -> R)
  (hD : forall y, U y -> forall j, rpartial f y j (D j y))
  (hc : forall y, U y -> continuous_at_vec (fun z j => D j z) y)
  (hk : forall j, IsCkOn U K (D j))
  : IsCkOn U (S K) f.
Lemma partials_isckon {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
  (f : fvec (R := R) n -> R) (hf : IsCkOn U (S K) f) (D : Fin n -> fvec (R := R) n -> R)
  (hD : forall y, U y -> forall j, rpartial f y j (D j y))
  : forall j, IsCkOn U K (D j).
Lemma isckon_const {n : nat} (U : fvec (R := R) n -> HProp) (K : nat) (c : R)
  : IsCkOn U K (fun _ => c).
Lemma isckon_coord {n : nat} (U : fvec (R := R) n -> HProp) (K : nat) (i : Fin n)
  : IsCkOn U K (fun y => y i).
Lemma isckon_plus {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
  (f g : fvec (R := R) n -> R) (hf : IsCkOn U K f) (hg : IsCkOn U K g)
  : IsCkOn U K (fun y => f y + g y).
Lemma isckon_mult {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
  (f g : fvec (R := R) n -> R) (hf : IsCkOn U K f) (hg : IsCkOn U K g)
  : IsCkOn U K (fun y => f y * g y).
Theorem isckon_compose {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (K : nat)
  (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R)
  (hf : IsCkMapOn U (S K) f) (hfU : MapsInto U V f) (hg : IsCkOn V (S K) g)
  : IsCkOn U (S K) (fun y => g (f y)).
Corollary issmoothon_compose {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R)
  (hf : IsSmoothMapOn U f) (hfU : MapsInto U V f) (hg : IsSmoothOn V g)
  : IsSmoothOn U (fun y => g (f y)).
```

**Already in Quince.**

- `Analysis/FrechetDerivative`: `HasDerivativeAt`, `small_remainder`,
  `continuous_at_vec`, `deriv_continuous`, `deriv_linear`, `deriv_plus`.
- `Analysis/VecChainRule.deriv_compose`;
  `Analysis/DirectionalDerivative.deriv_partial`, `deriv_jacobian`,
  `deriv_unique`.
- `Analysis/ContinuousPartials.continuous_partials_deriv` (local, step
  3) and `deriv_of_coordinates`.
- `Analysis/PartialIncrement.rpartial`; `Tensor/IteratedPartials`'s
  `IsIteratedPartials` and `PartialsContinuous`, of which (b′)'s
  predicates are the `On` forms.
- `Analysis/Derivatives.derivable_pt_lim_mult` and `derivable_pt_lim_plus`
  for step 7 along a line.

**Obstacles.**

- Blocked by section 16's (b′), which defines the open sets and the
  `On` predicates; this node must not define them again.
- At `K = 0`, `IsCkOn U 0 f` says nothing about continuity, since (b′)'s
  `PartialsContinuousOn` only constrains partials of order at least
  one. State the theorems at `S K`, as above, or add continuity of `f`
  on `U` as a separate conjunct; do not change (b′)'s predicates.
- The row's prerequisite "section 23's Fréchet row" is not needed:
  everything here is section 5's derivative on `Rⁿ`, and section 23's
  row waits on section 27's normed spaces. The map row is corrected to
  say so. If the owner wants section 24 over normed spaces, this node
  waits instead.
- Scope: the row does not mention the derivative forms of section 16's
  (c) and (d) on an open set; nothing later in this section needs them.
- `ExcludedMiddle` enters through `continuous_partials_deriv` and
  (b′)'s symmetry; the definitions and steps 1–2 need none.
- `*` between types does not parse in `hierarchy_scope` ("Cannot infer
  the implicit parameter Mult"); the scratch file wrote `prod`.

**Split.** (a) steps 1–4, open sets and the chain rule on them, one
batch; (b) steps 5–8, `Cᵏ` and composition, one batch, after (a).

**Checked against.** Lebl, *Basic Analysis II*, version 6.3, pp. 35,
38, 48, 60 (text); Sjamaar, revised 2017 edition, p. 148, Theorem B.2
(text); the statements typechecked at `05b6a89`. On 2026-11-07, Lebl
p. 38 and Sjamaar pp. 147–148 rendered: Lebl's 8.3.7 asks only for
differentiability at `p` and `f(p)`, and Sjamaar's `Cʳ` is for
`r ≥ 1`, smooth `Cʳ` for every `r ≥ 1` (p. 147). Sjamaar's PDF is
<https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf>
(PDF page = printed page + 6); Lebl's PDF page is its printed page.

**Landed (a)** 2026-11-04: `Analysis/OpenSubsets` (`MapsInto`,
`isopenvec_meet`, `isopenvec_preimage`, `hasderivativeat_local`,
`deriv_of_partials_on`, `grad_of_partials_on`, `rpartial_compose_on`),
as stated above. Steps 1–4 held. The derivative is not a
proposition in Quince (no `IsHProp` instance for `HasDerivativeAt`), so
`deriv_of_partials_on` proves the module-hom half directly and takes the
radius from openness inside the remainder's `merely`, one `eps` at a
time. Step 4 runs `g` through `Gradient.as_vec1` and its gradient
(`grad_of_partials_on`, new), then `deriv_compose`, `deriv_partial`
and `rpartial_at`; the column of `Df x` is `dot_fbasis_r`. (b) imports
`Tensor/IteratedPartialsOpen`, so it cannot sit in `Analysis/`; place it
by the layer table.

**Landed (b1)** 2026-11-04, splitting (b) into (b1), steps 5-7 without
products, and (b2), products and steps 8: `Differential/CkOn`
(`IsCkOn`, `IsSmoothOn`, `IsCkMapOn`, `IsSmoothMapOn`, `isckon_zero`,
`issmoothon_isckon`, `partials_of_isckon`, `partials_isckon`,
`isckon_of_partials`, `isckon_const`, `rpartial_coord`, `isckon_coord`,
`isckon_plus`), with `Analysis/ContinuityVec` (`continuous_at_vec_local`,
`continuous_at_vec_const`, `continuous_at_vec_plus`), where (b2)'s
products belong. Step 6's family is `Hierarchy/ListSnoc.snoc_family f
Q`, `f` at the empty word and `Q j v` at `v ++ [j]`, through
`last_split`; the `Q j` come from `IsCkOn U K (D j)`
by `FiniteDecidable.finite_choice` over `Fin n`. `partials_of_isckon`
extracts the first partials `P [j]` with their continuity, which the
sums' induction on `K` feeds back to `isckon_of_partials`. For (b2):
Quince has no lemma that a product of real maps continuous at a point
(`continuous_at_vec` into `R¹`, or a coordinate of a map into `Rᵐ`) is
continuous there, nor that a map with continuous partials on `U` is
continuous on `U` (`deriv_continuous` after `deriv_of_partials_on`
gives the latter). The products' induction needs `isckon_le`
(`C^{K+1}` gives `Cᴷ`, the same family), not yet written.

**Landed (b2)** 2026-11-04, splitting the rest into (b2), products and
`Cᵏ` composition, and (b3), smooth maps: `Differential/CkOn`
(`isckon_le`, `isckmapon_le`, `isckon_sum`, `rpartial_mult`, and under
`ExcludedMiddle` `isckon_continuous`, `isckmapon_continuous`,
`isckon_mult`, `isckon_compose`, `isckmapon_compose`), with
`Analysis/ContinuityVec` (`dot_fin1`, `continuous_at_vec_coord`,
`continuous_at_vec_compose`, `continuous_at_vec_sum`,
`continuous_at_vec_scale`) and `Analysis/OpenSubsets`
(`continuous_of_partials_on`). Step 8 held as written. A real map's
continuity is `continuous_at_vec` into `R¹` (`fun z (_ : Fin 1) => f z`,
convertible to `Gradient.as_vec1 f`). `ExcludedMiddle` enters through
`deriv_of_partials_on`, used for the continuity of a `C^{K+1}` map and
by `rpartial_compose_on`. For (b3): `IsSmoothOn` asks for one family
good for every order, so "`Cᴷ` for every `K`" gives it only by gluing
the families, which are unique on `U` (`iterated_partials_on_unique`)
but given under `merely`, one per `K`; countable choice is not
available. Proposed gluing: under `ExcludedMiddle`, decide `U y`; on
`U` take the value of any family of order `length w` (the type of such
values with a family merely behind them is a proposition by
uniqueness, after lowering both families to the smaller order), off
`U` take `0`. Then smooth maps are closed under sums, products and
composition from (b1)–(b2) at every `K`.

**Landed (b3)** 2026-11-04: `Differential/SmoothOn`
(`isiteratedpartialson_le`, `SmoothValue`, `ishprop_smoothvalue`,
`smooth_value`, and under `ExcludedMiddle` `smooth_family`,
`smooth_family_agree`, `issmoothon_of_isckon`, `issmoothon_iff_isckon`,
`issmoothon_const`, `issmoothon_coord`, `issmoothon_plus`,
`issmoothon_mult`, `issmoothon_compose`, `issmoothmapon_compose`). The
gluing held as proposed; the values need no continuity, only
`IsIteratedPartialsOn` at order `length w`, and the glued family's
partials and their continuity come from a family of order `K` through
`rpartial_local` and `continuous_at_vec_local` on a ball inside `U`.

## Calculus on open subsets of `R`ⁿ (a1)

Continues "Calculus on open subsets of `R`ⁿ". Short section:
Lebl's proof can be followed, and Quince already has its hard direction.

**Statements.** Lebl, version 6.3:

- F1. Definition 8.4.5, p. 48: for `U ⊂ Rⁿ` open, `f : U → Rᵐ` is
  continuously differentiable, `C¹(U)`, "if `f` is differentiable and
  `f′ : U → L(Rⁿ, Rᵐ)` is continuous". The topology on `L(Rⁿ, Rᵐ)` is the
  operator norm's, Definition 8.2.3, p. 21:
  `‖A‖ := sup{‖Ax‖ : x ∈ X with ‖x‖ = 1}`.
- F2. Proposition 8.4.6, p. 48: `f` is continuously differentiable if and
  only if the partials `∂fₖ/∂xⱼ` exist for all `k` and `j` and are
  continuous.
- F3. p. 26, the computation before Proposition 8.2.7: for an `m × n`
  matrix `A`, `‖A‖ ≤ sqrt(Σᵢ Σⱼ aᵢⱼ²)` and
  `Σᵢ Σⱼ aᵢⱼ² = Σⱼ ‖Aeⱼ‖² ≤ n ‖A‖²`. Proposition 8.2.7, p. 26: the
  operator norm and the euclidean metric of `R^{nm}` give the same
  topology on `L(Rⁿ, Rᵐ)`.

**The source's proof.** Lebl's proof of 8.4.6 runs from p. 48 to p. 49.
Its "only if" half reads the partials as the entries of `f′(x)` and takes
their continuity from that of `f′`, which is F3 used without a citation.
Its "if" half is an induction on `n` whose base case is left as Exercise
8.4.9 (p. 50, text). Quince already has both halves with `f′` continuous
row by row (`continuous_at_vec` of each row, a squared dot product), so
what remains is F3: the operator norm against the entries.

**Route.**

1. L1–L2 (F3): `‖A‖² ≤ Σᵢ |Aᵢ|²` by `matrix_apply_bound` and
   `op_norm_least` with `c = sqrt (matrix_bound A)`; and
   `Σᵢ |Aᵢ|² = Σⱼ |A eⱼ|² ≤ n ‖A‖²` by `sum_fin_swap`,
   `matrix_apply_fbasis` and `op_norm_le` at each `eⱼ`.
2. L3, "only if": from `‖D y − D x‖ < δ`, each row has
   `|D y i − D x i|² ≤ matrix_bound (D y − D x) ≤ n ‖D y − D x‖²`, so
   `isckmapon_of_deriv` applies.
3. L3, "if": `deriv_of_isckmapon` (with `K = 0`) gives the derivative
   with continuous rows; for `ε`, take a `δ` for each of the `m` rows at
   `ε² / m` and the least of them; L2 then bounds `‖D y − D x‖²` by
   `ε²`.

**Lemmas in build order.** `IsC1On` is taken (`Complex/CPath`, a
predicate on paths into `C`), so the predicate is `IsContDiffOn`.

L1. The operator norm of a matrix, for the euclidean norms.
L2. `Σᵢ Σⱼ aᵢⱼ² ≤ n ‖A‖²` and `‖A‖² ≤ Σᵢ Σⱼ aᵢⱼ²`, squared forms of
F3. The second is the square of Lebl's bound.
L3. F1–F2: `f` is `C¹` in Lebl's sense on open `U` exactly when it is
`IsCkMapOn U 1`.

```coq
(* in a section over `{Funext}, with #[local] Existing Instance isinnerproduct_dot *)
Definition mat_op_norm {m n : nat} (A : matrix (R := R) m n) : R
  := op_norm (inner_norm dot) (inner_norm dot) (matrix_apply A)
       (IsBoundedLinear0 := isboundedlinear_hom (matrix_apply A)).
Definition IsContDiffOn {n m : nat} (U : fvec (R := R) n -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := merely {D : fvec (R := R) n -> matrix (R := R) m n
      & prod (forall x, U x -> HasDerivativeAt f x (matrix_apply (D x)))
             (forall x, U x -> forall eps : R, 0 < eps
                -> merely {d : R & prod (0 < d) (forall y, U y -> dot (y - x) (y - x) < d
                     -> mat_op_norm (fun i j => D y i j - D x i j) < eps)})}.
Lemma matrix_bound_le_op_norm {m n : nat} (A : matrix (R := R) m n)
  : matrix_bound A ≤ INR n * (mat_op_norm A * mat_op_norm A).
Lemma op_norm_le_matrix_bound {m n : nat} (A : matrix (R := R) m n)
  : mat_op_norm A * mat_op_norm A ≤ matrix_bound A.
Theorem iscontdiffon_iff_isckmapon `{ExcludedMiddle} {n m : nat}
  (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (f : fvec (R := R) n -> fvec (R := R) m)
  : IsContDiffOn U f <-> IsCkMapOn U 1 f.
```

`IsContDiffOn` measures the distance of `y` from `x` squared, as
`continuous_at_vec` does. Tested by hand on L2: the `2 × 2` identity has
`matrix_bound = 2` and operator norm `1` (`2 ≤ 2 · 1`, `1 ≤ 2`); the row
`[1 1]` has `matrix_bound = 2`, operator norm `√2` (`2 ≤ 2 · 2`,
`2 ≤ 2`), so the second inequality is attained.

**Already in Quince.** `Differential/C1On`: `isckmapon_of_deriv` (a
derivative `Dg` with each row `continuous_at_vec` gives `IsCkMapOn U 1`)
and `deriv_of_isckmapon` (`IsCkMapOn U (S K)` gives merely such a `Dg`;
section over `ExcludedMiddle`); `Functional/OperatorNorm`: `op_norm`
(the supremum by `completeness`, no choice), `op_norm_least`,
`op_norm_le`, `op_norm_unit`; `Differential/FDerivEuclid`:
`isboundedlinear_hom`, `dot_norm_square`, `fderiv_iff_deriv`;
`Analysis/VectorBounds`: `matrix_bound` (`Σᵢ dot (A i) (A i)`),
`matrix_apply_bound`, `coord_sq_le`; `LinearAlgebra/Dual`:
`matrix_apply_fbasis`; `Combinatorics/FiniteSum`: `sum_fin_swap`;
`Combinatorics/FiniteDecidable`: `finite_choice`. Quince lacks only
L1–L3.

**Obstacles.** `ExcludedMiddle` enters through `deriv_of_isckmapon`. The
least `δ` over `m` rows needs the `m` witnesses out of `merely`; the goal
is a mere proposition, so `finite_choice` (as in `deriv_of_isckmapon`)
or an induction on `m` suffices. Keep L2 squared: the square roots in
Lebl's form add nothing here. `op_norm`'s instance argument is named
`IsBoundedLinear0`.

**Split.** One session: (a1) itself, L1–L3, one new file (for example
`Differential/ContDiffOn`), locators F1–F3.

**Checked against.** Lebl, *Basic Analysis II*, pp. 21, 26, 48–49 (rendered
pages), p. 50 (page text). Pages are printed pages: Lebl's equal the PDF's,
Sjamaar's (revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF)
are PDF − 10. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Integration on `R`ⁿ (b)

**Statements.** Sjamaar, revised 2017 edition, Theorem B.9, p. 151,
read in the text and the rendered page: for `U`, `V` open in `Rⁿ` and
`p : U → V` bijective with `p` and its inverse continuously
differentiable, `∫_V f(y) dy = ∫_U f(p(x)) |det Dp(x)| dx` for every
integrable `f`. This is the node as the map states it. Sjamaar gives no
proof.

Lebl, *Basic Analysis II*, version 6.3, section 10.7, p. 134, read in
the text and the rendered page: Proposition 10.7.1, `V(A(R)) = |det A|
V(R)` for a rectangle `R` and linear `A`; Theorem 10.7.2, for `U` open,
`S ⊂ U` compact and Jordan measurable, `g : U → Rⁿ` one-to-one and `C¹`
with `J_g` nowhere zero on `S`, and `f` Riemann integrable on `g(S)`:
`∫_S f(g(x)) |J_g(x)| dx = ∫_{g(S)} f(u) du`. Lebl's proof (pp. 135–137)
covers `S` by small rectangles, takes a Lebesgue number, and shows that
`g` maps each small rectangle `R_j` into a rectangle of volume at most
`|J_g(x_j)| V(R_j) (1 + 4√n ε)ⁿ`; on p. 137 it sums these bounds
against an upper sum for `f ≥ 0`, lets `ε` go to `0`, and gets `≥` by
the same bound for `g⁻¹`. Lebl's integral is the Riemann
integral; Quince's is section 13's `λⁿ`.

**Route.** Lebl's estimate, then measure theory in place of Riemann
sums. `g : U → V` with inverse `h`, Jacobians `Dg`, `Dh`.

1. `det (Dg x) * det (Dh (g x)) = 1` on `U`: `deriv_compose` gives the
   derivative of `h ∘ g` at `x` as `Dh (g x) · Dg x`; it is the identity
   by `deriv_unique` against `deriv_linear`; `DetMult.det_mult` and
   `det_identity` finish.
2. Measurability. Open sets are measurable for `measurable_vec`
   (section 13's (a2) proves this on the way to
   `measurable_vec_continuous`; expose it as `measurable_vec_open`).
   `g(E) = V ∩ h⁻¹(E)` is then measurable, `h` being continuous on `V`.
   No image of a set is formed; the statements use `V ⊓ preimage h E`.
3. The cube estimate, Lebl's claim. On a cube `Q` (half-side `r`,
   centre `c`) inside `U`, with `B` the inverse of `Dg c` and every
   entry of `B · Dg y - I` at most `η` in absolute value on `Q`,
   `PartialIncrement.partial_increment` applied to each coordinate of
   `B ∘ g` puts `(B ∘ g)(Q)` inside a cube of half-side `r (1 + η n)`.
   Section 13's `lebesgue_vec_linear_image` (with `B`'s inverse `Dg c`)
   and `lebesgue_vec_box` give
   `λ(g(Q)) ≤ |det Dg c| (1 + η n)ⁿ λ(Q)`. No mean value theorem in
   normed spaces is needed: `partial_increment` is the box form of it.
4. Open sets. Write an open `W ⊆ U` as a countable disjoint union of
   half-open dyadic cubes whose closures lie in `W` (Lebl's covering
   step; under `ExcludedMiddle` decide, per cube, whether its closure
   lies inside). On a compact box inside `W` the entries of `Dg` are
   uniformly continuous, by section 12's `lebesgue_number` on the box
   (`CompactBox.compact_box`) as Lebl uses the Lebesgue covering
   lemma. Fine enough cubes make `η` small; summing step 3 and letting
   `η → 0` gives `λ(g(W)) ≤ ∫_W |det Dg|`.
5. Lower semicontinuous integrands. If `F ≥ 0` has open superlevel sets
   in `U`, then `Σ_{k=1}^{m2^m} 2⁻ᵐ 1{F > k/2ᵐ}` increases to `F`, each
   term an open-set indicator, so step 4 and monotone convergence
   (`Integral.lintegral_sup_seq`) give `∫_V F(h y) dy ≤ ∫_U F |det Dg|`.
6. Equality on open sets. Apply step 5 to the inverse diffeomorphism
   with `F = 1_{g(W)} · |det Dg ∘ h|`, which is lower semicontinuous on
   `V`; step 1 turns the right side into `λ(g(W))`. With step 4 this
   is equality.
7. All measurable sets: `E ↦ λ(g(E ∩ U))` and `E ↦ ∫_{E ∩ U} |det Dg|`
   are measures that agree on the π-system of open subsets of `U`,
   which generates the σ-algebra on `U`; exhaust `U` by open sets whose
   closures are compact inside `U`, which have finite measure under
   both. Section 13's generic `measure_unique_sf` finishes.
8. Functions: simple functions by linearity, then monotone convergence;
   integrable `f` by parts.

**Lemmas in build order.**

```coq
(* proposed: Measure/ChangeOfVariablesDiffeo; with section 13's (a)
   shapes in scope: measurable_vec, lebesgue_vec, lebesgue_vec_linear_image *)
Class IsC1DiffeoOn {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
  (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) := {
  diffeo_open_dom : IsOpenVec U ;
  diffeo_open_cod : IsOpenVec V ;
  diffeo_maps_to : MapsInto U V g ;
  diffeo_maps_from : MapsInto V U h ;
  diffeo_hg : forall x, U x -> h (g x) = x ;
  diffeo_gh : forall y, V y -> g (h y) = y ;
  diffeo_deriv_g : forall x, U x -> HasDerivativeAt g x (matrix_apply (Dg x)) ;
  diffeo_deriv_h : forall y, V y -> HasDerivativeAt h y (matrix_apply (Dh y)) ;
  diffeo_cont_g : forall x, U x -> forall i, continuous_at_vec (fun z => Dg z i) x ;
  diffeo_cont_h : forall y, V y -> forall i, continuous_at_vec (fun z => Dh z i) y }.
Definition cube `{Funext} {n : nat} (c : fvec (R := R) n) (r : R) : fvec (R := R) n -> HProp
  := vec_box (fun i => c i - r) (fun i => c i + r).

(* in a section over `{HasTrChoice 0 nat},
   n, U, V, g, h, Dg, Dh and `{!IsC1DiffeoOn U V g h Dg Dh} *)
Lemma det_jacobian_inverse (x : fvec n) (u : U x) : det (Dg x) * det (Dh (g x)) = 1.
Lemma measurable_vec_open (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
  : measurable_vec n W.
Lemma measurable_diffeo_image (E : fvec (R := R) n -> HProp) (mE : measurable_vec n E)
  : measurable_vec n (V ⊓ preimage h E).
Lemma cube_image_le (c : fvec n) (r : R) (pr : 0 < r) (hQ : subset (cube c r) U)
  (B : matrix (R := R) n n) (inv : matrix_inverse (Dg c) B) (eta : R)
  (hb : forall y, cube c r y -> forall i j,
          Rabs (matrix_mult B (Dg y) i j - identity_matrix n i j) ≤ eta)
  : lebesgue_vec n (V ⊓ preimage h (cube c r))
    ≤ of_real (Rabs (det (Dg c)) * pow (1 + eta * INR n) n) * lebesgue_vec n (cube c r).
Theorem lebesgue_vec_open_le (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
  (hW : subset W U)
  : lebesgue_vec n (V ⊓ preimage h W)
    ≤ lintegral (lebesgue_vec n) (fun x => indicator W x * of_real (Rabs (det (Dg x)))).
Definition IsLowerSemicontinuousOn (F : fvec (R := R) n -> R) : Type
  := forall t : R, IsOpenVec (fun x => U x ⊓ Build_HProp (t < F x)).
Theorem lintegral_lsc_le (F : fvec (R := R) n -> R) (hF0 : forall x, 0 ≤ F x)
  (hF : IsLowerSemicontinuousOn F)
  : lintegral (lebesgue_vec n) (fun y => indicator V y * of_real (F (h y)))
    ≤ lintegral (lebesgue_vec n)
        (fun x => indicator U x * (of_real (F x) * of_real (Rabs (det (Dg x))))).
Theorem lebesgue_vec_diffeo_open (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
  (hW : subset W U)
  : lebesgue_vec n (V ⊓ preimage h W)
    = lintegral (lebesgue_vec n) (fun x => indicator W x * of_real (Rabs (det (Dg x)))).
Theorem lebesgue_vec_diffeo (E : fvec (R := R) n -> HProp) (mE : measurable_vec n E)
  : lebesgue_vec n (V ⊓ preimage h E)
    = lintegral (lebesgue_vec n) (fun x => indicator (U ⊓ E) x * of_real (Rabs (det (Dg x)))).
Theorem lintegral_diffeo (f : fvec (R := R) n -> ennreal) `{!IsMeasurableMap f}
  : lintegral (lebesgue_vec n) (fun y => indicator V y * f y)
    = lintegral (lebesgue_vec n) (fun x => indicator U x * (f (g x) * of_real (Rabs (det (Dg x))))).
Corollary integral_diffeo (f : fvec (R := R) n -> R) `{!IsMeasurableMap f}
  `{!IsIntegrable (lebesgue_vec n) (fun y => rind V y * f y)}
  : IsIntegrable (lebesgue_vec n) (fun x => rind U x * (f (g x) * Rabs (det (Dg x))))
    * (integral (lebesgue_vec n) (fun y => rind V y * f y)
       = integral (lebesgue_vec n) (fun x => rind U x * (f (g x) * Rabs (det (Dg x))))).
```

**Already in Quince.**

- `Analysis/PartialIncrement.partial_increment`: step 3's increment
  bound on a box.
- `Analysis/VecChainRule.deriv_compose`,
  `DirectionalDerivative.deriv_unique`, `FrechetDerivative.deriv_linear`,
  `LinearAlgebra/DetMult.det_mult`, `Determinant.det_identity`: step 1.
- `Topology/CompactBox.vec_box`, `compact_box`.
- `Measure/Integral.lintegral`, `lintegral_mono`, `lintegral_sup_seq`;
  `Measure/SimpleIntegral.indicator`; `Measure/IndicatorReal.rind`;
  `Measure/Integrable.integral`.
- From section 13's (a), not yet landed: `lebesgue_vec_box`,
  `lebesgue_vec_linear_image`, `lebesgue_vec_translate`,
  `measure_unique_sf`. From section 12's compact metric spaces, not yet
  landed: `lebesgue_number`.

**Obstacles.**

- Blocked by section 13's (a1)–(a4), the open-subsets row above and
  section 12's compact metric spaces. The row's "section 23's inverse
  function row" is not needed: the inverse is `C¹` by hypothesis, as in
  Sjamaar's B.9, and the route never inverts a map. Lebl's form (only
  `g` one-to-one with `J_g ≠ 0`) would need it; it is a corollary once
  section 23's row lands. The map row is corrected.
- Choice and classical logic: `lebesgue_vec` carries `ExcludedMiddle`
  and `HasTrChoice 0 nat`; the dyadic decomposition of step 4 decides
  inclusions with `ExcludedMiddle`.
- `ennreal` has no `Lt` instance, so the lower semicontinuous integrand
  is a non-negative real map read through `of_real`.
- Section 13's own obstacles carry over: Borel sets only, and the
  `#[local]` `open_vec` instance of `CompactBox`.
- Universes (`pitfalls.md`): build measurability of `x ↦ |det Dg x|`
  where it is used.

**Split.** (b1) steps 1–3, the Jacobian identity, measurability and the
cube estimate; (b2) steps 4–5, open sets by dyadic cubes and lower
semicontinuous integrands; (b3) steps 6–8, equality, measurable sets
and functions. Each one batch, in that order.

**Checked against.** Sjamaar, revised 2017 edition, p. 151 (text and
rendered page); Lebl, *Basic Analysis II*, version 6.3, pp. 134–137
(text, and the rendered pp. 134–137, the last three on 2026-11-07); the measure-theoretic steps 5–7 are
this hint's route, not taken from a text; the statements typechecked at
`05b6a89`.

**Landed (b1)** 2026-11-04: `Differential/DiffeoCube` (`IsC1DiffeoOn`,
`centred_cube`, `det_jacobian_inverse`,
`measurable_vec_isopen`, `isopenvec_cylinder`,
`isopenvec_diffeo_preimage`, `diffeo_ext`, `measurable_diffeo_ext`,
`measurable_diffeo_image`, `rpartial_linear_compose`, `centred_cube_iff`,
`cube_increment`, `cube_image_le`). Changes from the proposal: the
class's fields are as proposed; the cube is `centred_cube`, since
`cube` is `TypeTheory/CartesianCube`'s; `cube_image_le` takes `0 ≤ r` and
`0 ≤ η` and writes `n` as `of_nat n`. Measurability of
`V ⊓ preimage h E` goes through `h` extended by `0` off `V`
(`diffeo_ext`, by `ExcludedMiddle`), measurable coordinate by coordinate
(`VecSigma.measurable_into_vec`, `measurable_into_generated`), since a
coordinate's preimage of an open set meets `V` in an open set.
`VecGrid.measurable_vec_open` already existed, for the sup metric's open
sets; `measurable_vec_isopen` reads it for `IsOpenVec` through
`EuclideanCompact`. The partials of `B ∘ g` come from the chain rule and
`deriv_partial` (`rpartial_linear_compose`); `partial_increment` is
applied with `identity_matrix n i`, not `fbasis n i`, which is not
convertible to it. For (b2): `centred_cube` and `cube_image_le` are in the
section over `IsC1DiffeoOn`, and the bound's right side is
`of_real (|det Dg c| * pow (1 + η n) n) * lebesgue_vec n (centred_cube c r)`;
`LinearAlgebra/DetMap.prod_fin_scale` pulls the factor out of the
product.

**S24-1 fixed** 2026-11-04: `Differential/C1On` connects the two forms
of "C¹ on an open set". `isckmapon_of_deriv` turns a derivative with
continuous rows into `IsCkMapOn U 1 g`; `deriv_of_isckmapon`, under
`ExcludedMiddle`, gives such a `Dg` merely from `IsCkMapOn U (S K) g`.
For (b2), (b3) and the manifold rows: a diffeomorphism shown C¹ by
CkOn's closure lemmas meets the class through
`isc1diffeoon_of_isckmapon`, and `isc1diffeoon_isckmapon` goes back.

**S24-2 and S24-3 fixed** 2026-11-04, no statement changed: CkOn's
products and composition (`rpartial_mult`, `isckon_continuous`,
`isckon_mult`, `isckon_compose`, `isckmapon_compose`) are in
`Differential/CkOnCompose`. `DiffeoCube` is three files: the class,
`det_jacobian_inverse` and the identity example in
`Differential/C1Diffeo`; `diffeo_ext` and `measurable_diffeo_image` in
`Differential/DiffeoMeasurable`; the cube estimate stays in
`DiffeoCube`. `measurable_vec_isopen` is in `Measure/VecGrid` (with `n`
implicit) and `isopenvec_cylinder` in `Topology/EuclideanCompact`. Outside
the section, `measurable_diffeo_image` takes `U V g h Dg Dh` explicitly.

**Landed (b2a)** 2026-11-04, splitting (b2) into (b2a) the grid and the
bound on one cell, (b2b) open sets, (b2c) lower semicontinuous
integrands. The route changed: one grid level at a time, no dyadic
nesting and no Lebesgue number. `Differential/DiffeoGrid`: cells
`grid_cell m k` (half-open, `Measure/HalfOpenBox`, side
`grid_mesh m = / INR (S m)`, corner `INR (k i) * grid_mesh m - INR m`,
`k : Fin n -> nat`), `cell_index m y` (by `floor_nat`),
`grid_cell_index` (needs every `y i ≥ - INR m`), `grid_cell_unique`,
`grid_cube` (the closed cube, measure `lebesgue_grid_cell`),
`jacobian_inverse` (`matrix_inverse (Dg x) (Dh (g x))`),
`grid_good g Dg Dh W η ε m k` (a Type, a product of three conditions;
`g Dg Dh` explicit even inside a section over the class),
`grid_good_det`, `grid_cell_image_le`; `Differential/DiffeoGood`:
`grid_good_eventually` (for `0 < η`, `0 < ε`), with
`continuous_at_vec_coord_lt`, `dot_lt_of_coord_le`; `Rabs_sum_fin_le`
is in `Analysis/AbsoluteSeries` since 2026-11-05.
`Analysis/ContinuityDet.continuous_at_vec_det`.

For (b2b), as planned: index the cells by `j : nat` through
`VecGrid.vec_index n j`; `vec_index` is onto but not one-to-one when
`n = 0`, so keep the cell of `j` only when `j` is the code
`(vec_index_onto n (vec_index n j)).1`, which makes the kept cells
disjoint. Let `G_m` be the union of the kept good cells. Then
`λ(g(G_m)) ≤ Σ_j λ(g(P_j))` (`MeasureLimits.emeasure_countable_subadditive`)
`≤ K Σ_j b_j λ(P_j)` with `K = (1 + η n)ⁿ (1 + ε)`, and each partial sum
`Σ_{j<N} b_j λ(P_j)` is `∫ Σ_{j<N} b_j 1_{P_j}`
(`WithDensity.lintegral_sum_range`, `Integral.lintegral_indicator`)
`≤ ∫ 1_W |det Dg|` by `lintegral_mono`, at most one term being nonzero at
a point. `lintegral_mono` needs no measurability, so `|det Dg|` need not
be shown measurable. With `H_m = W ⊓ ⋂_{m' ≥ m} G_{m'}`, increasing to
`W` by `grid_good_eventually`, continuity from below gives
`λ(g(W)) ≤ K ∫ 1_W |det Dg|` for all `η, ε > 0`; then let `K → 1`
(an `ennreal` lemma: `a ≤ of_real t * b` for every `t > 1` gives `a ≤ b`).

**Landed (b2b)** 2026-11-04 as planned above: `Differential/DiffeoCells`
(`cell_code`, `good_cell g Dg Dh W η ε m j`, `measurable_good_cell`,
`good_cell_unique`, `cell_weight`, `cell_step`, `good_cell_image_le`,
`sum_cell_step_le`, `good_union_image_le`) and `Differential/DiffeoOpen`
(`pow_one_plus_le`, `ennreal_le_of_factor`, `good_from`,
`open_image_le_factor`, and `lebesgue_vec_open_le`:
`lebesgue_vec n (V ⊓ preimage h W) ≤ lintegral (lebesgue_vec n)
(fun y => indicator W y * of_real (Rabs (det (Dg y))))` for `IsOpenVec W`
and `subset W U`, under `HasTrChoice 0 nat`). Outside their sections
the lemmas take `U V g h Dg Dh` explicitly, `good_cell` only `g Dg Dh`.
For (b2c): the integrand is `indicator W y * of_real |det Dg y|`, not a
product with `indicator U`; step 5's sum
`Σ_{k=1}^{m2^m} 2⁻ᵐ 1{F > k/2ᵐ}` is a finite sum of such open-set
indicators, so `WithDensity.lintegral_sum_range` and
`Integral.lintegral_sup_seq` apply once each term is measurable
(`VecGrid.measurable_vec_isopen`).

**Landed (b2c)** 2026-11-04: `Measure/DyadicSteps` (`level_step t a`,
`1` when `t < a`; `dyadic_step m a = Σ_{k<4ᵐ} 2⁻ᵐ level_step ((k+1)2⁻ᵐ) a`,
with `dyadic_step_le`, `dyadic_step_mono`, `dyadic_step_approx` and
`le_sup_dyadic_step`: `of_real a ≤ sup_seq (of_real ∘ dyadic_step · a)`);
`Differential/DetMeasurable` (`isopenvec_det_gt`, `measurable_det_on`:
`fun x => indicator W x * of_real (Rabs (det (Dg x)))` is measurable for
open `W ⊆ U`); `Differential/DiffeoLsc` (`step_set F t := U ⊓ level_gt F t`,
`left_step`, `right_step`, `lsc_step_le`, and `lintegral_lsc_le`:
`lintegral λ (fun y => indicator V y * of_real (F (h y))) ≤ lintegral λ
(fun x => indicator U x * of_real (F x * Rabs (det (Dg x))))` for
`F ≥ 0` with every `step_set F t` open). Outside their sections the
lemmas take `U V g h Dg Dh` explicitly. The cap `4ᵐ` replaces the
hint's `m2ᵐ` so that the levels of stage `m` are the odd-numbered
levels of stage `m + 1` (`nat_double`). For (b3) step 6, no instance
`IsC1DiffeoOn V U h g Dh Dg` exists yet: build it from the fields of
`IsC1DiffeoOn` before applying `lintegral_lsc_le` to the inverse, and
show `y ↦ 1_{g(W)} |det Dg (h y)|` has open superlevel sets in `V`.

**Landed (b3a)** 2026-11-05, splitting (b3) into (b3a) step 6, (b3b)
step 7 and (b3c) step 8: `Differential/DiffeoOpenEq`
(`isc1diffeoon_inverse U V g h Dg Dh : IsC1DiffeoOn V U h g Dh Dg`, a
definition, not an instance; `image_density W y := rind (V ⊓ preimage h W) y
* Rabs (det (Dg (h y)))`, `isopenvec_image_density`, and
`lebesgue_vec_diffeo_open`: `lebesgue_vec n (V ⊓ preimage h W) =
lintegral (lebesgue_vec n) (fun x => indicator W x * of_real (Rabs (det (Dg x))))`
for `IsOpenVec W` and `subset W U`). To apply a lemma to the inverse,
`pose proof (isc1diffeoon_inverse U V g h Dg Dh)` and pass `V U h g Dh Dg`.
For (b3b): both sides are measures in `W` on the measurable sets
(`measurable_diffeo_image`; `measurable_det_on` for `W = U` gives the
density), equal on open subsets of `U`; check what section 13's
`measure_unique_sf` asks (a π-system, its generated σ-algebra, a
finite-measure exhaustion) before planning.

**Landed (b3b)** 2026-11-05: `Measure/VecOpenSigma` (`isopenvec_box_compl`,
`generated_isopenvec_box`, `generated_isopenvec`: every measurable set
lies in `measurable_generated IsOpenVec`, through closed boxes; the route
through Borel cylinders hit a universe inconsistency in the π-λ step),
`DetMeasurable` gained `isopenvec_det_lt` and `measurable_det_real_on`,
and `Differential/DiffeoMeasurableEq` (`image_measure V h`,
`det_measure U Dg := with_density λ (1_U |det Dg|)`, their `IsMeasure`
instances, `image_measure_open`, the exhaustion
`exhaust U Dg k = U ⊓ {|det Dg| < k} ⊓ ball 0 k` with `exhaust_finite`,
and `lebesgue_vec_diffeo`: `lebesgue_vec n (V ⊓ preimage h E) =
lintegral λ (fun x => indicator E x * of_real |det (Dg x)|)` for
measurable `E ⊆ U`). Step 7's compact-closure exhaustion was replaced
by the bounded-density one, and `restrict_unique` on each `K_k` with
continuity from below replaced `measure_unique_sf`, whose cover must
reach all of `R`ⁿ. For (b3c): state the simple-function step from
`lebesgue_vec_diffeo`; inside a proof, compare the two measures only as
`lebesgue_vec_diffeo` does (see docs/process/pitfalls.md, Universes,
2026-11-05).

**Landed (b3c)** 2026-11-05: `Differential/DiffeoIntegral`
(`pushforward_det_measure`: `λ` on `V`, as `with_density λ (rind V)`,
pushed forward along `diffeo_ext V h` is `det_measure U Dg` on the
measurable sets; `lintegral_det_measure`; `lintegral_diffeo_compose`:
`∫ 1_V φ(h y) = ∫ 1_U φ |det Dg|`; `lintegral_diffeo`:
`∫ 1_V f = ∫ 1_U (f ∘ g) |det Dg|` for measurable `f` into `[0, ∞]`;
`lintegral_diffeo_real`, `integral_diffeo` with `rind`,
`measurable_diffeo_integrand`, `lintegral_diffeo_abs`,
`integrable_diffeo` and `integrable_of_diffeo`). The route replaced
step 8's simple functions: Measure/ChangeOfVariables'
`lintegral_pushforward`, MeasureAgree's `lintegral_agree` and
WithDensity's `lintegral_with_density`, with `φ = f ∘ diffeo_ext U g`
(the inverse's extension, through `isc1diffeoon_inverse`). Outside the
section the lemmas take `U V g h Dg Dh` explicitly. Universes: pass
`pushforward_det_measure` to `lintegral_agree` as
`fun E mE => pushforward_det_measure E (measurable_vec_change n E mE)`,
and every `IsMeasurableMap` on `fvec n` the same way; the
`det_measure` step must be a lemma of its own
(`lintegral_det_measure`). The manifold rows that need (b3c) use
`integral_diffeo` for a chart change.

## Differential forms on `R`ⁿ

**Statements.** Sjamaar, revised 2017 edition, chapters 2, 3 and 7,
read in the text; the rendered p. 41:

- Proposition 2.1, p. 19 (graded commutativity): `αβ = (-1)^{kl} βα`
  for a `k`-form `α` and an `l`-form `β`.
- Proposition 2.5, p. 21: `d` is linear and `d(αβ) = (dα)β + (-1)ᵏ α dβ`.
- Proposition 2.6, p. 22: `d(dα) = 0`.
- Proposition 3.10, p. 40: pullback along a smooth `φ : U → V` is linear,
  multiplicative, `φ*(αβ) = φ*(α) φ*(β)`, and natural,
  `φ*(ψ*(α)) = (ψ ∘ φ)*(α)`.
- Theorem 3.11, p. 41: `φ*(dα) = d φ*(α)`.
- Definition 7.16, p. 99: a `k`-form on `M` is a choice, at each point,
  of an alternating `k`-multilinear map on the tangent space; with
  Theorem 7.14, p. 97, this agrees with chapter 2's forms `Σ f_I dx_I`.

Sjamaar's chapter 2 defines forms on `Rⁿ` as formal sums over
increasing multi-indices. The row asks for fields of alternating maps,
which is chapter 7's definition, used here on `Rⁿ`. Spivak's chapter 4
was not read (closed).

**Route.**

1. Forms: `form n k := fvec n -> (Fin k -> fvec n) -> R`, with
   `IsFormOn U w` asking `IsMultilinear` and `IsAlternating` at points
   of `U`, and `IsFormPartialsOn U K w P` asking (b′)'s two predicates
   of the coefficient map `y ↦ w y v` with family `P · · v`, for every
   `v`. One family serves all `v`, so `P u y` is again a map on
   `Fin k -> fvec n`.
2. The wedge, by the alternation over all of `S_{k+l}` with the
   normalisation `1 / (k! l!)`, which agrees with Sjamaar's Exercise
   7.7 (iv), p. 100 (Spivak not read): `fsum` over `Fin (l + k) <~> Fin (l + k)`
   of `sign_ring s` times the two factors read through `equiv_fin_add`.
   Multilinearity in each slot comes from the factors'. The value is
   antisymmetric for any factors (reindex the sum by `s ∘ swap a b`,
   `sign_ring_compose`), hence alternating over `R`, where `2x = 0`
   forces `x = 0`.
3. Graded commutativity: reindexing by the block exchange gives the
   identity with no sign (`wedge_alt_swap`); the sign `(-1)^{kl}` is the
   sign of the block exchange against the order-preserving
   `transport Fin (nat_add_comm k l)`. Associativity by Spivak's
   argument: the inner alternation is absorbed into the outer sum,
   a sum over `S_{k+l}` of a function invariant up to sign.
4. `d` from first partials `D j` of the coefficient maps, by the
   coordinate-free formula
   `dw x (v₀, …, v_k) = Σᵢ (-1)ⁱ Σⱼ (vᵢ)ⱼ D j x (v₀, …, v̂ᵢ, …, v_k)`,
   with `fin_skip k i` listing the indices other than `i` in order. It
   is the directional derivative along `vᵢ` with `vᵢ` left out. This
   avoids the wedge in the definition; `ext_deriv_wedge_dx` proves it
   equal to Sjamaar's `Σⱼ dxⱼ ∧ ∂ⱼ w`.
5. `ext_deriv_partials`: the partials of `dw` along a word `u` are `d`
   of the family `j ↦ P (u ++ [j])` (linearity of `d` in `D`), so `dw`
   has (b′)-partials of one order fewer.
6. `d ∘ d = 0`: by step 5 the second derivative is the double sum over
   `i < i'` and `j, j'` of `P [j; j']` against two slots; exchanging
   `i` with `i'` changes the sign, and (b′)'s `partials_swap_on`
   exchanges `j` and `j'`. The terms cancel in pairs.
7. Pullback along `φ` with Jacobian `J`: `(φ*w) x v = w (φ x) (J x · v)`.
   Multiplicativity is definitional up to `fsum_ext`; naturality is
   `matrix_mult` against `matrix_apply` (`Algebra/MatrixRing`).
8. `φ* ∘ d = d ∘ φ*` (Sjamaar's 3.11): the partial of `φ*w` along `j`
   has two parts, the chain rule through `w`'s coefficients and the
   derivative of `J` in each slot. In `d(φ*w)` the second part is a sum
   over pairs of slots of second partials of `φ`, symmetric by (b′), so
   it cancels as in step 6; the first part is `φ*(dw)` by
   multilinearity.

**Lemmas in build order.**

```coq
(* proposed: Differential/Forms *)
Definition form (n k : nat) : Type := fvec (R := R) n -> (Fin k -> fvec (R := R) n) -> R.
Definition IsFormOn {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k) : Type
  := forall x, U x
     -> prod (IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (w x)) (IsAlternating (w x)).
Definition IsFormPartialsOn {n k : nat} (U : fvec (R := R) n -> HProp) (K : nat) (w : form n k)
  (P : list (Fin n) -> form n k) : Type
  := forall v, prod (IsIteratedPartialsOn U K (fun y => w y v) (fun u y => P u y v))
                    (PartialsContinuousOn U K (fun u y => P u y v)).

Fixpoint fin_skip (k : nat) : Fin k.+1 -> Fin k -> Fin k.+1
  := match k return Fin k.+1 -> Fin k -> Fin k.+1 with
     | O => fun _ j => Empty_rec j
     | S k' => fun i j => match i with
         | inr _ => inl j
         | inl i' => match j with
                     | inl j' => inl (fin_skip k' i' j')
                     | inr _ => inr tt
                     end
         end
     end.
Fixpoint fin_insert {V : Type} (k : nat) : Fin k.+1 -> V -> (Fin k -> V) -> Fin k.+1 -> V
  := match k return Fin k.+1 -> V -> (Fin k -> V) -> Fin k.+1 -> V with
     | O => fun _ e _ _ => e
     | S k' => fun i e t => match i with
         | inr _ => fun j => match j with inl j' => t j' | inr _ => e end
         | inl i' => fun j => match j with
                              | inl j' => fin_insert k' i' e (fun m => t (inl m)) j'
                              | inr _ => t (inr tt)
                              end
         end
     end.
Definition fin_sign {k : nat} (i : Fin k) : R := pow (- (1 : R)) (fin_to_nat i).

(* in a section over `{Funext} *)
Definition wedge_alt {V : Type} {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
  (v : Fin (l + k)%nat -> V) : R
  := / (Rfact k * Rfact l)
     * fsum (fun s : Fin (l + k)%nat <~> Fin (l + k)%nat =>
         sign_ring s * (a (fun i => v (s (equiv_fin_add l k (inr i))))
                        * b (fun j => v (s (equiv_fin_add l k (inl j)))))).
Definition wedge {n k l : nat} (a : form n k) (b : form n l) : form n (l + k)%nat
  := fun x => wedge_alt (a x) (b x).
Global Instance ismultilinear_wedge_alt {n k l : nat}
  (a : (Fin k -> fvec (R := R) n) -> R) (b : (Fin l -> fvec (R := R) n) -> R)
  `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) a}
  `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) b}
  : IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (wedge_alt a b).
Global Instance isalternating_wedge_alt {n k l : nat}
  (a : (Fin k -> fvec (R := R) n) -> R) (b : (Fin l -> fvec (R := R) n) -> R)
  : IsAlternating (wedge_alt a b).
Definition fin_add_swap (k l : nat) (i : Fin (k + l)%nat) : Fin (l + k)%nat
  := equiv_fin_add l k (equiv_sum_symm _ _ ((equiv_fin_add k l)^-1 i)).
Lemma wedge_alt_swap {V : Type} {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
  (v : Fin (l + k)%nat -> V)
  : wedge_alt b a (fun i => v (fin_add_swap k l i)) = wedge_alt a b v.
Theorem wedge_alt_comm {V : Type} {k l : nat} (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
  (v : Fin (l + k)%nat -> V)
  : wedge_alt b a (fun i => v (transport Fin (nat_add_comm k l) i))
    = pow (- (1 : R)) (k * l)%nat * wedge_alt a b v.
Theorem wedge_alt_assoc {V : Type} {k l m : nat} (a : (Fin k -> V) -> R)
  (b : (Fin l -> V) -> R) (c : (Fin m -> V) -> R) (v : Fin (m + (l + k))%nat -> V)
  : wedge_alt a (wedge_alt b c) (fun i => v (transport Fin (nat_add_assoc m l k)^ i))
    = wedge_alt (wedge_alt a b) c v.

Definition ext_deriv {n k : nat} (D : Fin n -> form n k) : form n k.+1
  := fun x v => sum_fin k.+1 (fun i => fin_sign i
       * sum_fin n (fun j => v i j * D j x (fun q => v (fin_skip k i q)))).
Lemma ext_deriv_zero_form {n : nat} (D : Fin n -> form n 0) (x : fvec (R := R) n)
  (v : Fin 1 -> fvec (R := R) n)
  : ext_deriv D x v = sum_fin n (fun j => v fin_zero j * D j x (fun i => Empty_rec i)).
Definition dx {n : nat} (j : Fin n) : form n 1 := fun _ v => v fin_zero j.
Theorem ext_deriv_wedge_dx {n k : nat} (D : Fin n -> form n k) (x : fvec (R := R) n)
  (v : Fin k.+1 -> fvec (R := R) n)
  : ext_deriv D x v
    = sum_fin n (fun j => wedge (dx j) (D j) x (fun i => v (transport Fin (nat_add_comm k 1) i))).
Lemma ext_deriv_partials {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (K : nat) (w : form n k) (P : list (Fin n) -> form n k) (hP : IsFormPartialsOn U (S K) w P)
  : IsFormPartialsOn U K (ext_deriv (fun j => P (j :: nil)))
      (fun u => ext_deriv (fun j => P (u ++ j :: nil))).
Lemma ext_deriv_alternating {n k : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (w : form n k) (hw : IsFormOn U w) (P : list (Fin n) -> form n k)
  (hP : IsFormPartialsOn U 1 w P) (x : fvec (R := R) n) (u : U x)
  : IsAlternating (ext_deriv (fun j => P (j :: nil)) x).

(* from here, `{ExcludedMiddle} on each declaration that uses it *)
Theorem ext_deriv_ext_deriv {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (w : form n k) (P : list (Fin n) -> form n k) (hP : IsFormPartialsOn U 2 w P)
  (y : fvec n) (u : U y)
  : ext_deriv (fun l => ext_deriv (fun j => P (l :: j :: nil))) y = fun _ => 0.

Definition pullback {n m k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
  (J : fvec (R := R) n -> matrix (R := R) m n) (w : form m k) : form n k
  := fun x v => w (phi x) (fun i => matrix_apply (J x) (v i)).
Theorem pullback_wedge {n m k l : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
  (J : fvec (R := R) n -> matrix (R := R) m n) (a : form m k) (b : form m l)
  : pullback phi J (wedge a b) = wedge (pullback phi J a) (pullback phi J b).
Theorem pullback_compose {n m p k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
  (J : fvec (R := R) n -> matrix (R := R) m n) (psi : fvec (R := R) m -> fvec (R := R) p)
  (L : fvec (R := R) m -> matrix (R := R) p m) (w : form p k)
  : pullback phi J (pullback psi L w)
    = pullback (fun x => psi (phi x)) (fun x => matrix_mult (L (phi x)) (J x)) w.
(* phi C² on U with partials Pphi; w C¹ on V; Q any first partials of the pullback *)
Theorem pullback_ext_deriv {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (phi : fvec (R := R) n -> fvec (R := R) m) (hphi : forall x, U x -> V (phi x))
  (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R)
  (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                          (PartialsContinuousOn U 2 (Pphi i)))
  (w : form m k) (Pw : list (Fin m) -> form m k) (hw : IsFormOn V w)
  (hPw : IsFormPartialsOn V 1 w Pw)
  (Q : Fin n -> form n k)
  (hQ : forall y, U y -> forall v j,
          rpartial (fun z => pullback phi (fun x i j => Pphi i (j :: nil) x) w z v) y j (Q j y v))
  (y : fvec n) (u : U y)
  : ext_deriv Q y
    = pullback phi (fun x i j => Pphi i (j :: nil) x) (ext_deriv (fun j => Pw (j :: nil))) y.
```

**Already in Quince.**

- `Tensor/Multilinear`: `IsMultilinear`, `multilinear_zero`, over `Hierarchy/Update`'s `update`;
  `Tensor/Alternating`: `IsAlternating`, `alternating_swap`,
  `alternating_perm`; `Tensor/AlternatingDet.alternating_det` (a top
  form at a point is `det` times its value at the basis: Sjamaar's
  Theorem 3.14, the pullback of the volume form).
- `LinearAlgebra/PermSum.sign_ring`, `sign_ring_compose`,
  `sign_ring_swap`; `Combinatorics/FiniteSum.fsum`, `fsum_ext`,
  `FiniteSumTypes.fsum_equiv` (the reindexing in steps 2–3, as `det`'s
  proofs use it); `Combinatorics/FinArith.equiv_fin_add`.
- `Analysis/TaylorPoly.Rfact`.
- `Hierarchy/FinSnoc.fin_snoc` and `multilinear_expand`, if a batch
  wants the `dx_I` basis.
- (b′)'s `partials_swap_on`, for steps 6 and 8.

**Obstacles.**

- Blocked by the open-subsets row and section 16's (b′).
- The row says "needs the row above", which is the change of variables;
  forms do not need it. They need the open-subsets row. Section 16's
  exterior algebra is not used by this route, which works with
  alternating maps only; its `ExteriorPower` could later identify
  `Λᵏ` with alternating maps. The map row is corrected.
- Index arithmetic: `l + k` and `k.+1` are different `nat` terms, so the
  Leibniz rule `d(a ∧ b) = da ∧ b + (-1)ᵏ a ∧ db` needs `transport Fin`
  along `nat_add_succ_r`. It is not in the row and is left out above.
  Numerals: `- 1` against `R` reads as a number since defect S1-5 was
  fixed (2026-10-21); the scratch file met it as a `trunc_index`.
- `ExcludedMiddle` enters only through (b′)'s symmetry (steps 6 and 8).
- The wedge of a form whose two factors are not multilinear is still
  alternating (step 2), so `isalternating_wedge_alt` needs no hypothesis.

**Split.** (a) steps 1–3, forms and the wedge, in `Tensor/` or
`Differential/`; (b) steps 4–6, `d` and `d ∘ d = 0`; (c) steps 7–8,
pullback. Three batches, (b) and (c) after (a).

**Landed (a1)** 2026-11-05: `Tensor/Wedge`, `BlockSign`, `WedgeComm`
and `Differential/Forms`.
The row is split into (a1), (a2) associativity, (b) `d` and (c)
pullback. Departures from the route above:

- Alternation needs no multilinearity: `wedge_alt_perm` reindexes the
  sum by `t ↦ s ∘ t` (`equiv_perm_op_l`), so `v ∘ swap x y = v` gives
  `W = -W`.
- `wedge_alt_swap` reindexes by conjugation with `fin_add_swap`
  (`equiv_conj`); `sign_ring_conj` takes a path `m = n` to compare
  signs on `Fin m` and `Fin n`.
- The sign `(-1)^{kl}` is counted directly: `fin_add_block k l`, the
  block exchange read back through `transport Fin (nat_add_comm k l)`,
  has as inversions exactly the `k l` pairs across the blocks
  (`block_row_l`, `block_row_r`, by `fin_to_nat` of `equiv_fin_add`).
- `ismultilinear_wedge_alt` asks only `Plus V` and `Scalar R V`.
- Sjamaar's Exercise 7.7 (p. 100, rendered), `µ₁ ⋯ µₖ = k! Alt(µ₁ ⊗ ⋯ ⊗ µₖ)`,
  is the source cited for the normalisation `1 / (k! l!)`.

For (a2): Spivak's argument needs the extension of a permutation of
`Fin (m + l)` to `Fin (m + l + k)` fixing the low block, with the same
sign, and the count of permutations, `FiniteClosure.fcard_aut`
(`fcard (X <~> X) = factorial (fcard X)`), to absorb the inner sum.

**Landed (a2)** 2026-11-05: `Tensor/PermExtend`, `WedgeAssoc`, and
`Differential/Forms.wedge_assoc`. Both bracketings are first written as
`1/(k! l! m!)` times one signed sum over all permutations
(`assoc_term_r`, `assoc_term_l`); the statement is the one proposed
above. `ring_paths` fails on the regroupings because the factors carry
`nat_add l k` and `l + k` in hidden `Fin` indices; the file states each
regrouping once with variables (`mult_regroup_r`) and applies it with
`exact`.

**Landed (b)** 2026-11-05: `Differential/ExtDeriv`, `FormPartials` and
`Tensor/WedgeLinear`. Departures from steps 4–6 above:

- `ext_deriv D` is defined as Sjamaar's `Σⱼ dxⱼ ∧ D j` (p. 20), read
  through `transport Fin (nat_add_comm k 1)`, not by the coordinate-free
  formula, so `fin_skip`, `fin_insert` and `fin_sign` are not needed.
  `dw` is a form by `isformon_wedge` and sums (`isformon_ext_deriv`).
- `ext_deriv_alternating` became `isformon_partials`: the partials of a
  form on open `U` are multilinear and alternating, by uniqueness of
  partials of maps equal on `U` (`rpartial_unique_on`).
- `d ∘ d = 0` needs no pairing of slots: by `wedge_alt_sum_r`,
  `wedge_alt_transport_r` and `wedge_alt_assoc` the double derivative
  is `Σ_{l,j} (dx_l ∧ dx_j) ∧ P [l, j]`, and `wedge_alt_comm` with
  `partials_swap_on` makes the sum its own negative.
  `ext_deriv_ext_deriv_on` states it for any family of partials of `dw`.

For (c): `pullback` reads the vectors through the Jacobian; step 8 can
reuse `ext_deriv_at`, `rpartial_ext_deriv` and the sum lemmas of
`FormPartials`.

**Landed (c1)** 2026-11-05: `Differential/Pullback`. The row (c) is
split into (c1), step 7 with `φ*(dyᵢ) = dφᵢ` (Sjamaar's definition of
the pullback, p. 39), and (c2), step 8. `pullback_wedge` holds by
`reflexivity`; `pullback_compose` is `matrix_apply_mult`;
`pullback_dx_on` takes any family of partials of the `0`-form `φᵢ` and
`J`'s rows as `φ`'s partials, through `rpartial_unique_on`.

For (c2): the coefficient `z ↦ w (φ z) (J z · v)` varies in both the
point and the vectors. One route expands `w (φ z)` by
`MultilinearExpand.multilinear_expand` into coefficients `w y (e_I)`
times products of entries of `J z · vₐ`, then takes partials with
`OpenSubsets.rpartial_compose_on` (under `ExcludedMiddle`, asking
continuous partials of `φ` and of the coefficients) and the product
rule. The terms with second partials of `φ` cancel in `d` by
`partials_swap_on`, as in `ext_deriv_ext_deriv`.

**Landed (c2)** 2026-11-05: `Differential/PullbackExtDeriv`, over the
general lemmas of `Differential/FormSums`. The route
in the note above: `rpartial_pullback` takes any partial of `φ* w` along
`j` and equates it with `Σₗ ∂ⱼφₗ · φ*(∂ₗ w) + Σₐ w (φ y) (update (J v) a
(H_j vₐ))`, through `multilinear_expand`, a product rule over `Fin k`
(`derivable_pt_lim_prod_fin`) and `rpartial_compose_on`. Under `d` the
first sum is `φ*(dw)` by `wedge_alt_combine`; the second vanishes
(`ext_deriv_hess`) because, for each place `a`, its alternation is of a
map fixed by the transposition of the `dx` place with place `a`
(`partials_swap_on`), and `alt_sum_swap_zero` makes such an alternation
its own negative. No pairing of `fin_skip` indices was needed. The `fsum`
over `R` in `MultilinearExpand` carries a different commutative-monoid
proof from the local hint's; the file's `fsum_instance` tactic equates
the two by `path_ishprop`.

**Checked against.** Sjamaar, revised 2017 edition, pp. 19, 21, 22,
40, 41, 97, 99 (text; p. 41 rendered); the coordinate-free formula for
`d` in step 4 is standard and was not read in a source here; Spivak not
read; the statements typechecked at `05b6a89`.

## Stokes's theorem for chains

**Statements.** Sjamaar, revised 2017 edition, chapter 5, read in the
text and the rendered p. 70:

- Section 5.1, p. 63: the integral of a `k`-form `α` over a `k`-cube
  `c` (a smooth map on a block) is the iterated integral of `h`, where
  `c*(α) = h dt₁ ⋯ dt_k`.
- Section 5.1, p. 65: a `k`-cube is a smooth map on `[0,1]ᵏ`; a
  `k`-chain is a formal linear combination of `k`-cubes, and integrates
  linearly.
- Section 5.2, pp. 66–67: the faces `c_{i,ρ}` insert `ρ ∈ {0, 1}` in the
  `i`-th slot; `∂c = Σᵢ Σ_ρ (-1)^{i+ρ} c_{i,ρ}`, places counted from
  `1`, extended linearly to chains with real coefficients. Proposition 5.4, p. 67: `∂∂c = 0`.
- Theorem 5.11, p. 70: for a `(k-1)`-form `α` on open `U ⊆ Rⁿ` and a
  `k`-chain `c` in `U`, `∫_c dα = ∫_{∂c} α`. The proof pulls back to
  `[0,1]ᵏ` (Theorem 3.11), writes `c*(α) = Σᵢ gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k`,
  and integrates `∂gᵢ/∂tᵢ` first.
- Exercise 5.6, p. 72: Green's formula and Gauss's formula as cases.

Hulak, Ramos and de Queiroz, "Stokes' Theorem for Smooth Singular Cubes
in Lean 4" (arXiv 2605.01028v1, 1 May 2026), section 2, read in the
LaTeX source: a smooth singular cube is a map smooth on all of
`R^{n+1}`, integrated over `[0,1]^{n+1}`; faces by
`faceInclusion i ε`; the pullback through the derivative; the face
matching identity; and `singularStokes`:
`∫_σ dω = Σᵢ (-1)ⁱ (∫_{face_i(1)} ω - ∫_{face_i(0)} ω)` with indices
from `0`. The paper takes global smoothness as a hypothesis on purpose.

**Route.**

1. Index maps: `fin_skip` and `fin_insert` from the forms row;
   `vec_insert` is `fin_insert` at `R`. Prove `vec_insert_skip` and
   `vec_insert_at` by induction on `k`.
2. A cube is a map `fvec k -> fvec n` with its Jacobian `J` passed
   beside it; its integral is `λᵏ` over `[0,1]ᵏ` of the pullback
   evaluated on the standard basis (`fbasis`). Faces compose with
   `vec_insert`, and their Jacobians drop a column (`face_jacobian`).
3. The box case (`c` the identity). `dw` on the basis is
   `Σᵢ (-1)ⁱ ∂ᵢ gᵢ` with `gᵢ(t) = w t (e without i)`, by the formula of
   `ext_deriv`. Bring coordinate `i` last with section 13's
   `lebesgue_vec_permute`, take the last coordinate inside with
   `integral_box_continuous_S`, and apply `FTC.FTC_Riemann` there.
   This is the literature file's proof idea: no change of variables.
4. Face matching: `pullback_face`, the chain rule for `c ∘ vec_insert`,
   whose Jacobian is `J` with column `i` removed.
5. The singular case: `pullback_ext_deriv` (forms row) turns
   `∫_c dw` into the box integral of `d(c*w)`; step 3 and step 4 finish.
6. Chains as lists of real coefficients and cubes; `∫` is linear by
   `integral` linearity.
7. Green on the unit square: step 3 at `k = 1` for `w = f dx + g dy`.
   The divergence theorem on a box is step 3 at `k = n - 1` for the
   `(n-1)`-form `Σᵢ (-1)ⁱ Fᵢ dx₁ ⋯ d̂xᵢ ⋯ dx_n`.

**Lemmas in build order.**

```coq
(* proposed: Differential/Cubes, with the forms row's definitions and
   section 13's lebesgue_vec, measurable_vec in scope *)
Definition vec_insert (k : nat) : Fin k.+1 -> R -> fvec (R := R) k -> fvec (R := R) k.+1
  := fin_insert k.
Definition face {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n) (i : Fin k.+1) (e : R)
  : fvec (R := R) k -> fvec (R := R) n
  := fun t => c (vec_insert k i e t).
Definition face_jacobian {n k : nat} (J : fvec (R := R) k.+1 -> matrix (R := R) n k.+1)
  (i : Fin k.+1) (e : R) : fvec (R := R) k -> matrix (R := R) n k
  := fun t r q => J (vec_insert k i e t) r (fin_skip k i q).

(* in a section over `{HasTrChoice 0 nat} *)
Definition unit_cube (k : nat) : fvec (R := R) k -> HProp := vec_box (fun _ => 0) (fun _ => 1).
Definition cube_integral {n k : nat} (c : fvec (R := R) k -> fvec (R := R) n)
  (J : fvec (R := R) k -> matrix (R := R) n k) (w : form n k) : R
  := integral (lebesgue_vec k)
       (fun t => rind (unit_cube k) t * pullback c J w t (fun i => fbasis k i)).
Lemma vec_insert_skip (k : nat) (i : Fin k.+1) (e : R) (t : fvec (R := R) k) (q : Fin k)
  : vec_insert k i e t (fin_skip k i q) = t q.
Lemma vec_insert_at (k : nat) (i : Fin k.+1) (e : R) (t : fvec (R := R) k)
  : vec_insert k i e t i = e.
Theorem stokes_unit_cube {k : nat} (w : form k.+1 k) (P : list (Fin k.+1) -> form k.+1 k)
  (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
  : cube_integral (fun t => t) (fun _ => identity_matrix k.+1) (ext_deriv (fun j => P (j :: nil)))
    = sum_fin k.+1 (fun i => fin_sign i
        * (cube_integral (face (fun t => t) i 1) (face_jacobian (fun _ => identity_matrix k.+1) i 1) w
           - cube_integral (face (fun t => t) i 0) (face_jacobian (fun _ => identity_matrix k.+1) i 0) w)).
Lemma pullback_face {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n)
  (J : fvec (R := R) k.+1 -> matrix (R := R) n k.+1) (w : form n k) (i : Fin k.+1) (e : R)
  (t : fvec (R := R) k)
  : pullback (face c i e) (face_jacobian J i e) w t (fun q => fbasis k q)
    = pullback c J w (vec_insert k i e t) (fun q => fbasis k.+1 (fin_skip k i q)).
Theorem stokes_cube {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n)
  (Pc : Fin n -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
  (hPc : forall r, prod (IsIteratedPartialsOn (fun _ => Build_HProp Unit) 2 (fun t => c t r) (Pc r))
                        (PartialsContinuousOn (fun _ => Build_HProp Unit) 2 (Pc r)))
  (w : form n k) (hw : IsFormOn (fun _ => Build_HProp Unit) w) (P : list (Fin n) -> form n k)
  (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
  : let J := fun t r q => Pc r (q :: nil) t in
    cube_integral c J (ext_deriv (fun j => P (j :: nil)))
    = sum_fin k.+1 (fun i => fin_sign i
        * (cube_integral (face c i 1) (face_jacobian J i 1) w
           - cube_integral (face c i 0) (face_jacobian J i 0) w)).
Definition chain (n k : nat) : Type
  := list (R * {c : fvec (R := R) k -> fvec (R := R) n & fvec (R := R) k -> matrix (R := R) n k}).
Definition chain_integral {n k : nat} (s : chain n k) (w : form n k) : R
  := fold_right (fun a acc => fst a * cube_integral (snd a).1 (snd a).2 w + acc) 0 s.
Corollary green_unit_square (f g : fvec (R := R) 2 -> R)
  (Pf Pg : list (Fin 2) -> fvec (R := R) 2 -> R)
  (hf : prod (IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 f Pf)
             (PartialsContinuousOn (fun _ => Build_HProp Unit) 1 Pf))
  (hg : prod (IsIteratedPartialsOn (fun _ => Build_HProp Unit) 1 g Pg)
             (PartialsContinuousOn (fun _ => Build_HProp Unit) 1 Pg))
  : integral (lebesgue_vec 2)
      (fun t => rind (unit_cube 2) t * (Pg (inl (inr tt) :: nil) t - Pf (inr tt :: nil) t))
    = integral lebesgue (fun s => rind (fun s => Build_HProp (prod (0 ≤ s) (s ≤ 1))) s
        * ((g (vec_insert 1 (inl (inr tt)) 1 (fun _ => s)) - g (vec_insert 1 (inl (inr tt)) 0 (fun _ => s)))
           - (f (vec_insert 1 (inr tt) 1 (fun _ => s)) - f (vec_insert 1 (inr tt) 0 (fun _ => s))))).
```

**Already in Quince.**

- `Analysis/FTC.FTC_Riemann`; `Measure/LebesgueRiemann.lebesgue_riemann_closed`
  and `LebesgueContinuous.lebesgue_riemann_continuous` (section 13's
  (a2) uses them for `integral_box_continuous_S`).
- `Topology/CompactBox.vec_box`; `Measure/IndicatorReal.rind`;
  `Measure/LebesgueBorel.lebesgue`.
- From section 13's (a), not yet landed: `lebesgue_vec`,
  `integral_box_continuous_S`, `lebesgue_vec_permute`.
- The forms row's `ext_deriv`, `pullback`, `pullback_ext_deriv`.

**Obstacles.**

- Blocked by the forms row and section 13's (a1)–(a3); (a4), the linear
  change of variables, is not needed.
- The scratch file takes `c` `C²` and `w` `C¹` on all of `Rⁿ`, as the
  Lean paper does. Forms on an open `U` with cubes whose image lies in
  `U` need `c` on an open set around `[0,1]ᵏ`; state the general case
  after the global one, with `MapsInto` from the open-subsets row.
- In `green_unit_square`, `Fin 2` is `(Fin 0 + Unit) + Unit`:
  `inl (inr tt)` is coordinate `0` (`x`) and `inr tt` coordinate `1`
  (`y`), so `vec_insert 1 (inl (inr tt)) 1` is the point `(1, s)`.
- Integrability: `integral` is total, so each equation needs the
  integrands integrable; on `[0,1]ᵏ` continuity and boundedness give it
  (section 13's `integrable_box_continuous`).
- Section 13's choice and `ExcludedMiddle` hypotheses carry over.

**Split.** (a) steps 1–3, the box case with Green and the divergence
theorem on boxes; (b) steps 4–6, singular cubes and chains. Two
batches. On 2026-11-05 the map split (a) again: (a1), the formula of
step 3 for `d w` on the basis, landed first; (a2) is the rest of (a).

**Landed (a1), 2026-11-05.** `Tensor/WedgeOneLast` expands along
transpositions with the last place; `Tensor/WedgeOne` has `fskip k i :
Fin k -> Fin k.+1`, the order-preserving map missing `i`, defined by
recursion on `k` (`fskip_last`; no `fin_to_nat` lemma yet), in place of
the proposed `fin_skip`/`vec_insert` pair, and `wedge_alt_one`:
`wedge_alt a b (v ∘ transport Fin (nat_add_comm k 1)) = Σᵢ (-1)^i
a(vᵢ) b(v ∘ fskip k i)` for `b` multilinear and alternating, `i`
counted by `fin_to_nat`. `Differential/ExtDerivExpand` has
`ext_deriv_expand` (any family `v`) and `ext_deriv_basis`:
`ext_deriv D x (fbasis k.+1) = Σᵢ (-1)^i D i x (fbasis ∘ fskip k i)`
for `D j` forms on `U` and `x ∈ U`. So step 3's `gᵢ` is
`t ↦ w t (fbasis ∘ fskip k i)`, and `D i` its partial along `i`.
(a2) still needs `vec_insert` (insert a coordinate at place `i`, the
map whose image is the face), with `vec_insert k i e t (fskip k i q) =
t q` and `vec_insert k i e t i = e`, and the face integrals; the
`(-1)^i` there is `pow (-1) (fin_to_nat i)`, as in `ext_deriv_basis`.

**Landed (a2), 2026-11-05.** `Differential/VecInsert` has `fpick k i`,
the permutation of `Fin k.+1` sending `i` last and `fskip k i q` to
`inl q` (`fpick_equiv`, inverse `funpick`), and `vec_insert k i s t :=
vec_snoc (t, s) ∘ fpick k i`, with `vec_insert_at`, `vec_insert_skip`,
`vec_insert_shift` (a step along `eᵢ` moves the inserted coordinate)
and `fskip_cases` (every place is `i` or `fskip k i q`).
`Differential/StokesBox` has `unit_cube n` (`vec_box` from `0` to
`1`), `integral_unit_cube_partial` (`h` continuous for the sup metric
and `rpartial g y i (h y)` at every `y`), `stokes_unit_cube` (`w` a form
on all of `R^(k+1)` with `IsFormPartialsOn _ 1 w P`; face terms are one
integral of the difference, so no integrability of `w` itself is
needed), `divergence_unit_cube`, `green_unit_square` and
`derivable_pt_lim_unshift`. `Topology/SupContinuous` has
`iscontinuous_of_continuous_at_vec`, the bridge from
`continuous_at_vec` (dot product) to `IsContinuous` for `open_metric
sup_dist` (Measure/BoxContinuous's `open_vec`). Measure/IntegralLinear
now holds `integrable_sum_fin` and `integral_sum_fin`, moved down from
Probability/FiniteLebesgue so that Differential can use them. For (b):
step 4's `pullback_face` and the `cube_integral` above are still to
write, with `vec_insert` in place of `fin_insert`; a cube's integral
is `integral_unit_cube_partial`'s left side with the pullback on
`fbasis`, so step 5 reduces to `stokes_unit_cube` for `c*w`, whose
partials need `c` of class `C²`.

**Landed (b), 2026-11-05.** `Differential/StokesCube` has `face`,
`face_jacobian` and `cube_integral` as proposed above (with
`vec_insert`, `fskip`), `pullback_face`, `continuous_vec_insert`,
`iscontinuous_form_coeff` (a form with continuous partials has
continuous coefficients, through `Topology/SupContinuous`'s
`iscontinuous_of_partials`), `integral_face_minus` and `stokes_cube`,
whose hypotheses are those of `pullback_ext_deriv_on` on the whole
space: `Pc` with `hPc` of order `2`, and `Pw` with `hPw` (until (c1),
also `P` with `IsFormPartialsOn _ 1 (pullback c J w) P`). `Differential/StokesChain`
has `singular_cube` (a map with its Jacobian), `cube_chain` (a list
of weighted cubes), `chain_integral`, `cube_boundary` (`fin_list` of the faces at
`1` with sign `(-1)^i`, then those at `0` with `-(-1)^i`),
`chain_boundary`, `IsStokesCube` (the data of `stokes_cube` for one
cube, the Jacobian equal to the one read from `Pc`) and `stokes_chain`
under `for_all IsStokesCube`.

**Landed, (c1).** `Differential/PullbackPartials` builds the partials
of `φ* w` on open `U`, `V` (`pullback_partials`,
`isformpartialson_pullback`): existence from
`PullbackExtDeriv.rpartial_pullback_at` (split out of
`rpartial_pullback`'s proof, which now follows by uniqueness), and
continuity from `continuous_at_form_apply` (expand `θ (f z) (X z)` over
the basis on a ball inside `U`, then `ContinuityVec`'s sum, scale,
compose and `continuous_at_vec_of_coords`, and `ContinuityDet`'s
`continuous_at_vec_prod_fin`). `stokes_cube` and `IsStokesCube` no
longer take `P`. The route through `VecChainRule.deriv_compose` was not
needed.

**Landed, (c2).** `Differential/StokesBoxOn`: `cube_clamp`, the
coordinatewise clamp onto `[0,1]ⁿ`, is continuous, lands in the cube
and is the identity there, so a map continuous at each point of the
cube agrees there with the everywhere continuous `f ∘ cube_clamp`
(`iscontinuous_clamp`, `rind_unit_cube_clamp`); with it
`integral_unit_cube_partial_on` (`FTC_Riemann` needs the derivative
only on `[0, 1]`) and `stokes_unit_cube_on`. `Differential/StokesCubeOn`:
`stokes_cube_on` and `stokes_chain_on`, each cube with its own open
`W` (`IsStokesCubeOn`).

**Checked against.** Sjamaar, revised 2017 edition, pp. 63, 66–67, 70,
72 (text; p. 70 rendered; pp. 63, 65–67 and 70–72 rendered in the
citation sweep, 2026-11-07); arXiv 2605.01028v1, section 2 (LaTeX
source); Spivak not read; the statements typechecked at `05b6a89`.

## Stokes's theorem for chains (b1)

Continues "Stokes's theorem for chains"; (a2) there has
`divergence_unit_cube` and `green_unit_square`.

**Statements.** Sjamaar, revised 2017 edition, Exercise 5.6, p. 72: all
functions, vector fields and chains are smooth and defined in an open
`U ⊆ Rⁿ`.

- F1. (ii) Green's formula: `∫_c (∂g/∂x − ∂f/∂y) dx dy = ∫_∂c (f dx + g dy)`
  for any functions `f`, `g` and any 2-chain `c`, with `n = 2`.
- F2. (iii) Gauss' formula: `∫_c div(F) dx₁ dx₂ ⋯ dxₙ = ∫_∂c F · ∗dx`
  for any vector field `F` and any `n`-chain `c`.
- F3. The notation, section 2.5: `∗dxᵢ = (−1)^{i+1} dx₁ ⋯ dx̂ᵢ ⋯ dxₙ`
  for `1 ≤ i ≤ n` (p. 25); `F · ∗dx = Σᵢ Fᵢ ∗dxᵢ` and
  `d(F · ∗dx) = (Σᵢ ∂Fᵢ/∂xᵢ) dx₁ dx₂ ⋯ dxₙ` (p. 26);
  `div(F) = Σᵢ ∂Fᵢ/∂xᵢ`, so `d ∗α = div(F) dx₁ ⋯ dxₙ` (p. 27).

Places count from `0` here, so `∗dx_l` carries `(−1)^l`, which is
Sjamaar's `(−1)^{i+1}` with `i = l + 1`. Green is Gauss at `n = 2` with
`F = (g, −f)`, since `∗dx₁ = dy` and `∗dx₂ = −dx` (F3).

**Route.**

1. Define `∗dx_l` (L1) as `(−1)^l det` of the vectors' coordinates other
   than `l`, read through `fskip`; the flux form (L2); and the top form
   `h dx₁ ⋯ dxₙ` (L3) as `h x · det v`.
2. L4–L8: these are forms, `∗dx_l (e ∘ fskip i) = (−1)^i [l = i]`, and
   the flux form has the partials family `flux_partials PF` when each
   `F_l` has `PF l`.
3. L9 (F3, p. 26): both sides are alternating multilinear in `v`, so
   `alternating_det` reduces them to the basis `e`. There
   `ext_deriv_basis` gives `Σᵢ (−1)ⁱ (flux PF [i]) (e ∘ fskip i)`, and L5
   leaves `Σᵢ PF i [i]`; the right side at `e` is `h x · det e = h x`.
4. L13 (F2): `stokes_chain_on` with `w = flux_form F`, `Pw =
   flux_partials PF`, then L9 under `path_forall` rewrites the left side.
5. L12, L14 (F1): L12 writes `f dx + g dy` as the flux form of
   `(g, −f)`; L10–L11 give `−f` its partials; L13 at `k = 1`, then
   `Pg [x] + (−Pf [y]) = Pg [x] − Pf [y]` under `vol_form`.

**Lemmas in build order.**

L1–L3. `∗dx_l`, `F · ∗dx` and `h dx₁ ⋯ dxₙ`.
L4. `∗dx_l` is a form on any `U`.
L5. `∗dx_l (e_{fskip i 0}, …) = (−1)ⁱ δ_{li}`.
L6. `F · ∗dx` is a form.
L7–L8. Its partials family, and `IsFormPartialsOn` for it.
L9. `d(F · ∗dx) = (Σᵢ ∂ᵢFᵢ) dx₁ ⋯ dxₙ`, pointwise, for any family `PF`.
L10–L11. Partials of `−f`.
L12. `f dx + g dy = F · ∗dx` for `F = (g, −f)`.
L13. Gauss's formula for a chain (F2).
L14. Green's formula for a chain (F1).

```coq
(* in a section over `{Funext} *)
Definition star_dx (k : nat) (l : Fin k.+1) : form k.+1 k
  := fun _ u => pow (- 1) (fin_to_nat l) * det (fun q r => u q (fskip k l r)).
Definition flux_form {k : nat} (F : Fin k.+1 -> fvec (R := R) k.+1 -> R) : form k.+1 k
  := fun x u => sum_fin k.+1 (fun l => F l x * star_dx k l x u).
Definition vol_form {n : nat} (h : fvec (R := R) n -> R) : form n n
  := fun x v => h x * det v.
Lemma isformon_star_dx (k : nat) (l : Fin k.+1) (U : fvec (R := R) k.+1 -> HProp)
  : IsFormOn U (star_dx k l).
Lemma star_dx_basis (k : nat) (l i : Fin k.+1) (x : fvec (R := R) k.+1)
  : star_dx k l x (fun q => fbasis k.+1 (fskip k i q))
    = pow (- 1) (fin_to_nat i) * kronecker k.+1 l i.
Lemma isformon_flux_form {k : nat} (U : fvec (R := R) k.+1 -> HProp)
  (F : Fin k.+1 -> fvec (R := R) k.+1 -> R) : IsFormOn U (flux_form F).
Definition flux_partials {k : nat} (PF : Fin k.+1 -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
  : list (Fin k.+1) -> form k.+1 k
  := fun w => flux_form (fun l => PF l w).
Lemma isformpartialson_flux_form {k : nat} (U : fvec (R := R) k.+1 -> HProp) (K : nat)
  (F : Fin k.+1 -> fvec (R := R) k.+1 -> R)
  (PF : Fin k.+1 -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
  (hF : forall l, prod (IsIteratedPartialsOn U K (F l) (PF l)) (PartialsContinuousOn U K (PF l)))
  : IsFormPartialsOn U K (flux_form F) (flux_partials PF).
Theorem ext_deriv_flux_form {k : nat}
  (PF : Fin k.+1 -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
  (x : fvec (R := R) k.+1) (v : Fin k.+1 -> fvec (R := R) k.+1)
  : ext_deriv (fun j => flux_partials PF [j]) x v
    = vol_form (fun y => sum_fin k.+1 (fun i => PF i [i] y)) x v.
Lemma isiteratedpartialson_neg {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hf : IsIteratedPartialsOn U K f P)
  : IsIteratedPartialsOn U K (fun y => - f y) (fun w y => - P w y).
Lemma partialscontinuouson_neg {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : PartialsContinuousOn U K P)
  : PartialsContinuousOn U K (fun w y => - P w y).
Lemma green_flux (f g : fvec (R := R) 2 -> R)
  : (fun x u => f x * dx (n := 2) (inl (inr tt)) x u + g x * dx (n := 2) (inr tt) x u)
    = flux_form (k := 1) (fun l x => match l with inl _ => g x | inr _ => - f x end).

(* in a section over `{HasTrChoice 0 nat} *)
Theorem gauss_chain {k : nat} (U : fvec (R := R) k.+1 -> HProp) (oU : IsOpenVec U)
  (F : Fin k.+1 -> fvec (R := R) k.+1 -> R)
  (PF : Fin k.+1 -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
  (hF : forall l, prod (IsIteratedPartialsOn U 1 (F l) (PF l)) (PartialsContinuousOn U 1 (PF l)))
  (s : cube_chain k.+1 k.+1) (hs : for_all (fun a => IsStokesCubeOn U (snd a)) s)
  : chain_integral s (vol_form (fun y => sum_fin k.+1 (fun i => PF i [i] y)))
    = chain_integral (chain_boundary s) (flux_form F).
Theorem green_chain (U : fvec (R := R) 2 -> HProp) (oU : IsOpenVec U)
  (f g : fvec (R := R) 2 -> R) (Pf Pg : list (Fin 2) -> fvec (R := R) 2 -> R)
  (hf : prod (IsIteratedPartialsOn U 1 f Pf) (PartialsContinuousOn U 1 Pf))
  (hg : prod (IsIteratedPartialsOn U 1 g Pg) (PartialsContinuousOn U 1 Pg))
  (s : cube_chain 2 2) (hs : for_all (fun a => IsStokesCubeOn U (snd a)) s)
  : chain_integral s (vol_form (fun y => Pg [inl (inr tt)] y - Pf [inr tt] y))
    = chain_integral (chain_boundary s)
        (fun x u => f x * dx (n := 2) (inl (inr tt)) x u + g x * dx (n := 2) (inr tt) x u).
```

In `Fin 2`, `inl (inr tt)` is place `0` (`x`) and `inr tt` place `1`
(`y`), as in `green_unit_square`. Tested: a script in exact rational
arithmetic evaluated `ext_deriv_expand`'s formula for `d(F · ∗dx)`, with
random integers for the partials `∂ⱼF_l` at a point and for `v`, for
`n = 1, …, 4`, five cases each, against `(Σᵢ ∂ᵢFᵢ) det v`, and checked
L5's values; all agreed. The script models `fskip` as the
order-preserving map that skips place `l`, places from `0`. By hand at
`k = 1`: `∗dx` at place `0` is `u ↦ u_y` and at place `1` is
`u ↦ −u_x`, so the flux form of `(g, −f)` is `g dy + f dx` (L12).

**Already in Quince.** `Differential/StokesCubeOn`: `stokes_chain_on`
(any `w` with `IsFormOn U w` and `IsFormPartialsOn U 1 w Pw`, any chain
whose cubes satisfy `IsStokesCubeOn U`; left side
`chain_integral s (ext_deriv (fun l => Pw [l]))`), `IsStokesCubeOn`;
`Differential/StokesChain`: `singular_cube`, `cube_chain`,
`chain_integral`, `chain_boundary`; `Differential/ExtDerivExpand`:
`ext_deriv_expand`, `ext_deriv_basis`; `Tensor/AlternatingDet`:
`alternating_det` (`f v = scalar (det v) (f e)`); `Tensor/Alternating`:
`ismultilinear_det`, `isalternating_det`; `LinearAlgebra/Determinant`:
`det`, `det_identity`, `det_zero_row`; `Tensor/WedgeOne`: `fskip`;
`Differential/VecInsert`: `fskip_neq`, `fskip_cases`, `fpick_skip`;
`Differential/Forms`: `form`, `IsFormOn`, `IsFormPartialsOn`, `dx`;
`Differential/ExtDeriv`: `ext_deriv`, `isformon_ext_deriv`;
`Tensor/IteratedPartialsOpen`: `IsIteratedPartialsOn`,
`PartialsContinuousOn`; `Analysis/LineDerivative`:
`derivable_pt_lim_sum_fin`; `Differential/FormPartials`:
`continuous_at_vec_fsum` (for L8). Quince lacks the Hodge-type forms
(L1–L3), every lemma about them, and linearity lemmas for
`IsIteratedPartialsOn` (L10–L11; `isckon_plus` is at the `IsCkOn` level).

**Obstacles.** No classical step beyond `stokes_chain_on`'s hypotheses
(`Univalence`, `ExcludedMiddle`, `HasTrChoice 0 nat`, for the integral).
For L5, the case `l = i` is `det_identity` after
`kronecker (fskip i q) (fskip i r) = kronecker q r` (`fskip` is
injective); for `l ≠ i`, the row `q` with `fskip i q = l`
(`fskip_cases`) is zero, so `det_zero_row`. `dx` on `Fin 2` literals
needs `(n := 2)`. Pitfalls: "Scopes and numerals" in `notations.md`
(`- 1` against `R`).

**Split.**

- (b1)(x1): L1–L9, the forms and `d(F · ∗dx)`; locators F3 (pp. 25–27).
- (b1)(x2): L10–L14, Gauss and Green for chains; locators F1–F2 (p. 72).

**Checked against.** Sjamaar, *Manifolds and Differential Forms*, pp. 25–27,
72 (rendered pages). Pages are printed pages: Lebl's equal the PDF's,
Sjamaar's (revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF)
are PDF − 10. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The Poincaré lemma on star-shaped open sets

**Statements.** Sjamaar, revised 2017 edition, chapter 10, read in the
text and the rendered p. 131:

- Lemma 10.7 (cylinder formula), p. 128: `ι₁*(α) - ι₀*(α) = κ(dα) + dκ(α)`
  for forms on `M × [0, 1]`, where `κ` integrates the `dt` part over
  `[0, 1]` (defined on the same page).
- Theorem 10.8 (homotopy formula), p. 129:
  `φ₁*(α) - φ₀*(α) = κφ*(dα) + dκφ*(α)` for a homotopy `φ`.
- Theorem 10.17 (Poincaré lemma), p. 131: on a contractible manifold
  every closed form of degree `k ≥ 1` is exact, with `β = κφ*(α)` for a
  contraction `φ`.
- Exercise 10.3, p. 136: a set star-shaped about `x₀` is contractible
  onto `x₀`.

**Route.** For an open `U` star-shaped about `x₀`, the contraction
`φ(x, t) = x₀ + t (x - x₀)` makes `κφ*` the classical operator
`(Kw)(x)(v) = ∫₀¹ tᵏ w(x₀ + t (x - x₀))(x - x₀, v₁, …, v_k) dt` on a
`(k+1)`-form `w`, with `x - x₀` in the first slot (`fprepend`, at
`fin_zero`, to match `ext_deriv`'s ordering).

1. Define `K` as a relation through section 5's `is_integral`
   (`IsHomotopyOp`), so that no integrability proof is carried, and
   construct it with `IntegralContinuous.continuity_implies_RiemannInt`:
   the integrand is continuous in `t`, since `w` is `C¹` on `U` and the
   segment stays in `U`.
2. Differentiate under the integral sign
   (`ParamDerivative.param_derivative`): the `j`-th partial of `Kw` at
   `x` is the integral of `tᵏ (t ∂ⱼw(γ t)(x - x₀, v) + w(γ t)(eⱼ, v))`,
   the second term from multilinearity in the first slot.
3. The homotopy formula `d(Kw) + K(dw) = w` on `U`: expand both sides
   with step 2 and `ext_deriv`'s formula; the integrand of the sum is
   `d/dt (t^{k+1} w(γ t)(v))`, and section 5's FTC gives `w(x)(v)`.
4. A closed `w` (`dw = 0` on `U`) has `K(dw) = 0`, so `d(Kw) = w`.

**Lemmas in build order.**

```coq
(* proposed: Differential/Poincare, with the forms row's definitions in scope *)
Definition IsStarShaped {n : nat} (U : fvec (R := R) n -> HProp) (x0 : fvec (R := R) n) : Type
  := prod (U x0) (forall x, U x -> forall t : R, 0 ≤ t -> t ≤ 1 -> U (x0 + scalar t (x - x0))).
(* landed in Differential/VecPrepend through VecInsert's fpick; there is no fin_insert *)
Definition fprepend {V : Type} {k : nat} (a : V) (v : Fin k -> V) : Fin k.+1 -> V
  := fun i => match fpick k fin_zero i with inl q => v q | inr _ => a end.
Definition IsHomotopyOp {n k : nat} (U : fvec (R := R) n -> HProp) (x0 : fvec (R := R) n)
  (w : form n k.+1) (Kw : form n k) : Type
  := forall x, U x -> forall v,
     is_integral (fun t => pow t k * w (x0 + scalar t (x - x0)) (fprepend (x - x0) v)) 0 1 (Kw x v).

(* in a section over `{Funext} *)
Lemma homotopy_op_exists {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
  (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
  : {Kw : form n k & IsHomotopyOp U x0 w Kw}.
Lemma homotopy_op_partials {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
  (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
  (Kw : form n k) (hK : IsHomotopyOp U x0 w Kw) (Q : Fin n -> form n k)
  (hQ : forall x, U x -> forall v j,
          is_integral (fun t => pow t k
              * (t * P (j :: nil) (x0 + scalar t (x - x0)) (fprepend (x - x0) v)
                 + w (x0 + scalar t (x - x0)) (fprepend (fbasis n j) v)))
            0 1 (Q j x v))
  : forall x, U x -> forall v j, rpartial (fun y => Kw y v) x j (Q j x v).
Theorem homotopy_formula {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
  (hw : IsFormOn U w) (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
  (Kw : form n k) (Q : Fin n -> form n k)
  (hQ : forall x, U x -> forall v j, rpartial (fun y => Kw y v) x j (Q j x v))
  (hK : IsHomotopyOp U x0 w Kw)
  (Kdw : form n k.+1) (hKd : IsHomotopyOp U x0 (ext_deriv (fun j => P (j :: nil))) Kdw)
  : forall x, U x -> forall v, ext_deriv Q x v + Kdw x v = w x v.
Theorem poincare_lemma {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
  (hw : IsFormOn U w) (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
  (closed : forall x, U x -> ext_deriv (fun j => P (j :: nil)) x = fun _ => 0)
  : {eta : form n k & {Q : Fin n -> form n k
      & prod (forall x, U x -> forall v j, rpartial (fun y => eta y v) x j (Q j x v))
             (forall x, U x -> ext_deriv Q x = w x)}}.
```

**Already in Quince.**

- `Analysis/Integral.is_integral`, `RiemannInt`, `is_integral_unique`;
  `IntegralContinuous.continuity_implies_RiemannInt`.
- `Analysis/ParamDerivative.param_derivative` and
  `ParamContinuity.param_continuity`: step 2 and the continuity of
  `Kw`'s partials.
- `Analysis/FTC.FTC_Riemann`, `Analysis/LineDerivative.line_deriv`
  (derivative along `t ↦ x + t h`): step 3.
- The forms row's `ext_deriv`, `fin_insert`, `IsFormPartialsOn`.

**Obstacles.**

- The forms row is present (2026-11-05).
- Smoothness: the statements are at `C¹`, which is what `d(Kw) = w`
  needs. That `K` keeps `w` smooth needs `param_derivative` at every
  order, by induction on the word; it is the de Rham row's concern, not
  this one's.
- `param_derivative` takes the parameter in one real variable; step 2
  applies it to `s ↦ Kw (x + s eⱼ) v`, with the joint continuity of the
  integrand from `w`'s continuous partials.
- `ExcludedMiddle` through `param_derivative` and the integral rows.
- Prerequisite: section 5's parametric integrals is a real dependency
  (step 2); the map row adds it.

**Split.** Split on 2026-11-05. (a), steps 1–2, landed:
`Analysis/RadialIntegral` (`IsStarShaped`, `radial_point`,
`radial_partial`), `Analysis/IntegralRel` (the integral as a relation:
`is_integral_ext_on`, `is_integral_plus`, `is_integral_scal`,
`is_integral_sum_fin`, `integral_choice`), `Analysis/JointContinuityVec`
(`cont2_compose_vec`), `Differential/VecPrepend` (`fprepend_zero`,
`fprepend_skip`, `multilinear_fprepend`) and `Differential/HomotopyOp`
(`IsHomotopyOp`,
`homotopy_op_exists`, `homotopy_op_partials_exist`,
`homotopy_op_partials`, whose statement takes the partial's value
through `is_integral` at one `x`, `v`, `j`). `IsStarShaped` uses
`radial_point x0 x t = x0 + scalar t (x - x0)`. (b), steps 3–4, landed
the same day: `Differential/PrependAlternating` (the sign `(-1)^i` of
moving `vᵢ` first, `alternating_prepend_skip`, from `WedgeOne.tlw_skip`
applied twice; `sum_fin_first` and `fprepend_skip_skip` for `dw`
at `fprepend (x - x0) v`), `Differential/HomotopyOpForm` (the partials
of `K w` are forms, by `integral_isform`, and any `Q` giving them has
the integrals as values) and `Differential/Poincare`
(`homotopy_formula` and `poincare_lemma` as stated above, the
statements with `P [j]` for `P (j :: nil)` and `radial_point`). The
integrand of `K (dw)` is integrable by `radial_integrable` with
`ExtDeriv.continuous_at_vec_ext_deriv`; the derivative along the ray
is `radial_power_deriv`, by `grad_of_partials_on` and `line_deriv`.

**Checked against.** Sjamaar, revised 2017 edition, pp. 128, 129, 131,
136 (text; p. 131 rendered); the radial form of `K` is the standard
specialisation of Sjamaar's `κφ*` to a star-shaped set, worked out
here; Spivak not read; the statements typechecked at `05b6a89`.

## Smooth manifolds

**Statements.** Michor, *Topics in Differential Geometry* (AMS Graduate
Studies in Mathematics 93, 2008), read in the author's PDF on his web
page (text):

- 1.1, p. 1: a manifold is a separable metrizable space locally
  homeomorphic to `Rⁿ`; charts `(U, u)` with `u : U → u(U) ⊆ Rⁿ` a
  homeomorphism onto an open set; an atlas is a family of charts
  covering `M`; it is `Cᵏ` when the chart changings `u_α ∘ u_β⁻¹` are.
- 1.3–1.4, pp. 3–4: smooth maps and functions through charts.
- 1.5, p. 4 (Theorem): every manifold has smooth partitions of unity
  subordinate to any open cover: `φ_α ≥ 0`, `supp φ_α ⊆ U_α`, the
  supports locally finite, `Σ φ_α = 1`. The proof goes through the
  Lindelöf property.
- 1.8, p. 6: the tangent space at `x` as derivations at `x` of germs of
  smooth functions.
- 3.1–3.4, pp. 21–22: vector fields as smooth sections (3.1), as
  derivations (3.3), and the Lie bracket (3.4).

Immler and Zhan, *Smooth Manifolds* (Archive of Formal Proofs, October
2018), theory sources read on the AFP site: `Chart` (a chart is a
homeomorphism between open sets), `Differentiable_Manifold` (locale
`c_manifold`: charts pairwise `k`-smooth compatible; `atlas`),
`Tangent_Space` (`tangent_space p` is the derivations at `p` of the
smooth functions, `is_derivation`), `Partition_Of_Unity`
(`partitions_of_unityE`, the statement above with values in `[0, 1]`).

Lee, *Introduction to Smooth Manifolds*, was not read (closed).

**Route.**

1. A chart is unbundled data `(Uc, φ, ψ, Vc)` with `IsChart`: `Uc` open
   in `M`, `Vc` open in `Rⁿ` (`IsOpenVec`), `φ` and `ψ` inverse between
   them, and the homeomorphism stated through open sets on both sides,
   so that `fvec n` needs no `Open` instance.
2. An atlas over an index type `I`: `IsSmoothAtlas`, charts covering
   `M`, transitions `φⱼ ∘ ψᵢ` smooth (`IsSmoothMapOn`, open-subsets
   row) on `Vcᵢ ∩ ψᵢ⁻¹(Ucⱼ)`, which is open by the chart axioms.
   `M` carries `IsTopology`, `IsHausdorff` (`Topology/FilterLimit`)
   and a countable base (`IsSecondCountable`, proposed, over
   `Topology/Base.IsBase`).
3. Smooth functions: `f ∘ ψᵢ` smooth on `Vcᵢ` for every `i`. Closure
   under sums and products comes from the open-subsets row.
4. The bump function, real analysis in `Analysis/`: `s(t) = e^{-1/t}`
   for `t > 0`, `0` otherwise, is smooth. Its `k`-th derivative on
   `t > 0` is `p_k(1/t) e^{-1/t}` for a polynomial `p_k`, and
   `ExpPolyDecay.poly_exp_decay` gives the limit `0` at `0`. Then a
   smooth `b` on `Rⁿ` equal to `1` near `c` and `0` off a ball, from
   `s` and `dot`.
5. Partitions of unity: Michor's route. Second countability gives a
   countable cover by chart balls with compact closures, a compact
   exhaustion, and a locally finite refinement; bumps on the refinement
   divided by their (locally finite) sum.
6. Tangent spaces: derivations at `p` (the AFP's shape); a chart gives
   an equivalence with `Rⁿ` (`tangent_space_chart`), which needs step 4
   (to localise a derivation) and Hadamard's lemma
   (`f(x) = f(p) + Σ (xⱼ - pⱼ) gⱼ(x)` with smooth `gⱼ`, by section 5's
   FTC and parametric integrals). Cotangent spaces are their duals
   (section 11's dual spaces); vector fields are derivations of the
   algebra of smooth functions.

**Lemmas in build order.**

```coq
(* proposed: Differential/Manifold, with the open-subsets row in scope *)
Class IsChart {M : Type} `{Open M} {n : nat} (Uc : M -> HProp) (phi : M -> fvec (R := R) n)
  (psi : fvec (R := R) n -> M) (Vc : fvec (R := R) n -> HProp) := {
  chart_open_dom : is_open Uc ;
  chart_open_cod : IsOpenVec Vc ;
  chart_maps_to : forall x, Uc x -> Vc (phi x) ;
  chart_maps_from : forall y, Vc y -> Uc (psi y) ;
  chart_left : forall x, Uc x -> psi (phi x) = x ;
  chart_right : forall y, Vc y -> phi (psi y) = y ;
  chart_open_image : forall O, is_open O -> IsOpenVec (Vc ⊓ preimage psi O) ;
  chart_open_preimage : forall W, IsOpenVec W -> is_open (Uc ⊓ preimage phi W) }.
Class IsSmoothAtlas {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
  (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
  (Vc : I -> fvec (R := R) n -> HProp) := {
  atlas_chart : forall i, IsChart (Uc i) (phi i) (psi i) (Vc i) ;
  atlas_cover : forall x, merely {i : I & Uc i x} ;
  atlas_smooth : forall i j, IsSmoothMapOn (Vc i ⊓ preimage (psi i) (Uc j)) (fun y => phi j (psi i y)) }.
Class IsSecondCountable (M : Type) `{Open M}
  := second_countable : merely {B : nat -> M -> HProp & IsBase B * (forall k, is_open (B k))}%type.

(* in a section over `{Funext} {M} `{IsTopology M} `{!IsHausdorff M} `{!IsSecondCountable M}
   and an atlas Uc phi psi Vc with `{!IsSmoothAtlas Uc phi psi Vc} *)
Definition IsSmoothFunction (f : M -> R) : Type := forall i, IsSmoothOn (Vc i) (fun y => f (psi i y)).
Definition smooth_function : Type := {f : M -> R & IsSmoothFunction f}.
Definition IsDerivationAt (p : M) (X : smooth_function -> R) : Type
  := prod (forall (f g : smooth_function) (a b : R) (hfg : IsSmoothFunction (fun x => a * f.1 x + b * g.1 x)),
             X ((fun x => a * f.1 x + b * g.1 x); hfg) = a * X f + b * X g)
          (forall (f g : smooth_function) (hfg : IsSmoothFunction (fun x => f.1 x * g.1 x)),
             X ((fun x => f.1 x * g.1 x); hfg) = f.1 p * X g + g.1 p * X f).
Definition tangent_space (p : M) : Type := {X : smooth_function -> R & IsDerivationAt p X}.
Definition chart_derivation (i : I) (p : M) (u : Uc i p) (j : Fin n)
  (D : smooth_function -> R)
  (hD : forall f : smooth_function, rpartial (fun y => f.1 (psi i y)) (phi i p) j (D f))
  : tangent_space p.
(* from here, `{ExcludedMiddle} on each declaration that uses it *)
Theorem tangent_space_chart (i : I) (p : M) (u : Uc i p)
  : merely {e : tangent_space p -> fvec (R := R) n & IsEquiv e}.
Theorem smooth_partition_of_unity `{HasTrChoice 0 nat} {J : Type} (W : J -> M -> HProp)
  (oW : forall j, is_open (W j)) (cW : forall x, merely {j : J & W j x})
  : merely {rho : J -> M -> R &
      (forall j, IsSmoothFunction (rho j))
      * (forall j x, ((0 : R) ≤ rho j x)%hierarchy)
      * (forall j, merely {K : M -> HProp & closed K * subset K (W j)
                                           * forall x, (K x -> Empty) -> rho j x = (0 : R)})
      * (forall x, merely {O : M -> HProp & {l : list J & is_open O * O x
           * (forall j y, O y -> (InList j l -> Empty) -> rho j y = (0 : R))
           * (forall y, O y -> fold_right (fun j acc => (rho j y + acc)%hierarchy) (0 : R) l = (1 : R))}})}%type.

(* proposed: Analysis/SmoothBump; in a section over `{Funext} *)
Definition smooth_step (t : R) : R
  := match Rle_lt_dec t 0 with inl _ => 0 | inr _ => exp (- / t) end.
Theorem smooth_step_smooth `{ExcludedMiddle}
  : IsSmoothOn (n := 1) (fun _ => Build_HProp Unit) (fun x => smooth_step (x fin_last)).
Theorem smooth_bump `{ExcludedMiddle} {n : nat} (c : fvec (R := R) n) (r : R) (pr : 0 < r)
  : {b : fvec (R := R) n -> R & prod (IsSmoothOn (fun _ => Build_HProp Unit) b)
      (prod (forall x, prod (0 ≤ b x) (b x ≤ 1))
        (prod (forall k, dot k k ≤ r * r / 4 -> b (c + k) = 1)
              (forall k, r * r ≤ dot k k -> b (c + k) = 0)))}.
```

**Already in Quince.**

- `Topology/Space`: `Open`, `IsTopology`, `IsContinuous`;
  `Topology/FilterLimit.IsHausdorff`, `continuous_at`;
  `Topology/Base.IsBase`; `Topology/Compact.IsCompact`, `covers`,
  `closed`; `Hierarchy/Subsets.preimage`, `subset`, the meet `⊓`.
- `Analysis/Exp`, `ExpDerivative.derivable_pt_lim_exp`,
  `Reciprocal.derivable_pt_lim_inv`, `ExpPolyDecay.poly_exp_decay` and
  `exp_ge_pow` for step 4.
- `LinearAlgebra/VectorSpace.span`, `lin_indep`; section 11's dual
  spaces (absent; its hint) for cotangent spaces.

**Obstacles.**

- Blocked by the open-subsets row. `IsSmoothAtlas` uses `IsSmoothMapOn`
  on sets that are open only by the chart axioms, so prove that first.
- The smooth structure is data (an atlas), not a property, so it is an
  explicit parameter. Two atlases give the same manifold when their
  union is an atlas; a maximal atlas is not needed for the theorems of
  this section.
- `Logic.not` expects a `Prop`; with `HProp` predicates write `P -> Empty`.
  `*` and `+` between types and between reals share `type_scope` and
  `hierarchy_scope`; the scratch file needed `%hierarchy` and `(0 : R)`
  inside a `%type` product.
- Partitions of unity need countable choice (choosing chart balls and a
  locally finite refinement) and `ExcludedMiddle`; `HasTrChoice 0 nat`
  is the hypothesis as elsewhere. Michor's manifolds are separable
  metrizable; Hausdorff with a countable base is the equivalent
  hypothesis used here, and it is a theorem (Urysohn's metrization) that
  they agree, which Quince does not have.
- Scope: forms on manifolds, orientations and manifolds with boundary
  are the two rows after this one, and the Lie bracket is in the vector
  fields on manifolds row before Frobenius (all added on 2026-10-22).
  This row keeps its scope.
- `tangent_space_chart` needs Hadamard's lemma, which is not in any row;
  it is one lemma over section 5's parametric integrals.

**Split.** (a) steps 1–3, charts, atlases, smooth functions and maps;
(b) step 4, the smooth bump, in `Analysis/`; (c) step 5, partitions of
unity, after (a) and (b); (d) step 6, tangent and cotangent spaces and
vector fields. Four batches. On 2026-11-05 (a) was split again, and
(a1) landed: `Differential/Chart` (`IsChart` as above, `open_fvec`,
`ischart_id`, `chart_transition_open`, `chart_transition_into`,
`chart_transition_inv`) and `Differential/Atlas` (`IsSmoothAtlas` as
above, `issmoothon_subset`, `IsSmoothFunction`, `smooth_function`,
constants, sums and products, `issmoothfunction_transition`,
`issmoothatlas_id`). `IsSecondCountable` differs from the sketch above:
it asks that every open set be open in Topology/Base's `open_base B`,
so `B` is a base of `M`'s topology; `IsBase B` alone does not say that.
(a2) landed the same day: `Differential/SmoothLocal`
(`issmoothon_local`, `issmoothmapon_local`: smooth near every point of
`U` inside `U` gives smooth on `U`, by gluing the neighbourhoods'
families as `SmoothOn.smooth_family` glues orders; `issmoothon_ext`)
and `Differential/SmoothMap` (`IsSmoothMap`: continuous, and
`φ'ⱼ ∘ F ∘ ψᵢ` smooth on `Vcᵢ ∩ ψᵢ⁻¹ F⁻¹ Uc'ⱼ`; `issmoothmap_idmap`,
`issmoothmap_compose`, `issmoothfunction_compose`). Michor 1.3 asks
instead for a chart at each `x` with `F(U) ⊆ V`; the form here needs no
shrinking of charts. (b) was split the same day, and (b1) landed:
`Analysis/RealPoly` (coefficient lists, `rpoly_deriv`,
`rpoly_eval_derivable`, `rpoly_exp_decay`), `Analysis/SmoothStep`
(`smooth_step`, `step_deriv k`, `step_deriv_derivable`: no
`ExcludedMiddle`, since `Rle_lt_dec` decides the cases) and
`Differential/SmoothOne` (`issmoothon_tower`: a tower of derivatives on
`R` is smooth on `R¹`; `smooth_step_smooth`, over any `U`). (b2)
landed the same day: `Differential/SmoothBump` (`ball_bump c r x =
h(r² - |x - c|²)`, Michor's `h(ε² - |u(z)|²)`, which needs no division;
`ball_bump_smooth` over any `U`, by `issmoothon_compose` and `isckon_sum`;
`ball_bump_nonneg`, `ball_bump_le_one`, `ball_bump_pos`, `ball_bump_pos_inv`, `ball_bump_zero`;
the step's values `smooth_step_pos`, `smooth_step_nonpos`). (c) was
split the same day, and (c1) landed: `Differential/ClosedBall`
(`vec_closed_ball`, compact for `open_fvec` through CompactBox's box
and the sup metric) and `Differential/ChartBump` (`chart_image_compact`:
`ψᵢ` of a compact subset of `Vcᵢ` is compact, by pulling a cover back
with `chart_open_image`; `chart_ball_closed`, by Topology/Hausdorff's
`compact_closed_hausdorff`, which needs `PropResizing` and
`Univalence`; Michor's `f_{α,x}` as `chart_bump i c r`,
`chart_bump_smooth` by `issmoothon_local`, `chart_bump_zero` off
`chart_ball`, `chart_bump_pos`). (c2) was split the same day, and
(c2a) landed: `Topology/Lindelof` (`lindelof_seq`: for a countable
base, an open cover over a set has a countable subcover, a sequence
`nat -> option A`, `None` where no member is picked, since `A` may be
empty) and `Differential/BumpCover` (`issmoothfunction_open`: the
preimage of an open set of `R` under a smooth function is open;
`IsBumpIn O f`, smooth, `≥ 0`, `0` off a closed set inside `O`, a
proposition; `bump_cover`: for an open cover `W` over a set `J`, a
sequence `nat -> option {j & {f & IsBumpIn (W j) f}}` of chart bumps
whose positive sets cover `M`). (c2b) landed the same day:
`Differential/SmoothOne.issmoothon_tower_on` (a tower of derivatives
at the points of `U` only) and `Differential/SmoothInv` (`rinv_deriv k
t = c_k (1/t)^(k+1)`, `rinv_smooth` on `pos_line`, `t > 0` in `R¹`;
`issmoothfunction_post`: `h` smooth on an open `P ⊆ R` after a smooth
`f` with values in `P`; `issmoothfunction_inv`, `_div` for a positive
denominator, `issmoothfunction_step` for `h ∘ f`). (c2c) was split the
same day, and (c2c1) landed: `Differential/LocalSum`
(`issmoothfunction_local`: equal near each point to a smooth function;
`issmoothfunction_sum_range`, `_prod_range` over Hierarchy/RangeSum;
`IsLocallyFinite f`: each point has an open `O` and an `N` with
`f m = 0` on `O` for `m ≥ N`; `lf_sum f hf`, the unique `StopValue`
of the partial sums, no limits needed; `lf_sum_eq` on such an `O`;
`issmoothfunction_lf_sum`). (c2c2) landed the same day:
`Differential/BumpSum` (`michor_g f k = h(fₖ) Π_{i<k} h(1/(k+1) - fᵢ)`,
from index `0`, so Michor's `1/n` becomes `1/(k+1)`; `least_pos` by
induction with `Rle_lt_dec`, so no search; local finiteness on
`{fₖ > 1/(N₀+1)}` with `1/(N₀+1) < fₖ(x)` by `archimedes_inv`, in
place of Michor's `fₖ(x)/2`, bound `N₀ + k + 1`) and
`Differential/Partition` (`partition_fun f hlf k = gₖ / lf_sum g`;
`smooth_partition_of_unity`: `f k` is the bump of `bump_cover` at
`Some`, `0` at `None`; each `ρₖ` is `0` or `IsBumpIn (W j)`, and
`IsLocallySumOne ρ`). (c2c3) landed the same day:
`Differential/LabelSum` (a sum over a list, since S24-9's fix
`Combinatorics/ListSum`'s `list_sum` of a `list_map`; `label_mask α j
k`, `1` when `α k = Some j`, equality on `J` by `LEM`; `label_list α N`,
the labels below `N` each once, kept by testing `label_count l i = 0`;
`label_sum`, `Σ_{j ∈ l} Σ_{k < N} [α k = j] c k = Σ_{k < N} c k`, by
induction on `N`, so no exchange of sums) and
`Differential/PartitionCover` (`cover_fun`, the `lf_sum` of the masked
`ρₖ`; `α k` read off `smooth_partition_of_unity`'s sum
`(forall z, ρₖ z = 0) + {j & IsBumpIn (W j) ρₖ}`, so no variant of it was
needed; the closed set is the complement of `Topology/Interior.interior`
of `{φ_j = 0}`, since one built from `neighborhood` lands a universe too
high; `smooth_partition_of_unity_cover` with `IsLocallySumOneOn`, the
hint's statement above with a sum over a list for `fold_right`). (d) was split
the same day into (d1) derivations and chart derivations, (d2) Hadamard's
lemma and locality, (d3) `tangent_space_chart`, (d4) cotangent spaces and
vector fields, and (d1) landed: `Differential/Tangent` (`IsDerivationAt`
and `tangent_space` as above, over `smooth_function psi Vc` only;
`path_smooth_function`, `path_tangent_space`; `derivation_const`, by
Michor's `D(1) = D(1 · 1) = 2 D(1)`; `isleftmodule_tangent_space`) and
`Differential/ChartDerivation` (`rpartial_value`: a smooth map on an open
set has its partial at each point, unique by `uniqueness_limite`, so it is
read out of the truncation; `chart_partial f i y v j`; `chart_derivation i
p u j`, with no `D` and `hD` arguments, since the partial is computed).
(d2) was split the same day into (d2a) locality and (d2b) Hadamard's
lemma, and (d2a) landed: `Differential/BumpCover.bump_at` (a bump in an
open `O` positive at a point of `O`, factored out of `bump_cover`) and
`Differential/TangentLocal` (`derivation_zero_near`, `derivation_local`,
by `b f = 0` for such a bump `b`). (d2b) landed the same day:
`Analysis/RadialContinuity` (`radial_integral_continuous`: the radial
integral `∫₀¹ tᵐ c(x₀ + t(x - x₀)) dt` is continuous in `x` on `U`; by
`ParamCover.tube_cover` over `t ∈ [0, 1]`, with `radial_shift_bound`,
`|t k + (t - t₁)(x - x₀)|² ≤ 2|k|² + 2|t - t₁| |x - x₀|²`, so no
compactness of a ball was needed) and `Differential/Hadamard`
(`hadamard`: on any open `U` star-shaped about `c`, merely `gⱼ` smooth
on `U` with `f(x) = f(c) + Σⱼ (xⱼ - cⱼ) gⱼ(x)` and `rpartial f c j
(gⱼ c)`; the family `hadamard_family`, read off
`IntegralRel.integral_choice` from the family `Q` of `f`, which is
taken out of `IsSmoothOn`'s truncation since the statement is a mere
proposition; the decomposition by `grad_of_partials_on`,
`LineDerivative.line_deriv` and `FTC_Riemann`). (d3) was split the
same day into (d3a) the expansion of a derivation in a chart and (d3b)
`tangent_space_chart`, and (d3a) landed: open balls in
`Differential/ClosedBall` (`vec_open_ball`, `isopenvec_open_ball`,
`isstarshaped_open_ball`, `open_ball_inside`),
`Differential/ChartExtend` (`chart_extend i c r h`, `b(φᵢ z) h(φᵢ z)` on
`Ucᵢ` and `0` off it, smooth on `M` for `h` smooth on an open `W` with
`B̄(c, r) ⊆ W ⊆ Vcᵢ`) and `Differential/TangentChart`
(`derivation_chart_expand`: with `c = φᵢ p`, `B(c, r) ⊆ Vcᵢ`,
`ρ < r`, `β = chart_bump i c ρ` and `Yⱼ = chart_coord`,
`β(p) X f = Σⱼ chart_partial f i c vp j · X(Yⱼ)`). No bump equal to `1`
near `p` was needed: the identity `β² f = β² f(p) + Σⱼ Yⱼ Gⱼ` holds on
all of `M`, and Leibniz's rule leaves `β(p)² X f = β(p) Σⱼ …`. For
(d3b): `e X = (X(Yⱼ) / β(p))ⱼ`, inverse `v ↦ Σⱼ vⱼ ∂/∂uʲ|ₚ`
(`chart_derivation`); `e` is injective by `derivation_chart_expand`,
and `e (∂/∂uᵏ|ₚ) = δₖ` needs the partials of `Yⱼ ∘ ψᵢ` at `c`, which is
`β(ψᵢ y)(yⱼ - cⱼ)` near `c`, with `Yⱼ(p) = 0` (`chart_coord_center`).
Sums of tangent vectors over `Fin n` are not defined yet; a
`chart_derivation`-style definition with `X f = Σⱼ vⱼ chart_partial f
i c vp j` avoids them. The radius comes from `open_ball_inside` under
`merely`, as `tangent_space_chart`'s statement allows. A `ring` that
fails on a goal holding `X.1` terms usually has two names for one
value (a `set` variable and its body, or two smoothness proofs);
`change` them to one before `ring_paths`.
(d3b) landed the same day in `Differential/TangentBasis`, stronger than
the statement above: `chart_vector`, `v ↦ Σⱼ vⱼ ∂/∂uʲ|ₚ`, is an
equivalence, untruncated, and `tangent_space_chart` is its inverse, since
`IsEquiv` is a mere proposition and absorbs `open_ball_inside`'s `merely`.
Its linear structure is `chart_vector_plus` and `chart_vector_scale`.
(d4) landed the same day: `Differential/Cotangent` (`cotangent_space`,
the linear maps on `tangent_space p`, a module; `differential`, and
`cotangent_space_chart`, whose value on `differential f` is the partials
of `f ∘ ψᵢ`) and `Differential/VectorField` (`IsVectorField`, a derivation
of the algebra with its equations read pointwise). Michor's 3.3 is
`equiv_vector_field_section`, with a section smooth when `p ↦ (S p) f` is
smooth for each smooth `f`: the tangent bundle `TM` is not built, and no
row asks for it. The coordinate fields `∂/∂uʲ` are local, so they are not
`vector_field`s; even on `Rⁿ` the field `∂ⱼ` needs a lemma not yet in the
library, that a partial of a smooth map is smooth. The Lie bracket of
the vector fields row needs only `X (Y f)`, which is already smooth.
Michor
divides by the sum, so no bump equal to `1` near `c` is needed there.
The hint's `smooth_bump`, equal to `1` near `c`, divides by
`s(r² - |k|²) + s(|k|² - r²/4)`; `1/x` smooth on `x > 0` is now
`SmoothInv.rinv_smooth`, so it needs only that composite.

**Checked against.** Michor, *Topics in Differential Geometry*,
author's PDF, pp. 1, 3–4, 6, 21–22 (text); the AFP entry's theory
sources `Chart`, `Differentiable_Manifold`, `Tangent_Space`,
`Partition_Of_Unity` (read on the AFP site); Lee not read; the
statements typechecked at `05b6a89`.

## Smooth manifolds (a3)

Continues "Smooth manifolds", whose obstacles already note that
Hausdorff with a countable base stands in for Michor's separable
metrizable, through Urysohn's metrization theorem. Blocked: Quince has
no metrization theorem, and no row of any section has one.

**Statements.** Michor, 2008, author's PDF:

- F1. 1.1, p. 1: "A topological manifold is a separable metrizable space
  `M` which is locally homeomorphic to `Rⁿ`."
- F2. p. 2: for a Hausdorff `C∞`-manifold in a more general sense, (1)
  paracompact, (2) metrizable, (3) admits a Riemann metric, (4) each
  connected component separable, are equivalent; and Michor's manifolds
  are "Hausdorff, separable, finite-dimensional". 1.3 (p. 3) and 1.4
  (p. 4), which the row also cites, define smooth maps and functions;
  they say nothing on metrizability (text).
- F3. Urysohn's metrization theorem: a regular space with a countable base
  is metrizable. No stored work states it. From memory: Munkres,
  *Topology*, 2nd ed., section 34; not stored, locator unchecked.

**Route.** (Far from Quince; short.)

1. A space with a smooth atlas and `IsHausdorff` is regular: for `p` in
   an open `O`, a chart ball `chart_ball i c r` around `p` inside `O` is
   closed (`chart_ball_closed`) and contains an open neighbourhood of `p`.
2. Regular with a countable base gives normal (Munkres, from memory; the
   countable choices go through `HasTrChoice 0 nat`).
3. With `urysohn`, a function `f_{j,k}` for each pair of base sets with
   `cl B_j ⊆ B_k`; the metric `Σ 2^{−m} |f_m x − f_m y|` over an
   enumeration by `diag_pair`; its topology is `M`'s (`ExcludedMiddle`).
4. Separable: a point in each inhabited base set (`ExcludedMiddle` decides
   inhabited, `HasTrChoice 0 nat` picks), as a sequence
   `nat -> option M`, as `lindelof_seq` does.
5. The converse (L4–L5) needs none of this: balls of radius `1/(j+1)`
   about the dense points form a countable base, and a metric topology is
   Hausdorff (`ishausdorff_metric`).

**Lemmas in build order.**

L1. A metric whose topology is `M`'s.
L2. Separable metrizable (F1); the sequence `nat -> option M` allows an
empty `M`.
L3. A Hausdorff space with a countable base and a smooth atlas is
separable metrizable (the row; blocked on F3).
L4–L5. A separable metrizable space has a countable base and is
Hausdorff.

```coq
Definition IsMetricFor {M : Type} `{Open M} (d : M -> M -> R) : Type
  := prod (IsMetric d) (forall U : M -> HProp, @is_open M _ U <-> @is_open M (open_metric d) U).
Definition IsSeparableMetrizable (M : Type) `{Open M} : Type
  := merely {d : M -> M -> R & prod (IsMetricFor d) (merely {e : nat -> option M
       & IsDense d (fun y => Build_HProp (merely {k : nat & e k = Some y}))})}.

(* in a section over `{PropResizing} `{HasTrChoice 0 nat},
   M with `{IsTopology M} and `{!IsSmoothAtlas Uc phi psi Vc} *)
Theorem isseparablemetrizable_atlas `{!IsHausdorff M} `{!IsSecondCountable M}
  : IsSeparableMetrizable M.
Theorem issecondcountable_separable_metrizable (h : IsSeparableMetrizable M)
  : IsSecondCountable M.
Theorem ishausdorff_separable_metrizable (h : IsSeparableMetrizable M) : IsHausdorff M.
```

Not typechecked (not attempted, since Quince has no regular spaces and
the topology row would fix their form): regularity of an atlas space
(step 1) and regular plus countable base gives normal (step 2).

**Already in Quince.** `Differential/Atlas`: `IsSmoothAtlas`,
`IsSecondCountable` (merely `B : nat -> M -> HProp`, all open, every open
set open in `open_base B`); `Differential/ChartBump`: `chart_ball`,
`chart_ball_closed`, `chart_image_compact`; `Topology/Hausdorff`:
`compact_closed_hausdorff`; `Topology/Urysohn`: `urysohn` (closed
disjoint `A`, `B` of a normal space, under
`HasDependentChoice (nat * dyadic_stage X)`, give merely a continuous
`f` into `[0, 1]`, `0` on `A`, `1` on `B`); `Topology/Normal`:
`IsNormal`; `Topology/Metric`: `IsMetric`, `open_metric`,
`ishausdorff_metric`; `Topology/Dense`: `IsDense`;
`Topology/Lindelof`: `lindelof_seq`; `Hierarchy/DiagonalSum`:
`diag_pair`, `diag_index`. Quince lacks regular spaces, regular plus
second countable gives normal, and the metrization theorem.

**Obstacles.** `ExcludedMiddle` for the topology comparison and to decide
which base sets are inhabited; `HasTrChoice 0 nat` and the dependent
choice that `urysohn` asks. Products of types under `hierarchy_scope`:
write `prod`, not `*`, in `IsMetricFor` (a scratch file hit this;
pitfall "Scopes and numerals" in `notations.md`).

**Split.**

- (a3)(x1): L1, L2, L4, L5, now; locator F1.
- (a3)(x2): Urysohn's metrization theorem (steps 1–3) in `Topology/`;
  needs a stored source for F3 first. This is the block.
- (a3)(x3): L3, after (x2); locators F1–F2.

**Checked against.** Michor, *Topics in Differential Geometry*, pp. 1–2
(rendered pages), pp. 3–4 (page text). Not read: Munkres, *Topology*,
section 34 (Urysohn metrization theorem). Pages are printed pages: Lebl's
equal the PDF's, Sjamaar's (revised edition, 2017) are PDF − 6, Michor's
(2008, author's PDF) are PDF − 10. The Quince declarations named were found
by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## Forms on manifolds

**Statements.** Michor, *Topics in Differential Geometry* (2008), author's
PDF (text; pp. 8, 117, 120 and 121 rendered):

- 1.11, p. 8: `(T_x f X)(h) = X(h ∘ f)`; in charts its matrix is the
  Jacobian of `v ∘ f ∘ u⁻¹`.
- 9.4–9.5, p. 117: forms, the wedge, the pullback.
- 9.8, pp. 120–121: `dϕ = (k + 1) Alt Dϕ` on an open set of `Rⁿ`, and in a
  chart `dϕ|U = Σ dϕ_I ∧ du^I`; 9.9 (3), (4), p. 121: `d² = 0`,
  `f* ∘ d = d ∘ f*`.
- 10.3, p. 125, 10.7, pp. 127–128: the integral through a partition of
  unity and its independence of the atlas; oriented atlases have
  `det d(u_α ∘ u_β⁻¹) > 0`.

Sjamaar, revised 2017 edition, 7.16, p. 99 (rendered), gives the
definition used here and says it agrees with chart-by-chart forms
through `αⱼ = (ψᵢ⁻¹ ∘ ψⱼ)* αᵢ`. Smoothness there is that of the coefficients
`f_I` of the local representative (`issmoothform_iff_basis`). Section 7.1,
p. 92 (rendered), after Definition 7.1: `(dα)ᵢ = dαᵢ`, with the
transformation law checked through Theorem 3.11.

**Route.** A form is intrinsic, a field of alternating maps on tangent
spaces (`ManifoldForm`), so that the wedge and pullback need no chart.
Everything that needs a chart reads the form there.

- (a2a), landed: `FormChart.chart_form` reads `w` in a chart, and
  `chart_form_pullback` and `chart_form_transition` relate the readings
  through `Differential/Pullback.pullback` and `ChartJacobian.read_jacobian`.
- (a2b), landed: `SmoothForm.IsSmoothForm` asks that each coefficient
  `y ↦ chart_form w i y v` be `IsSmoothOn (Vc i)`. The pullback is smooth
  locally, on each `read_dom`, by `issmoothon_form_family`, which expands
  over the basis with `multilinear_expand`.
- (a3), landed: `ChartExtDeriv.form_family` turns smooth coefficients into
  one family of partials, from `SmoothOn.smooth_family_spec`, so that
  `chart_ext_deriv` is `ext_deriv` of the reading. `ext_deriv_of_pullback_on`
  wraps `PullbackExtDeriv.pullback_ext_deriv`, whose Jacobian must be read from
  the family, for any Jacobian and any form equal to the pullback on the open
  set. `ManifoldExtDeriv.mform_d` takes the one value that every chart at `p`
  gives (`DValue`), so the truncated chart is eliminated into a proposition.
  `d ∘ d = 0`, naturality and the differential on functions compare readings,
  by `chart_form_mform_d` and `FormChart.mform_path_chart`.
- (b1), landed: `TransitionJacobian` takes the transition's Jacobian from
  `read_jacobian` at the identity and gives the chain rule on three charts by
  `ChartJacobian.rpartial_compose_value`. `Orientation.IsOrientation` is
  Michor's normed section of `Or(M)` in charts, and `chart_form_top_transition`
  is `FormChart.chart_form_transition` with `Tensor/AlternatingDet.alternating_det`.
  Neither `PropResizing` nor Hausdorff is assumed, since no tangent vector is read.
- (b2), landed as `Differential/ReflectCoord`, `ReflectedChart`, `OrientationAtlas`: charts over `I × Bool`, each
  restricted to `sign_part` and reflected. The determinant needs neither
  `orientation_pos` nor `orientation_neg`: on the new charts both signs are known,
  so `det_reflected_jacobian` gives `IsOrientation`'s positive product directly.
  `n = 0` takes the atlas as it is (`oriented_atlas_of_orientation`).
- (c1), landed as `Differential/TransitionDiffeo`, `ChartIntegral`:
  `chart_integral_transition` is `DiffeoIntegral.integral_diffeo` over the
  overlap, with `Orientation.chart_form_top_transition` and the positive
  determinant turning `|det J|` into `det J`.
- (c2a), landed as `Differential/CompactIntegrable`, `ChartSum`, `PartitionIntegral`,
  `PartitionExists`, `ManifoldIntegral`. It departs from the route first written here:
  a partition is a list of pairs of a chart and a bump, not `smooth_partition_of_unity_cover`,
  whose `IsLocallySumOneOn` does not say its list has no repeats, so a longer list's sum could
  not be compared. `exists_partition_on` starts from the sequence of `smooth_partition_of_unity`
  instead, and a list may repeat a chart. Integrability is `integrable_rind_compact`: off the
  compact image the integrand is `0`, so it is continuous on `Rⁿ` and
  `BoxContinuous.integrable_box_continuous` applies.
- (c2b), landed as `Differential/CrossChart`, `DiffeoManifoldIntegral`. A form lives on one
  atlas's tangent spaces, so the second atlas reads the first's form through the pullback along
  the identity. The proof takes any diffeomorphism `F` with inverse `G`, since nothing in it needs
  `F` to be the identity (`manifold_integral_pullback`; `manifold_integral_atlas` is `F = id`).
  Partitions are chosen on `K` and on the image `G(K)`, so that `ρ ∘ G` sums to `1` on `w`, which
  a partition of `F* w` alone would not say without comparing tangent vectors at `G q`.

**Obstacles.**

- The partial of a smooth map being smooth is `SmoothSum.issmoothon_partial`;
  `SmoothForm.chart_gradient` and `read_jacobian` are its two uses so far.
- `chart_vector` asks only for `Univalence`, but `tangent_space_chart`
  also assumes `PropResizing` and a Hausdorff `M`, so what reads tangent
  vectors through it does too.

- `mform_d` takes `IsManifoldForm` and `IsSmoothForm` of its argument, since
  independence of the chart needs the first; both are propositions, so
  statements take any such proofs (`mform_d_pullback`, `mform_d_function`).
  Michor's Leibniz rule, 9.9 (1), is not in the row.

**Split.** (a1), (a2a), (a2b), (a3), (b1), (b2), (c1), (c2a), (c2b), as in the map.

**Checked against.** The pages above, and Michor p. 127 and Sjamaar p. 106
rendered for (b1), and Michor pp. 125 and 128 for (c1), (c2a) and (c2b). (a1) landed
as `Differential/TangentMap`, `ManifoldForm`, `ManifoldFormPullback`,
(a2a) as `ChartJacobian`, `FormChart`, (a2b) as `SmoothSum`, `SmoothForm`,
(a3) as `ChartExtDeriv`, `ManifoldExtDeriv`, (b1) as `TransitionJacobian`,
`Orientation`, (b2) as `ReflectCoord`, `ReflectedChart`, `OrientationAtlas`, (c1)
as `TransitionDiffeo`, `ChartIntegral`, and (c2a) and (c2b) as above.
Michor p. 117 was rendered and read on 2026-11-05, after the (a1) and (a2a)
commits that claimed it; 9.4 and 9.5 are on that page as cited.

## Forms on manifolds (c3)

Continues "Forms on manifolds", after (c2b).

**Statements.** Michor (2008):

- F1. 10.2, p. 124 (rendered): the volume bundle `Vol(M)` is the line
  bundle with cocycle `ψ_αβ(x) = |det d(u_β ∘ u_α⁻¹)(u_α(x))|`, in the
  convention of 8.3, p. 102 (text), `ψ_α ∘ ψ_β⁻¹(x, v) = (x, ψ_αβ(x) v)`.
  Densities are its sections; the definition is on p. 125 (rendered).
- F2. 10.3, p. 125 (rendered): for a compactly supported density `μ`,
  an atlas and a partition of unity `f_α` with `supp f_α ⊂ U_α`,
  `∫_M μ = Σ_α ∫_{u_α(U_α)} f_α(u_α⁻¹ y) ψ_α(μ(u_α⁻¹ y)) dy`.
- F3. The Lemma of 10.3, p. 125 (rendered): `∫_M μ` does not depend on
  the atlas or the partition. The proof, on the same page, is one change
  of variables through `u_α ∘ v_β⁻¹` with `|det|`.
- F4. 10.7, pp. 127–128 (text): on an oriented manifold a top form is a
  density, and its integral is that density's integral.

**Route.**

1. Take a density as its family of readings, `mdensity := I → Rⁿ → R`,
   with Michor's cocycle as the transformation law (`IsMDensity`).
   Following `ChartIntegral`, a reading counts only on `Vc i`, through
   `rind (Vc i)`.
2. Prove L2 by the proof of `ChartIntegral.chart_integral_transition`,
   with `D = |det (jac i j y)|` in its local lemma `integrand_i`.
   `D` is positive by `Reals/Abs.Rabs_pos_lt` and
   `TransitionJacobian.det_transition_nonzero`. No orientation is needed,
   because the absolute value is already in the law; this is the point of
   densities.
3. Prove L3 by the proof of `PartitionIntegral.partition_integral_unique`,
   through `chart_integral_split` and `chart_integral_swap`, with
   `mdensity_mult` in place of the multiple of a form. `PartitionValue`
   is generic over the chart integral and the multiple, so
   `partition_value_unique` applies unchanged.
4. Define L4 as `ManifoldIntegral.manifold_integral_value` is defined:
   `partition_value_of` with a partition from
   `PartitionExists.exists_partition_on` on the compact support, and L3.
5. Prove L5 (two atlases) by the proof of
   `DiffeoManifoldIntegral.manifold_integral_atlas`, through
   `CrossChart.chart_integral_pullback`, again with `|det|` for `det`.
   `IsMDensityRelated` says that `μ` and `μ'` read one section of
   `Vol(M)`.
6. L6: on an oriented atlas, `chart_top w` satisfies the law, by
   `Orientation.chart_form_top_transition`
   (`wᵢ(y) = det(jac i j y) · wⱼ(τ y)`) and `det_transition_pos`, so that
   `det = |det|`.
7. L7: the two integrals agree, because the chart integrals and the
   multiples are the same terms; compare `manifold_integral_eq` with L4.

**Lemmas in build order.**

L1. Densities, the law `μᵢ(y) = |det J_{ij}(y)| μⱼ(τᵢⱼ y)`, and the
pieces of the integral.

```coq
  Context `{HasTrChoice 0 nat} {M : Type} `{Open M} {n : nat}
    {I : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
    (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
    `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation dom := (transition_dom Uc psi Vc).
  Local Notation tau := (transition_map phi psi).
  Local Notation jac := (transition_jacobian Uc phi psi Vc).

  Definition mdensity : Type := I -> fvec (R := R) n -> R.

  Definition IsMDensity (mu : mdensity) : Type
    := forall i j y, dom i j y -> mu i y = Rabs (det (jac i j y)) * mu j (tau i j y).

  Definition IsSmoothMDensity (mu : mdensity) : Type := forall i, IsSmoothOn (Vc i) (mu i).

  Definition mdensity_mult (f : M -> R) (mu : mdensity) : mdensity
    := fun i y => f (psi i y) * mu i y.

  Definition IsMDensitySupportedIn (mu : mdensity) (K : M -> HProp) : Type
    := forall i y, Vc i y -> ~ K (psi i y) -> mu i y = 0.

  Definition IsCompactlySupportedMDensity (mu : mdensity) : Type
    := merely {K : M -> HProp & (IsCompact K * IsMDensitySupportedIn mu K)%type}.

  Definition mdensity_chart_integral (mu : mdensity) (i : I) : R
    := integral (lebesgue_vec n) (fun y => rind (Vc i) y * mu i y).

  Definition IsMDensityPartitionOf (mu : mdensity) (t : list (I * (M -> R))) : Type
    := (forall e, InList e t -> IsBumpIn psi Vc (Uc (fst e)) (snd e))
       * (forall i y, Vc i y -> list_sum (list_map (fun e => snd e (psi i y)) t) * mu i y = mu i y).

  Example mdensity_mult_one (mu : mdensity) (i : I) (y : fvec (R := R) n)
    : mdensity_mult (fun _ => 1) mu i y = 1 * mu i y
    := idpath.
```

L2. Two charts that contain the support give one value.

```coq
  Theorem mdensity_chart_integral_transition (mu : mdensity) (hd : IsMDensity mu)
    (hs : IsSmoothMDensity mu) (i j : I) (hO : IsMDensitySupportedIn mu (Uc i ⊓ Uc j))
    : mdensity_chart_integral mu i = mdensity_chart_integral mu j.
```

L3. Two partitions give one value.

```coq
  Theorem mdensity_partition_unique (mu : mdensity) (hd : IsMDensity mu) (hs : IsSmoothMDensity mu)
    (hc : IsCompactlySupportedMDensity mu) (t u : list (I * (M -> R)))
    (ht : IsMDensityPartitionOf mu t) (hu : IsMDensityPartitionOf mu u)
    : partition_value mdensity_chart_integral mdensity_mult mu t
      = partition_value mdensity_chart_integral mdensity_mult mu u.
```

L4. The integral `∫_M μ` (F2), under the hypotheses of `PartitionExists`.

```coq
  Context `{PropResizing} `{HasTrChoice 0 nat} {M : Type}
    `{IsTopology M} `{!IsHausdorff M} `{!IsSecondCountable M} {n : nat} {I : Type} `{IsHSet I}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Definition mdensity_integral (mu : mdensity (I := I) (n := n)) (hd : IsMDensity Uc phi psi Vc mu)
    (hs : IsSmoothMDensity Vc mu) (hc : IsCompactlySupportedMDensity psi Vc mu)
    : PartitionValue (mdensity_chart_integral Vc) (mdensity_mult psi)
        (IsMDensityPartitionOf Uc psi Vc) mu.
```

L5. F3: two atlases of one smooth structure, `μ` and `μ'` one density.
The section has the context of `manifold_integral_atlas`: two `IsHSet`
index types, `IsTopology`, `IsHausdorff`, `IsSecondCountable`, and `hF`,
`hG` saying that `idmap` is smooth both ways.

```coq
  Definition IsMDensityRelated (mu : mdensity (I := I) (n := n)) (mu' : mdensity (I := J) (n := n))
    : Type
    := forall i j y, read_dom psi Vc Uc' idmap i j y
       -> mu i y = Rabs (det (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' idmap hF i j y))
                   * mu' j (read_map psi phi' idmap i j y).

  Theorem mdensity_integral_atlas (mu : mdensity (I := I) (n := n)) (mu' : mdensity (I := J) (n := n))
    (hd : IsMDensity Uc phi psi Vc mu) (hs : IsSmoothMDensity Vc mu)
    (hc : IsCompactlySupportedMDensity psi Vc mu)
    (hd' : IsMDensity Uc' phi' psi' Vc' mu') (hs' : IsSmoothMDensity Vc' mu')
    (hc' : IsCompactlySupportedMDensity psi' Vc' mu')
    (hr : IsMDensityRelated mu mu')
    : (mdensity_integral Uc phi psi Vc mu hd hs hc).1
      = (mdensity_integral Uc' phi' psi' Vc' mu' hd' hs' hc').1.
```

L6. F4, first half: on an oriented atlas a top form's readings are a
density.

```coq
  Lemma ismdensity_chart_top (ho : IsOrientedAtlas Uc phi psi Vc) (w : manifold_form psi Vc n)
    (hw : IsManifoldForm psi Vc w) : IsMDensity (chart_top Uc phi psi Vc w).
```

L7. F4, second half: the density has the form's integral.

```coq
  Theorem mdensity_integral_top (ho : IsOrientedAtlas Uc phi psi Vc) (w : manifold_form psi Vc n)
    (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w)
    (hc : IsCompactlySupported psi Vc w)
    (hsd : IsSmoothMDensity Vc (chart_top Uc phi psi Vc w))
    (hcd : IsCompactlySupportedMDensity psi Vc (chart_top Uc phi psi Vc w))
    : (mdensity_integral Uc phi psi Vc (chart_top Uc phi psi Vc w)
         (ismdensity_chart_top Uc phi psi Vc ho w hw) hsd hcd).1
      = manifold_integral Uc phi psi Vc w hw hs hc ho.
```

I checked the direction of the law by hand on `R`, with the charts
`u₁ = id` and `u₂(x) = 2x`. The law gives `μ₂(z) = g(z/2)/2` for
`μ₁ = g`, and then `∫ μ₂ = ∫ g`. The reversed law would give a factor of 4.

**Already in Quince.**

- Single-chart and partition pieces:
  - `Differential/ChartIntegral.v`: `chart_top`, `chart_integral`,
    `chart_integral_transition`, and the local lemma `integrand_i`.
  - `Differential/PartitionValue.v`: `PartitionValue`, `partition_value`,
    `partition_value_of`, `partition_value_unique`.
  - `Differential/PartitionIntegral.v`: `IsPartitionOf`,
    `chart_integral_split`, `chart_integral_swap`,
    `partition_integral_unique`, `IsCompactlySupported`.
  - `Differential/PartitionExists.v`: `exists_partition_on`.
  - `Differential/CompactIntegrable.v`: `integrable_rind_compact`, for the
    integrability side conditions.
- Transitions and orientation:
  - `Differential/TransitionJacobian.v`: `transition_jacobian`,
    `det_transition_nonzero`, `det_transition_pos`.
  - `Reals/Abs.v`: `Rabs_pos_lt`.
  - `Differential/Orientation.v`: `IsOrientedAtlas`,
    `chart_form_top_transition`.
  - `Differential/DiffeoIntegral.v`: `integral_diffeo`.
- Integrals of top forms and the two-atlas case:
  - `Differential/ManifoldIntegral.v`: `manifold_integral`,
    `manifold_integral_eq`.
  - `Differential/CrossChart.v`: `chart_integral_pullback`.
  - `Differential/DiffeoManifoldIntegral.v`: `manifold_integral_atlas`.
  - `Differential/ChartJacobian.v`: `read_dom`, `read_map`,
    `read_jacobian`.

Quince lacks densities: the type, the law and the integral. Michor's
`Vol(M)` as a line bundle is also absent. The readings stand in for it,
as they stand in for forms in `Orientation`.

**Obstacles.**

- Constructive and classical steps: no new ones. The partition needs
  `ExcludedMiddle`, `PropResizing`, `HasTrChoice 0 nat` and
  `IsHSet I`, as in `PartitionExists`.
- Pitfalls ("Universes: measures and σ-algebras"): copy the
  `integral_diffeo` step of `chart_integral_transition` with its
  measurability arguments named. Do not rebuild it.
- Pitfalls ("Instance search: searches that do not end"): the
  `exact _` for `IsMeasurableMap` in a product `Rabs (det ...) * mu j ...`
  may loop. Name `measurable_real_mult` and the factors.
- Michor's partition of unity is countable when the support is not
  compact. The row asks for compact support only.

**Split.**

- (c3a): L1–L4, `Differential/Density` (one new file), following
  Michor 10.2–10.3, pp. 124–125.
- (c3b): L5–L7, `Differential/DensityAtlas`, following the Lemma of 10.3,
  p. 125, and 10.7, pp. 127–128.

**Faults in the source.** None found.

**Checked against.** Michor, *Topics in Differential Geometry*, pp. 102,
127–128 (page text), pp. 124–125 (rendered pages). Pages are printed pages:
Lebl's equal the PDF's, Sjamaar's (revised edition, 2017) are PDF − 6,
Michor's (2008, author's PDF) are PDF − 10. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Manifolds with boundary

**Statements.** Michor, *Topics in Differential Geometry* (2008), author's
PDF, rendered pages (PDF page = printed page + 10): 10.8, p. 128, the
half-space `x₁ ≤ 0`, chart changes as restrictions of smooth maps on open
neighbourhoods of their domains, `∂M` as the points some (any) chart sends to
`x₁ = 0`, itself a manifold of dimension `m - 1`; Lemma 10.10, p. 129, the
Jacobian at a boundary point with top row `(λ, 0, …, 0)`, `λ > 0`, so
`det du = λ det(du | 0 × R^{m-1})` and the restricted atlas is oriented.

**Decisions (a).**

- The convention is Michor's: `halfspace n` is `x fin_zero ≤ 0` on
  `fvec n.+1`, so `(c)` and Stokes carry no sign. The Stokes section below
  proposes Sjamaar's `t_n ≥ 0`; state it for `x₀ ≤ 0` instead, where the
  `i = 0` term of `dω` integrates to `+ g₀(0, t)`.
- `IsChart` asks `IsOpenVec Vc`, so a chart with boundary is its own class,
  `IsHalfChart`, and every form and integral file still sits on `IsChart`.
- Smooth means a local extension (`IsSmoothHalf`), weaker than Michor's one
  extension on a neighbourhood of the domain (`issmoothhalf_restrict`).
- `HasHalfJacobian` asks only a differentiable map agreeing on `A` near the
  point, and the agreement is on a ball, so `hashalfjacobian_compose` needs
  no open preimage.

**Decisions (b).** `boundary_index` is `{i : I & {p : boundary_space & Uc i p.1}}`,
since `ψ'` lands in the subtype and needs a value off its domain; a chart not
meeting the boundary is not an index. `fdrop` and `fprepend 0` are the two
coordinate changes (`BoundaryChart`).

**Decisions (c).** `IsOrientedHalfAtlas` quantifies over every Jacobian
(`HasHalfJacobian`), so an instance needs no choice of one. `det_first_row`
goes through `alternating_det` on the rows after the first, transposed; no
permutation is split. `boundary_jacobian_rest` compares by `limit_eq_frequent`
along the slice, as `transition_jacobian` is a derivative on an open set of
`Rⁿ`. The theorem holds for every `n`, but for `n = 0` it says nothing
(`isorientedatlas_dim_zero`): `[0, 1]` has no atlas of charts into `x₀ ≤ 0` with
positive Jacobians, since the two ends need opposite signs, and the boundary
points of a `1`-manifold carry no recorded sign. For `n.+1 ≥ 2` a chart can be
reflected in another coordinate. So Stokes in dimension `1` covers only
manifolds with such an atlas, not `[0, 1]`.

## Manifolds with boundary (c1)

Continues "Manifolds with boundary", after (c).

**Statements.** Michor (2008):

- 10.8, p. 128 (text): a manifold with boundary is an equivalence class
  of atlases with charts into the half-space, and its boundary does not
  depend on the chart.
- F1. Lemma 10.10, p. 129 (rendered): an oriented manifold with boundary
  has a canonical induced orientation on `∂M`. The proof shows that the
  restriction of one oriented atlas is oriented, with `λ > 0`.
  "Canonical" is read here as: two oriented atlases with boundary of one
  smooth structure and one orientation induce one orientation of `∂M`.
- F2. The boundary of two compatible atlases is one set.
- F3. A corollary: the integral over `∂M` does not depend on the oriented
  atlas with boundary.

**Route.**

1. Put the two atlases side by side as one atlas indexed by `I + J`
   (L1). The cross transitions are smooth in both directions
   (`IsHalfCompatible`), so the sum is an atlas with boundary (L2). With
   co-orientation, it is oriented (L3).
2. F2 (L4): `HalfBoundary.boundary_point_chart`, applied to the sum
   atlas, says that whether a point is a boundary point does not depend
   on the chart. Each atlas's charts are charts of the sum.
3. Define `boundary_compare` as the identity on points (L5).
4. L6 and L7 need no new analysis. Read the charts of each atlas as
   charts of the sum. A boundary transition between an `inl` chart and
   an `inr` chart is then a transition of the boundary atlas of the sum:
   - it is smooth by `BoundaryAtlas.issmoothatlas_boundary` on the sum;
   - its Jacobian has positive determinant by
     `BoundaryOrientation.isorientedatlas_boundary` on the sum, given L3.

   Transport along the equivalence of `boundary_space`s from L4.
5. F3: apply `DiffeoManifoldIntegral.manifold_integral_pullback` with
   `F = boundary_compare`, `G` the comparison back, and L6–L7. The
   boundary has the topology `Topology/Subspace.istopology_sub` and the
   instances `ishausdorff_boundary` and `issecondcountable_boundary`, set
   up as `StokesManifold` sets them up. F3 is not typechecked; it is that
   theorem's statement at these arguments.

**Lemmas in build order.**

L1. The sum of two atlases with boundary, and their compatibility.

```coq
  Context `{Funext} {M : Type} `{Open M} {n : nat} {I J : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    (Uc' : J -> M -> HProp) (phi' : J -> M -> fvec (R := R) n.+1)
    (psi' : J -> fvec (R := R) n.+1 -> M) (Vc' : J -> fvec (R := R) n.+1 -> HProp).

  Definition sum_Uc : I + J -> M -> HProp := fun k => match k with inl i => Uc i | inr j => Uc' j end.
  Definition sum_phi : I + J -> M -> fvec (R := R) n.+1
    := fun k => match k with inl i => phi i | inr j => phi' j end.
  Definition sum_psi : I + J -> fvec (R := R) n.+1 -> M
    := fun k => match k with inl i => psi i | inr j => psi' j end.
  Definition sum_Vc : I + J -> fvec (R := R) n.+1 -> HProp
    := fun k => match k with inl i => Vc i | inr j => Vc' j end.

  Example sum_phi_inr (j : J) (x : M) : sum_phi (inr j) x = phi' j x := idpath.

  Definition IsHalfCompatible : Type
    := prod (forall i j, IsSmoothHalf (Vc i ⊓ preimage (psi i) (Uc' j)) (fun y => phi' j (psi i y)))
            (forall j i, IsSmoothHalf (Vc' j ⊓ preimage (psi' j) (Uc i)) (fun y => phi i (psi' j y))).

  Definition IsHalfCoOriented : Type
    := prod (forall i j y, (Vc i ⊓ preimage (psi i) (Uc' j)) y
               -> forall D, HasHalfJacobian (Vc i ⊓ preimage (psi i) (Uc' j))
                              (fun z => phi' j (psi i z)) y D -> 0 < det D)
            (forall j i y, (Vc' j ⊓ preimage (psi' j) (Uc i)) y
               -> forall D, HasHalfJacobian (Vc' j ⊓ preimage (psi' j) (Uc i))
                              (fun z => phi i (psi' j z)) y D -> 0 < det D).
```

L2. The sum is an atlas with boundary. Then
`Context `{!IsHalfAtlas Uc phi psi Vc} `{!IsHalfAtlas Uc' phi' psi' Vc'}`.

```coq
  Lemma ishalfatlas_sum (hc : IsHalfCompatible) : IsHalfAtlas sum_Uc sum_phi sum_psi sum_Vc.
```

L3. With co-orientation, the sum is oriented.

```coq
  Lemma isorientedhalfatlas_sum (hc : IsHalfCompatible)
    (ho : IsOrientedHalfAtlas Uc phi psi Vc) (ho' : IsOrientedHalfAtlas Uc' phi' psi' Vc')
    (hx : IsHalfCoOriented)
    : IsOrientedHalfAtlas sum_Uc sum_phi sum_psi sum_Vc.
```

L4. F2: one boundary.

```coq
  Theorem boundary_point_compatible (hc : IsHalfCompatible) (x : M)
    : boundary_point Uc phi x <-> boundary_point Uc' phi' x.
```

L5. The comparison of the two boundaries. Context: `ExcludedMiddle`,
`Univalence`, `Open M`, both atlases with boundary, and
`hc : IsHalfCompatible Uc phi psi Vc Uc' phi' psi' Vc'`.

```coq
  Definition boundary_compare : boundary_space Uc phi -> boundary_space Uc' phi'
    := fun p => (p.1; fst (boundary_point_compatible Uc phi psi Vc Uc' phi' psi' Vc' hc p.1) p.2).

  Example boundary_compare_at (p : boundary_space Uc phi) : (boundary_compare p).1 = p.1
    := idpath.
```

L6. It is smooth between the two boundary atlases.

```coq
  Theorem issmoothmap_boundary_compare
    : IsSmoothMap (boundary_psi Uc phi psi Vc) (boundary_cod Uc phi Vc)
        (boundary_dom Uc' phi') (boundary_phi Uc' phi') boundary_compare.
```

L7. F1: it preserves the induced orientations.

```coq
  Theorem isorientationpreserving_boundary_compare
    (ho : IsOrientedHalfAtlas Uc phi psi Vc) (ho' : IsOrientedHalfAtlas Uc' phi' psi' Vc')
    (hx : IsHalfCoOriented Uc phi psi Vc Uc' phi' psi' Vc')
    : IsOrientationPreserving (boundary_dom Uc phi) (boundary_phi Uc phi)
        (boundary_psi Uc phi psi Vc) (boundary_cod Uc phi Vc)
        (boundary_dom Uc' phi') (boundary_phi Uc' phi')
        (boundary_psi Uc' phi' psi' Vc') (boundary_cod Uc' phi' Vc')
        boundary_compare issmoothmap_boundary_compare.
```

**Already in Quince.**

- Half-space charts and atlases:
  - `Differential/HalfAtlas.v`: `IsHalfAtlas`.
  - `Differential/HalfSpace.v`: `IsSmoothHalf`.
  - `Differential/HalfJacobian.v`: `HasHalfJacobian`,
    `hashalfjacobian_unique`.
  - `Differential/HalfOrientation.v`: `IsOrientedHalfAtlas`.
- The boundary as a manifold:
  - `Differential/HalfBoundary.v`: `boundary_point`, `boundary_point_chart`,
    and `half_inverse_boundary`, which is generic.
  - `Differential/BoundaryChart.v`: `boundary_space`, `boundary_index`,
    `boundary_dom`, `boundary_phi`, `boundary_psi`, `boundary_cod`.
  - `Differential/BoundaryAtlas.v`: `issmoothatlas_boundary`,
    `ishausdorff_boundary`, `issecondcountable_boundary`.
  - `Differential/BoundaryOrientation.v`: `isorientedatlas_boundary`,
    `boundary_jacobian_rest`.
- Maps and integrals:
  - `Differential/CrossChart.v`: `IsOrientationPreserving`.
  - `Differential/DiffeoManifoldIntegral.v`: `manifold_integral_pullback`.

Quince lacks two things: any statement relating two atlases with
boundary, and the comparison map.

**Obstacles.**

- `boundary_space` of the sum atlas is a different type from that of
  each atlas. L4 gives an equivalence, and L6–L7 need a transport across
  it.
- Pitfalls ("Instance search: searches that do not end", the entry of
  2026-11-05): `unfold IsOrientationPreserving. exact _.` does not return.
  Prove L7 by giving the positivity proof directly.
- In dimension 1 (`n = 0`) the hypotheses of L3 and L7 cannot all hold
  for `[0, 1]`; see the fault under Stokes (c5). The lemmas are true
  there but say nothing about `[0, 1]`.
- Constructive steps: none beyond those of `HalfBoundary` and
  `BoundaryOrientation`.

**Split.**

- (c1a): L1–L4, the sum atlas and the boundary of a smooth structure,
  following Michor 10.8, p. 128.
- (c1b): L5–L7 and F3, following Lemma 10.10, p. 129.

**Faults in the source.** None in 10.10 for `m ≥ 2`. For `m = 1`, see
Stokes (c5).

**Checked against.** Michor, *Topics in Differential Geometry*, p. 128 (page
text), p. 129 (rendered pages). Pages are printed pages: Lebl's equal the
PDF's, Sjamaar's (revised edition, 2017) are PDF − 6, Michor's (2008,
author's PDF) are PDF − 10. The Quince declarations named were found by `git
grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Stokes's theorem on compact oriented manifolds with boundary

**Statements.**

- Sjamaar, revised 2017 edition, Theorem 9.9, p. 119 (text and rendered
  page): for an `(n-1)`-form `α` with compact support on an oriented
  `n`-manifold with boundary `M`, with the induced orientation on `∂M`,
  `∫_M dα = ∫_{∂M} α`. Sjamaar's manifolds lie in some `R^N`
  (Definition 9.1, p. 113), and the integral is defined through a
  partition of unity and parametrizations (formula 9.1, p. 119). Step 1
  of the proof: on the half-space `Hⁿ = {t_n ≥ 0}`,
  `∫_{Hⁿ} dα = (-1)ⁿ ∫ g_n(t₁, …, t_{n-1}, 0) dt` for
  `α = Σ gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_n`.
- Sjamaar, section 9.3, pp. 120–121: Gauss's divergence theorem as the case
  `α = ∗(F · dx)`, with `dα = div(F) dx₁ ⋯ dx_n`.
- Michor, *Topics in Differential Geometry*, 10.11, p. 129 (text and
  rendered page): for an oriented `m`-manifold with boundary and an
  `(m-1)`-form with compact support, `∫_M dω = ∫_{∂M} i*ω`; the proof
  splits `ω` by a partition of unity subordinate to an oriented atlas.
  Lemma 10.10, p. 129: the boundary of an oriented manifold with
  boundary carries an induced orientation.

Lee, chapter 16, was not read (closed).

**Route.** Sjamaar's proof has two steps, step 1 on p. 119 and step 2 on p. 120
(rendered). The list below takes step 2's display apart: item 2 is its third
equality, item 3 the rest.

1. The half-space: for a compactly supported `C¹` `n`-form on
   `R^{n+1}`, integrate each term `(-1)ⁱ ∂ᵢgᵢ` in its own coordinate
   first (section 13's permutation and iterated-integral lemmas, as in
   the chains row). For `i` other than the last, FTC over a box outside
   the support gives `0`; for the last, it gives `-gₙ` at `t_last = 0`.
   With indices from `0` on `R^{n+1}` this is
   `-(fin_sign fin_last) ∫ gₙ(t, 0)`. The interior case (`stokes_compact_support`)
   is the same computation with every term `0`.
2. One chart: a form supported in one oriented chart pulls back to a
   compactly supported form on `Vc` or on `Vc ∩ H`; the forms row's
   `pullback_ext_deriv` and step 1.
3. Partitions of unity: `Σ_α φ_α ω = ω` and `Σ_α d(φ_α ω) = dω`, finite
   on the compact support; the integral is independent of the chart
   choices by the change of variables row with positive Jacobian
   determinants.

**Decisions (a).** The half-space is Michor's `x₀ ≤ 0`, as in the manifolds with
boundary rows, so `stokes_halfspace` carries no sign: its right side is
`∫ w(0, t)` on `e₁, …, eₙ`, the term `i = 0` of `stokes_box`, as `(-1)⁰ = 1`.
`HasCompactSupport` is vanishing off a box `[-r, r]`ⁿ⁺¹; the proof takes the
larger box of side `|r| + 1`, since `w` vanishes on a neighbourhood of a point
off it, and so do the partials (`partial_vanishes`). Measurability of the
half-space is not needed: under the indicators the integrand equals a box's.

**Decisions (b), landed 2026-11-05.** `stokes_half_chart` holds for `Vc` with
`IsOpenHalf`, a reading `a : form n.+1 n` and `IsHalfExtDeriv Vc a Da`, when `a`
vanishes on `Vc` off `|x - c|² ≤ s`, and on `|x - c|² < r` one form `F` on an open
`W` extends `a` and the half-space part of that ball lies in `Vc`. Its radii are
squared, as `IsOpenHalf`'s are. The hint's other route, gluing local extensions
over a compact support by a partition of unity on `R`ⁿ⁺¹, was not taken: (c)'s
partition can be made fine enough that each piece lies in one such ball, so one
cut-off (`FormCutoff.cut_form`) does it. `Da` is a hypothesis fixed on `Vc` by
`ishalfextderiv_unique`; at a boundary point the partial along `e₀` is one-sided
(`HalfJacobian.rpartial_half_unique`, which `hashalfjacobian_unique` now follows
from). Orientation plays no part in one chart. Still open for (c): no form or
integral file sits on `IsHalfChart`, `manifold_form psi Vc` and the partition of
unity are on `IsSmoothAtlas`, and `chart_bump` asks a closed ball inside `Vc`.

**Decisions (c1), landed 2026-11-05.** A form on an atlas with boundary is a family
of readings (`HalfForm.half_form`), not a field on a tangent space: `manifold_form`
needs `tangent_space`, whose smooth functions are `IsSmoothOn (Vc i)` on open `Vc i`,
and the integral and Stokes's theorem read only charts. `IsHalfForm` relates two
readings through every `HasHalfJacobian` of the transition, so no Jacobian function is
chosen. Smooth means coefficient-smooth on an open neighbourhood
(`IsSmoothHalfForm`, `IsHalfSmoothAt`), so multiples are closed and
`ChartExtDeriv.form_family` gives the `P` that `IsHalfExtension` asks. The
partition (`half_partition_on`) is finite on a compact set, from plateaus and
`half_sweep`, so it needs neither a countable base nor `HasTrChoice`; `Sel` is the
caller's condition on a half-ball, which is how (c4) makes each piece lie where one
extension serves. A half-open set is a hull cut by the half-space
(`half_hull`, `half_hull_half`), which compactness and measurability both ask.

**Decisions (c2), landed 2026-11-05.** `half_chart_integral` integrates over
`half_interior (Vc i)`, the part with `x₀ < 0`, not over `Vc i`: the reading is continuous
on that open set, so measurable (`measurable_half_top`), and `integral_diffeo` applies to
the transition between interiors (`half_transition_diffeo`) with no null set in sight. Its
Jacobians exist merely, and the goal is a path in `R`, so they are not chosen as a function.
Integrability is by a bound on a compact set (`compact_bound_local`), since
`integrable_rind_compact` asks a compact set inside an open one, which a support touching
the boundary is not. (c4) must pay for this once: `stokes_half_chart` has `rind Vc`, so it
needs `x₀ = 0` null for `lebesgue_vec`, by `lebesgue_vec_box` and a countable union of
boxes, then `IntegralAE.integral_ae_eq`; no such lemma exists yet. `half_integral` needs
no countable base, as `half_partition_exists` does not.

**Decisions (c3), landed 2026-11-05.** `half_ext_deriv` sits on a reading, not an atlas
(`IsSmoothHalfReading`), because (c4) needs it for cut-offs of one chart's reading too. Its value
is the one every extension gives, so the extension is under a truncation and nothing is chosen.
`half_d_transition` has the extension `G` of the transition and takes `G*` of an extension of the
reading in `j` as an extension of the reading in `i`, on a ball small enough that `Vc i` is the
overlap there; `pullback_ext_deriv_on` does the rest. `boundary_form` is a `manifold_form`, built as
`mform_d` is: the value is the one every boundary chart gives, on `tangent_space_chart`'s components.
So the boundary integral is `manifold_integral`, which needs `IsSecondCountable M` and an `IsHSet`
index (so `IsHSet M`, `IsHSet I`). **For (c4):** a bump of `half_partition_on` is a product of plateaus
from other charts, so read in one chart it is only locally a restriction: `Sel` cannot give one
extension of `ρ w` on a half-ball, and `stokes_half_chart` needs one. Split `ρ w` once more in its own
chart by plateaus on `R`ⁿ⁺¹, which are smooth everywhere, so each piece has the one extension.

**Decisions (c4), landed 2026-11-05.** The sum is taken twice. `stokes_half_reading` splits a
reading in one chart by plateaus (`stokes_reading_ball`), and `stokes_manifold` splits `w` over a
finite partition (`stokes_partial_sum`), so each piece of the second is a case of the first
(`stokes_one_chart`). A chart with no boundary point is the same theorem with both sides `0`: the
slice `{t | Vc i (0, t)}` is empty there. `half_chart_integral` is over `half_interior`, and
`stokes_half_chart` over `Vc`; `HalfNull` joins them, as `x₀ = 0` is null. The compactness of
`K ∩ ∂M` for the boundary's support is `Topology/Subspace.compact_sub_closed`, which now resizes
(`PropResizing`), since the cover's index holds predicates on the subspace.
`StokesFor w` holds the statement for every proof about `w`, so that induction on the list need not
carry the proofs. The two sides meet at one instance of `integral` only since
`integral_lebesgue_vec_translate` and `_permute` read their map through
`measurable_vec_map_change`: before that, Stokes on a box put the `n`-dimensional integral's
σ-algebra above `lebesgue_vec`'s, and the change of variables under `manifold_integral` put it below.

**Lemmas in build order.** The manifold statement is not given in Rocq. A shape
that fits the rows above: a form on `M` as a family `w : I -> form n k` of chart
representatives with `w i = pullback (φⱼ ∘ ψᵢ) (Tᵢⱼ) (w j)` on overlaps, as
`Differential/ManifoldForm` has it, and `∫_M w := Σᵢ ∫_{Vcᵢ} ψᵢ*(ρᵢ w)` for a
partition of unity `ρ`, as `Differential/ManifoldIntegral` has it.

**Already in Quince.**

- `Analysis/FTC.FTC_Riemann`; `Measure/Integrable.integral`;
  `Measure/IndicatorReal.rind`; `Topology/CompactBox.vec_box`;
  `LinearAlgebra/Determinant.det`.
- From the rows above, once landed: `pullback_ext_deriv`,
  `lintegral_diffeo`, `smooth_partition_of_unity`, the chains row's
  `stokes_unit_cube` (whose proof step 1 repeats on a half-space).

**Obstacles.**

- Scope: forms on manifolds, orientations and manifolds with boundary have
  landed; the integral of a top form sits on `IsChart`, not `IsHalfChart`.
- Sjamaar's theorem is for compactly supported forms on any oriented
  manifold with boundary; the row's "compact" manifolds are the case
  where every form has compact support.
- The divergence theorem needs the Hodge star or a unit normal (Sjamaar
  section 2.4, "The Hodge star operator", and section 8.3, "Volume
  forms"), also in no row; on a box it is the chains row's corollary.
- Choice and `ExcludedMiddle` as in the partitions of unity.

**Split.** (a) step 1, half-space and interior (landed 2026-11-05); (b) step 2's
third equality, one chart (landed 2026-11-05); the rest of step 2, split 2026-11-05 as
no form or integral sat on `IsHalfChart`: (c1) forms and partitions on an atlas with
boundary (landed 2026-11-05), (c2) the integral (landed 2026-11-05), (c3) `d` and the
restriction to the boundary (landed 2026-11-05), (c4) the theorem (landed 2026-11-05); the divergence theorem its own row, needing the Hodge star
or a unit normal.

**Checked against.** Sjamaar, revised 2017 edition, pp. 113, 119, 120–121
(text; pp. 119 and 120 rendered); Michor, author's PDF, p. 129 (text and rendered
page); Lee not read; the statements typechecked at `05b6a89`.

## Stokes's theorem on manifolds with boundary (c5)

Continues "Stokes's theorem on compact oriented manifolds with boundary",
after (c4).

**Statements.**

- F1. Michor (2008), 10.11, pp. 129–130 (p. 129 rendered, p. 130 text),
  on his manifolds of 10.8, p. 128 (text): second countable, metrizable,
  with an equivalence class of atlases. For a compactly supported
  `(m − 1)`-form, `∫_M dω = ∫_{∂M} i*ω = ∫_{∂M} ω`. On the class, this
  says that both sides do not depend on the oriented atlas with
  boundary, and that `stokes_manifold` holds on any one of them.
- F2. Dimension 1. For an oriented 1-manifold `M` with boundary and a
  compactly supported function `f`, `∫_M df = Σ_{p ∈ ∂M} ε(p) f(p)`,
  with `ε(p) = ±1` the induced orientation. This follows Sjamaar (2017):
  - section 8.2, p. 104 (text): "An orientation of a point is a sign";
  - p. 116 (text): the induced orientation of the boundary, outward normal
    first; Example 9.6, p. 117 (text), applies it to the half-space;
  - Theorem 9.9, p. 119 (text): Stokes for every `n`.

**Route (F1).**

1. L1: the integral on an atlas with boundary does not depend on the
   atlas in one co-oriented class. Run the proof of
   `DiffeoManifoldIntegral.manifold_integral_atlas` on half atlases,
   through the sum atlas of MwB (c1) L2–L3. Read both partitions as
   partitions of the sum, and compare by `HalfIntegral.half_integral_eq`
   on the sum.
2. L2: related forms have related `half_d`. By
   `HalfAtlasExtDeriv.half_d_transition` on the sum atlas, the cross
   transition is one of its transitions.
3. L3: related forms have one boundary form, through
   `boundary_compare`. Compare readings with
   `BoundaryForm.chart_form_boundary_form` in a boundary chart of the sum.
4. F1 is `StokesManifold.stokes_manifold` on any one atlas, with the left
   side moved by L1–L2 and the right side by L3 and MwB (c1) F3.

**Route (F2).** This needs a definition first: an orientation of a
0-manifold as a sign at each point, and the boundary orientation of a
1-manifold, `ε(p) = +1` where the chart's `x₀ ≤ 0` side is inside `M`
and the chart preserves orientation, and `−1` otherwise. Quince's
`IsOrientedHalfAtlas` cannot express this, because no chart at `0` of
`[0, 1]` into `x₀ ≤ 0` preserves orientation. The statement could be
about an oriented atlas without boundary on the interior together with
half charts that may reverse orientation. The proof is the
one-dimensional case of `StokesHalf.stokes_halfspace`, with signs, by a
partition.

**Lemmas in build order.** Context for L1–L3: `ExcludedMiddle`,
`PropResizing`, `Univalence`, `HasTrChoice 0 nat`, `IsTopology M`,
`IsHausdorff M`, two atlases with boundary, and
`hc : IsHalfCompatible Uc phi psi Vc Uc' phi' psi' Vc'` from MwB (c1).

L0. Two half forms read one form in the two atlases.

```coq
  Definition IsHalfFormRelated {k : nat} (w : half_form (I := I) (n := n) k)
    (w' : half_form (I := J) (n := n) k) : Type
    := forall i j y, (Vc i ⊓ preimage (psi i) (Uc' j)) y
       -> forall D, HasHalfJacobian (Vc i ⊓ preimage (psi i) (Uc' j)) (fun z => phi' j (psi i z)) y D
       -> forall v : Fin k -> fvec (R := R) n.+1,
          w i y v = w' j (phi' j (psi i y)) (fun a => matrix_apply D (v a)).
```

L1. One integral on a co-oriented class.

```coq
  Theorem half_integral_atlas (w : half_form (I := I) (n := n) n.+1)
    (w' : half_form (I := J) (n := n) n.+1) (hr : IsHalfFormRelated w w')
    (hw : IsHalfForm Uc phi psi Vc w) (hs : IsSmoothHalfForm Vc w)
    (hcs : IsCompactlySupportedHalf psi Vc w) (ho : IsOrientedHalfAtlas Uc phi psi Vc)
    (hw' : IsHalfForm Uc' phi' psi' Vc' w') (hs' : IsSmoothHalfForm Vc' w')
    (hcs' : IsCompactlySupportedHalf psi' Vc' w') (ho' : IsOrientedHalfAtlas Uc' phi' psi' Vc')
    (hx : IsHalfCoOriented Uc phi psi Vc Uc' phi' psi' Vc')
    : half_integral Uc phi psi Vc w hw hs hcs ho = half_integral Uc' phi' psi' Vc' w' hw' hs' hcs' ho'.
```

L2. `d` commutes with the change of atlas.

```coq
  Theorem half_d_related {k : nat} (w : half_form (I := I) (n := n) k)
    (w' : half_form (I := J) (n := n) k) (hr : IsHalfFormRelated w w')
    (hs : IsSmoothHalfForm Vc w) (hs' : IsSmoothHalfForm Vc' w')
    : IsHalfFormRelated (half_d Uc phi psi Vc w hs) (half_d Uc' phi' psi' Vc' w' hs').
```

L3. One boundary form.

```coq
  Theorem boundary_form_related {k : nat} (w : half_form (I := I) (n := n) k)
    (w' : half_form (I := J) (n := n) k) (hr : IsHalfFormRelated w w')
    (hw : IsHalfForm Uc phi psi Vc w) (hw' : IsHalfForm Uc' phi' psi' Vc' w')
    (p : boundary_space Uc phi) (X : Fin k -> tangent_space (boundary_psi Uc phi psi Vc)
                                                (boundary_cod Uc phi Vc) p)
    : mform_pullback (boundary_dom Uc phi) (boundary_phi Uc phi) (boundary_psi Uc phi psi Vc)
        (boundary_cod Uc phi Vc) (boundary_dom Uc' phi') (boundary_phi Uc' phi')
        (boundary_psi Uc' phi' psi' Vc') (boundary_cod Uc' phi' Vc')
        (boundary_compare Uc phi psi Vc Uc' phi' psi' Vc' hc)
        (issmoothmap_boundary_compare Uc phi psi Vc Uc' phi' psi' Vc' hc)
        (boundary_form Uc' phi' psi' Vc' w' hw') p X
      = boundary_form Uc phi psi Vc w hw p X.
```

L4. F2, as mathematics, not typechecked. For `M` a Hausdorff space with
an atlas of charts into `x₀ ≤ 0` of dimension 1, an orientation `o` of
the interior, the induced sign `ε` on `∂M`, and `f` smooth with compact
support: `∫_M df = Σ_{p ∈ ∂M ∩ supp f} ε(p) f(p)`. Quince has no
definition yet of an orientation of a 1-manifold with boundary that
admits `[0, 1]`, or of a signed sum over a 0-manifold, to state it
against.

**Already in Quince.**

- `Differential/StokesManifold.v`: `stokes_manifold`, `StokesFor`,
  `stokes_one_chart`, `stokes_partial_sum`.
- `Differential/HalfIntegral.v`: `half_integral`, `half_integral_eq`.
- `Differential/HalfForm.v`: `half_form`, `IsHalfForm`,
  `IsSmoothHalfForm`, `IsCompactlySupportedHalf`.
- `Differential/HalfAtlasExtDeriv.v`: `half_d`, `half_d_transition`.
- `Differential/BoundaryForm.v`: `boundary_form`,
  `chart_form_boundary_form`.
- `Differential/HalfPartition.v`: `half_partition_on`.
- `Differential/BoundaryOrientation.v`: `isorientedatlas_dim_zero`.
- `Differential/StokesHalf.v`: `stokes_halfspace`.

Quince lacks three things:

- everything relating two atlases with boundary (MwB (c1), then L1–L3);
- for F1 as Michor states it, Urysohn's metrization theorem (Smooth
  manifolds (a3));
- for F2, a signed boundary orientation.

**Obstacles.**

- Metrizability. Quince's manifolds are Hausdorff with a countable base.
  Michor's "second countable metrizable" is the same class only through
  Urysohn's metrization theorem (Smooth manifolds (a3), absent). F1 can
  be stated and proved now on Hausdorff second countable spaces. The
  block on (a3) affects only the identification with Michor's
  hypothesis.
- `IsOrientedHalfAtlas` quantifies over every half Jacobian, so in
  dimension 1 it rules out `[0, 1]`. F2 needs a separate definition. Do
  not weaken `IsOrientedHalfAtlas`, which (c)–(c4) use.
- Pitfalls: "Instance search: searches that do not end" (orientation
  preservation; `Open` on boundary spaces), and "Universes: measures and
  σ-algebras" for L1's integrals.

**Split.**

- (c5a): L0–L1, following Michor 10.3 and 10.7 through 10.8, pp. 125–128;
  needs MwB (c1a).
- (c5b): L2–L3 and F1, following 10.11, pp. 129–130; needs MwB (c1b).
- (c5c): L4, the signed orientation and F2, following Sjamaar 8.2,
  p. 104, pp. 116–117, and 9.9, p. 119.

**Faults in the source.** Michor's Lemma 10.10, p. 129 (rendered), and
so his 10.11 proof, fail for `m = 1`. The proof starts from "an oriented
atlas" with charts into `x₀ ≤ 0`, and `[0, 1]` has none:

- a chart at `0` must reverse orientation (`x ↦ −x`);
- a chart at `1` must preserve it (`x ↦ x − 1`);
- their transition then has derivative `−1` on the overlap.

I checked this by hand. Since the interior is connected, no choice of
charts avoids such a transition. The boundary signs of F2 are then not
produced. Quince's (c) row already says "empty in dimension 1". The row
text of (c5) states the fault correctly.

**Checked against.** Michor, *Topics in Differential Geometry*, pp. 129–130
(rendered pages), p. 128 (page text); Sjamaar, *Manifolds and Differential
Forms*, pp. 104, 116–117, 119 (page text). Pages are printed pages: Lebl's
equal the PDF's, Sjamaar's (revised edition, 2017) are PDF − 6, Michor's
(2008, author's PDF) are PDF − 10. The Quince declarations named were found
by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## Vector fields on manifolds

New material. It sits beside "The Frobenius theorem" and uses Smooth
manifolds (d4) (`VectorField`).

**Statements.** Michor (2008):

- 3.3, p. 22 (text): vector fields are the derivations of `C^∞(M)`.
  Quince's `vector_field` is defined that way.
- F1. 3.4, pp. 22–23. The bracket `[X, Y] = X ∘ Y − Y ∘ X` is defined on
  p. 22 (text). The Theorem, p. 23 (rendered), gives:
  - `[X, Y] = −[Y, X]`;
  - `[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]`;
  - `[fX, Y] = f[X, Y] − (Yf)X`;
  - `[X, fY] = f[X, Y] + (Xf)Y`.
- F2. 3.5, p. 23 (rendered): an integral curve is `c'(t) = X(c(t))` for
  all `t ∈ J`.
- F3. Lemma 3.6, p. 23 (rendered): for each `x` there is an open
  interval `Jₓ ∋ 0` and an integral curve with `cₓ(0) = x`, unique if
  `Jₓ` is maximal.
- F4. 3.7, pp. 24–25 (text): the maximal flow `Fl^X` is smooth on an
  open domain `D(X) ⊃ 0 × M`. `Fl(t + s, x) = Fl(t, Fl(s, x))` holds in
  this sense: if the right side exists, the left side exists and they are
  equal. L11 is that clause.
- F5. 3.12, p. 27 (text): `L_X f = d/dt|₀ (Fl^X_t)* f = X f`. 3.13,
  p. 27, with its proof continuing on p. 28 (text): `L_X Y = [X, Y]`.

**Route.**

1. (a) The bracket: `f ↦ X(Yf) − Y(Xf)` is smooth and a derivation. The
   second-order terms cancel pointwise from the derivation law of `X`
   and `Y` on `Yf`, `Xf` and `fg`. The four laws are equalities of
   derivations, so prove them by `VectorField.path_vector_field` and
   `ring_paths`.
2. (b) Integral curves. Read `X` in a chart through
   `VectorField.vector_field_chart`, which gives a smooth field on
   `Vc i`.
   - Forward existence: `PicardLindelof.picard_lindelof`, with the
     Lipschitz bound from `MeanValueIneq.lipschitz_near` on a closed ball
     inside `Vc i`.
     (2026-11-20: `picard_lindelof` needs `f` continuous on all of
     `R × Rⁿ`, which the chart field is not; use section 23's
     `PicardBox.picard_lindelof_box`, which reads `f` on a box only and is
     two-sided, so the reversal below is not needed for existence, and
     (g2a3) for uniqueness near a point. The coefficients of `X` in a chart
     are not shown smooth anywhere yet: `vector_field_chart` is pointwise.
     Without a bump equal to `1` near a point, `X(Yⱼ) = (yⱼ − cⱼ) X β + β aⱼ`
     for `Yⱼ = β (yⱼ − cⱼ)` gives `aⱼ` as a quotient by `β`, Lipschitz
     where `β ≥ β(c)/2`.)
   - Backward time: solve for `−X` forward and reverse. At `0` both
     one-sided derivatives equal `X(p)`, so the glued curve is derivable.
     This avoids section 23's backward row (g2a).
   - Uniqueness on an interval: the set where two curves agree is closed
     (Hausdorff) and open (`PicardUnique.ivp_unique` in a chart), and an
     interval is connected.
3. (c) Flows. Section 23's (g4) has the flow on `R`ⁿ and its group law.
   On `M`, glue the chart flows by uniqueness, as in Michor's proof of
   3.7, pp. 24–25. Smoothness of `Fl` in `(t, x)` needs section 23's
   (g3b4) and its higher-order versions; the group law (L11) does not.
4. (d) Lie derivative. `L_X f = X f` (3.12) follows from the definition
   of an integral curve; L12 is the `t = 0` case. `L_X Y = [X, Y]` (3.13)
   needs `Fl` smooth in `x` and the tangent map of `Fl_t`, so it comes
   after (c).

**Lemmas in build order.** Context: `ExcludedMiddle`, `Funext`,
`Open M`, a smooth atlas; `VF := vector_field psi Vc`,
`SF := smooth_function psi Vc`.

L1. A difference of smooth functions is smooth.

```coq
  Lemma issmoothfunction_sub (f g : M -> R) (hf : IsSmoothFunction psi Vc f)
    (hg : IsSmoothFunction psi Vc g) : IsSmoothFunction psi Vc (fun x => f x - g x).
```

L2. The bracket, `[X, Y] f = X(Yf) − Y(Xf)`.

```coq
  Definition vector_field_bracket_fun (X Y : VF) (f : SF) : SF
    := (fun x => (X.1 (Y.1 f)).1 x - (Y.1 (X.1 f)).1 x;
        issmoothfunction_sub _ _ (X.1 (Y.1 f)).2 (Y.1 (X.1 f)).2).

  Lemma isvectorfield_vector_field_bracket (X Y : VF) : IsVectorField psi Vc (vector_field_bracket_fun X Y).

  Definition vector_field_bracket (X Y : VF) : VF := (vector_field_bracket_fun X Y; isvectorfield_vector_field_bracket X Y).

  Example vector_field_bracket_apply (X Y : VF) (f : SF) (x : M)
    : ((vector_field_bracket X Y).1 f).1 x = (X.1 (Y.1 f)).1 x - (Y.1 (X.1 f)).1 x
    := idpath.

  Example vector_field_bracket_zero_r (X : VF) (f : SF) (x : M)
    : ((vector_field_bracket X (vector_field_zero Uc phi psi Vc)).1 f).1 x = 0.
  Proof.
    change ((X.1 (smooth_const Uc phi psi Vc 0)).1 x - 0 = 0).
    rewrite (vector_field_const Uc phi psi Vc X 0 x). ring_paths.
  Qed.
```

L3. `[X, Y] = −[Y, X]`.

```coq
  Theorem vector_field_bracket_antisym (X Y : VF)
    : vector_field_bracket X Y = vector_field_neg Uc phi psi Vc (vector_field_bracket Y X).
```

L4. Jacobi, in Michor's form `[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]`.

```coq
  Theorem vector_field_bracket_jacobi (X Y Z : VF)
    : vector_field_bracket X (vector_field_bracket Y Z)
      = vector_field_plus Uc phi psi Vc (vector_field_bracket (vector_field_bracket X Y) Z) (vector_field_bracket Y (vector_field_bracket X Z)).
```

L5. `[hX, Y] = h[X, Y] − (Yh)X`.

```coq
  Theorem vector_field_bracket_mult_l (h : SF) (X Y : VF)
    : vector_field_bracket (vector_field_mult Uc phi psi Vc h X) Y
      = vector_field_plus Uc phi psi Vc (vector_field_mult Uc phi psi Vc h (vector_field_bracket X Y))
          (vector_field_neg Uc phi psi Vc (vector_field_mult Uc phi psi Vc (Y.1 h) X)).
```

L6. `[X, hY] = h[X, Y] + (Xh)Y`.

```coq
  Theorem vector_field_bracket_mult_r (h : SF) (X Y : VF)
    : vector_field_bracket X (vector_field_mult Uc phi psi Vc h Y)
      = vector_field_plus Uc phi psi Vc (vector_field_mult Uc phi psi Vc h (vector_field_bracket X Y))
          (vector_field_mult Uc phi psi Vc (X.1 h) Y).
```

L7. Integral curves (F2), through the derivation: for every smooth `f`,
`(f ∘ c)'(t) = (Xf)(c t)`.

```coq
  Definition IsIntegralCurve (X : VF) (a b : R) (c : R -> M) : Type
    := forall t, a < t -> t < b -> forall f : SF,
       derivable_pt_lim (fun s => f.1 (c s)) t ((X.1 f).1 (c t)).
```

L8. Uniqueness (F3), on a Hausdorff `M`.

```coq
  Theorem integral_curve_unique `{!IsHausdorff M} (X : VF) (a b t0 : R) (c d : R -> M)
    (hc : IsIntegralCurve X a b c) (hd : IsIntegralCurve X a b d)
    (h0 : a < t0) (h1 : t0 < b) (e : c t0 = d t0)
    : forall t, a < t -> t < b -> c t = d t.
```

L9. Existence (F3).

```coq
  Theorem integral_curve_exists (X : VF) (p : M)
    : merely {eps : R & {c : R -> M & prod (0 < eps) (prod (c 0 = p) (IsIntegralCurve X (- eps) eps c))}}.
```

L10. The maximal flow (F4, first half).

(2026-11-20: not used as written. Real-valued `alpha` and `omega` cannot
be satisfied by a complete field: for the zero field, integral curves
through `p` exist on every `(−n, n)`, so `omega p ≥ n` for all `n`.
`Differential/MaximalFlow` takes the domain as a predicate,
`flow_domain p t`, merely an integral curve through `p` at `0` on an
interval containing `t`, and `mflow` total, `p` off it; L11 is
`mflow_add`.)

```coq
  Definition IsMaximalFlow (X : VF) (alpha omega : M -> R) (Fl : R -> M -> M) : Type
    := forall p, prod (prod (alpha p < 0) (0 < omega p))
         (prod (Fl 0 p = p)
           (prod (IsIntegralCurve X (alpha p) (omega p) (fun t => Fl t p))
              (forall a b (c : R -> M), a < 0 -> 0 < b -> c 0 = p -> IsIntegralCurve X a b c
                 -> prod (prod (alpha p ≤ a) (b ≤ omega p))
                      (forall t, a < t -> t < b -> c t = Fl t p)))).
```

L11. The group law (F4).

```coq
  Theorem mflow_add `{!IsHausdorff M} (X : VF) (alpha omega : M -> R) (Fl : R -> M -> M)
    (hF : IsMaximalFlow X alpha omega Fl) (p : M) (s t : R)
    (hs : prod (alpha p < s) (s < omega p))
    (ht : prod (alpha (Fl s p) < t) (t < omega (Fl s p)))
    : prod (prod (alpha p < s + t) (s + t < omega p)) (Fl (s + t) p = Fl t (Fl s p)).
```

L12. A test: 3.12 at `t = 0`, `(f ∘ c)'(0) = (Xf)(c 0)`.

```coq
  Example lie_derivative_function (X : VF) (eps : R) (c : R -> M) (pe : 0 < eps)
    (hc : IsIntegralCurve X (- eps) eps c) (f : SF)
    : derivable_pt_lim (fun s => f.1 (c s)) 0 ((X.1 f).1 (c 0)).
  Proof. refine (hc 0 _ pe f). linarith. Qed.
```

L13. Existence of the maximal flow, and its smoothness and `L_X Y = [X, Y]`
(F4, F5): not typechecked. Smoothness of `Fl` on its open domain needs a
statement of smoothness on `R × M` with a variable domain, which
`CylinderAtlas`'s `M × R` atlas can carry only once it is shown second
countable (Smooth manifolds (e1)) and section 23's (g3b4) gives `C¹`
dependence. Write these after (c).

**Already in Quince.**

- `Differential/VectorField.v`: `vector_field`, `IsVectorField`,
  `vector_field_plus`, `vector_field_mult`, `vector_field_neg`,
  `vector_field_scale`, `vector_field_zero`, `vector_field_const`,
  `vector_field_chart`, `path_vector_field`, `IsSmoothSection`,
  `equiv_vector_field_section`.
- `Differential/Atlas.v`: `IsSmoothFunction`, `smooth_function`,
  `issmoothfunction_plus`, `issmoothfunction_mult`,
  `issmoothfunction_const`.
- `Differential/Tangent.v`: `smooth_const`, `path_smooth_function`.
- `Differential/PicardBounds.v`: `solves_ivp`.
- `Differential/PicardLindelof.v`: `picard_lindelof`.
- `Differential/PicardUnique.v`: `ivp_unique`.
- `Differential/PicardDependence.v`: `ivp_unique_lipschitz`.
- `Differential/MeanValueIneq.v`: `lipschitz_near`.

Quince lacks the following:

- the bracket and integral curves on a manifold;
- section 23's (g4), flows on `R`ⁿ, absent;
- section 23's (g3b4), `C¹` dependence, absent;
- for L13, Smooth manifolds (e1), absent.

**Obstacles.**

- L7 does not ask that `c` be continuous. On a Hausdorff manifold
  continuity should follow from L7 applied to chart bumps
  (`ChartBump.chart_bump`) and chart coordinates. This is an inference
  that I did not check. If the uniqueness proof needs continuity
  explicitly, add it to `IsIntegralCurve`.
- The uniqueness argument (closed and open in an interval) uses
  `ExcludedMiddle`, through a supremum.
- `integral_curve_exists` is stated with `merely`: the chart and the
  `ε` are chosen, and `picard_time` then gives a value.
- Names:
  - `lie_bracket` is not used, because the Frobenius hint proposes it
    for fields on `R`ⁿ;
  - `flow_add` is not used, because section 23's hint proposes it;
  - `mflow_add` is the manifold version.

**Split.**

- (a): L1–L6, following 3.4, pp. 22–23. Landed 2026-11-20 in
  `Differential/LieBracket`, with helpers `vector_field_lin`,
  `vector_field_sub`, `vector_field_leibniz` (a field on a smooth function
  equal pointwise to a combination or product, whatever its smoothness
  proof) and `vector_field_leibniz2`; L2's zero Example closes by
  `cring_paths`, and `vector_field_bracket_self` is added.
- (b): L7–L9 and L12, following 3.5–3.6, p. 23. Landed 2026-11-20 in
  `Differential/IntegralCurve` and `IntegralCurveExists`, over three new
  files: `CurveChain` (the chain rule along a curve, by Hadamard's lemma),
  `LipschitzC1` (a `C¹` map is Lipschitz on a ball, which is then a
  `PicardLocal` open region) and `ChartField` (the chart field
  `Fⱼ = (X Yⱼ − (yⱼ − cⱼ) X β) / β`, smooth on the ball, with
  `X f = Σⱼ Fⱼ ∂ⱼ(f ∘ ψ)`). Departures from route step 2: existence uses
  `picard_lindelof_local`, two-sided, so no reversal; uniqueness reads both
  curves in a chart at a meeting point (`chart_of_integral_curve`, by the
  quotient rule on `Yⱼ / β`) and uses `ivp_agree_near`, then
  `interval_induction` both ways, closing by a bump in one of two
  Hausdorff-separating open sets. The obstacle on continuity did not arise:
  positivity of a smooth function persists along an integral curve
  (`integral_curve_pos`), which is all the proof needs. `ishset_atlas`
  shows a manifold with an atlas is a set. L8 is `integral_curve_unique`
  in a section with the curves as context, L9 `integral_curve_exists`.
- (c): L10–L11, following 3.7, pp. 24–25. Needs section 23's (g4); the
  backward half of a flow uses (b)'s reversal.
- (d): L13, following 3.7, pp. 24–25, and 3.12–3.13, pp. 27–28. Needs
  (c), section 23's (g3b4) and Smooth manifolds (e1).

**Faults in the source.** None found.

**Checked against.** Michor, *Topics in Differential Geometry*, pp. 22,
24–25, 27–28 (page text), p. 23 (rendered pages). Pages are printed pages:
Lebl's equal the PDF's, Sjamaar's (revised edition, 2017) are PDF − 6,
Michor's (2008, author's PDF) are PDF − 10. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## The Frobenius theorem

**Statements.** Michor, *Topics in Differential Geometry*, read in the
author's PDF (text, and the rendered p. 32):

- 3.18, p. 32: a vector subbundle `E ⊆ TM` of fibre dimension `k`
  (a smooth distribution of constant rank, spanned near each point by a
  local frame) is integrable or involutive when `[X, Y] ∈ Γ(E)` for all
  `X, Y ∈ Γ(E)`. Local version of Frobenius's theorem: for integrable
  `E` and every `x`, a chart `(U, u)` centred at `x` with
  `u(U) = V × W ⊆ Rᵏ × R^{m-k}` and
  `T(u⁻¹(V × {y})) = E|u⁻¹(V × {y})` for each `y ∈ W`.
- The proof (pp. 32–33) normalises the frame so that
  `Yᵢ = ∂/∂uⁱ + Σ_{p > k} hᵢᵖ ∂/∂uᵖ`, shows the `Yᵢ` commute, and applies
  3.17, p. 31: commuting vector fields linearly independent at `x` are
  the first coordinate fields of a chart, built from their flows by the
  inverse function theorem. 3.16, p. 28: vector fields with vanishing
  bracket have commuting flows.
- 3.20, p. 33: the global version, the leaves of a foliation.

Lee, chapter 19, was not read (closed).

**Route.** The local version on an open set of `Rⁿ`, `n = m + k`, the
frame `X : Fin k -> fvec n -> fvec n`.

1. The Lie bracket of fields with Jacobians `DX`, `DY`:
   `[X, Y] = DY · X - DX · Y`.
2. Vanishing bracket gives commuting flows: differentiate
   `t ↦ (Fl^X_{-t})_* Y` and use the variational equation from section
   23's flows row.
3. Michor 3.17: for commuting `Xᵢ` independent at `p`, extend by
   constant fields to a basis and map
   `(t, y) ↦ Fl^{X₁}_{t₁} ∘ ⋯ ∘ Fl^{X_k}_{t_k}(p + y)`; its derivative at
   `0` is invertible, so section 23's inverse function theorem makes it
   a local diffeomorphism, and its inverse is the chart.
4. Normalise an involutive frame as Michor does: invert a `k × k` block
   of the frame's coefficient matrix near `p` (the block is invertible
   at `p` by independence and stays so by continuity). The new frame's
   brackets lie in the span and have no `∂/∂uⁱ` components for `i ≤ k`,
   so they vanish. Step 3 finishes.

**Lemmas in build order.**

```coq
(* proposed: Differential/Frobenius, with the open-subsets row and the
   change of variables row's IsC1DiffeoOn in scope *)
Definition lie_bracket {n : nat} (DX DY : fvec (R := R) n -> matrix (R := R) n n)
  (X Y : fvec (R := R) n -> fvec (R := R) n) : fvec (R := R) n -> fvec (R := R) n
  := fun x => matrix_apply (DY x) (X x) - matrix_apply (DX x) (Y x).
(* section 23's solves_ivp, as proposed in its Picard–Lindelöf hint, with n explicit *)
Definition solves_ivp {n : nat} (f : R -> fvec (R := R) n -> fvec (R := R) n) (t0 T : R)
  (x0 : fvec (R := R) n) (x : R -> fvec (R := R) n) : Type
  := prod (x t0 = x0)
       (forall (t : R) (i : Fin n), t0 ≤ t -> t ≤ t0 + T
          -> derivable_pt_lim (fun s => x s i) t (f t (x t) i)).
Definition IsInvolutiveOn {n k : nat} (U : fvec (R := R) n -> HProp)
  (X : Fin k -> fvec (R := R) n -> fvec (R := R) n) (DX : Fin k -> fvec (R := R) n -> matrix (R := R) n n)
  : Type
  := forall i j, merely {c : Fin k -> fvec (R := R) n -> R
       & prod (forall l, IsSmoothOn U (c l))
              (forall x, U x -> lie_bracket (DX i) (DX j) (X i) (X j) x
                                 = sum_fin k (fun l => scalar (c l x) (X l x)))}.

(* in a section over `{Funext} *)
Theorem flows_commute {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (X Y : fvec (R := R) n -> fvec (R := R) n) (DX DY : fvec (R := R) n -> matrix (R := R) n n)
  (hX : IsSmoothMapOn U X) (hY : IsSmoothMapOn U Y)
  (hDX : forall x, U x -> HasDerivativeAt X x (matrix_apply (DX x)))
  (hDY : forall x, U x -> HasDerivativeAt Y x (matrix_apply (DY x)))
  (hb : forall x, U x -> lie_bracket DX DY X Y x = 0)
  (eps : R) (pe : 0 < eps) (FX FY : R -> fvec (R := R) n -> fvec (R := R) n)
  (fX : forall y, U y -> solves_ivp (fun _ w => X w) 0 eps y (fun t => FX t y))
  (fY : forall y, U y -> solves_ivp (fun _ w => Y w) 0 eps y (fun t => FY t y))
  (x : fvec n) (u : U x)
  : merely {d : R & prod (0 < d) (forall s t, 0 ≤ s -> s < d -> 0 ≤ t -> t < d
                                   -> FX s (FY t x) = FY t (FX s x))}.
Theorem flat_chart_commuting {m k : nat} (U : fvec (R := R) (m + k)%nat -> HProp) (oU : IsOpenVec U)
  (X : Fin k -> fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat)
  (DX : Fin k -> fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat)
  (hX : forall i, IsSmoothMapOn U (X i))
  (hDX : forall i x, U x -> HasDerivativeAt (X i) x (matrix_apply (DX i x)))
  (hb : forall i j x, U x -> lie_bracket (DX i) (DX j) (X i) (X j) x = 0)
  (p : fvec (R := R) (m + k)%nat) (up : U p) (hi : lin_indep (fun i => X i p))
  : merely {W : fvec (R := R) (m + k)%nat -> HProp & {V : fvec (R := R) (m + k)%nat -> HProp
      & {u : fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat
      & {v : fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat
      & {Du : fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat
      & {Dv : fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat
      & prod (prod (W p) (subset W U))
          (prod (IsC1DiffeoOn W V u v Du Dv)
            (forall x i, W x -> matrix_apply (Du x) (X i x)
                                 = fbasis (m + k)%nat (equiv_fin_add m k (inr i))))}}}}}}.
Theorem frobenius_local {m k : nat} (U : fvec (R := R) (m + k)%nat -> HProp) (oU : IsOpenVec U)
  (X : Fin k -> fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat)
  (DX : Fin k -> fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat)
  (hX : forall i, IsSmoothMapOn U (X i))
  (hDX : forall i x, U x -> HasDerivativeAt (X i) x (matrix_apply (DX i x)))
  (hinv : IsInvolutiveOn U X DX)
  (p : fvec (R := R) (m + k)%nat) (up : U p) (hi : lin_indep (fun i => X i p))
  : merely {W : fvec (R := R) (m + k)%nat -> HProp & {V : fvec (R := R) (m + k)%nat -> HProp
      & {u : fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat
      & {v : fvec (R := R) (m + k)%nat -> fvec (R := R) (m + k)%nat
      & {Du : fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat
      & {Dv : fvec (R := R) (m + k)%nat -> matrix (R := R) (m + k)%nat (m + k)%nat
      & prod (prod (W p) (subset W U))
          (prod (IsC1DiffeoOn W V u v Du Dv)
            (forall x i (j : Fin m), W x
               -> matrix_apply (Du x) (X i x) (equiv_fin_add m k (inl j)) = 0))}}}}}}.
```

`equiv_fin_add m k` puts `Fin k` first, so `inr i` names the `i`-th of
the first `k` coordinates (the leaf directions) and `inl j` one of the
last `m` (the transverse ones).

**Already in Quince.**

- `LinearAlgebra/VectorSpace.lin_indep`, `span`;
  `Algebra/MatrixRing.matrix_apply`; `Algebra/FreeModule.fbasis`.
- `Analysis/FrechetDerivative.HasDerivativeAt`,
  `VecChainRule.deriv_compose`.
- Nothing on flows or the inverse function theorem in the tree. Section
  23's hint proposes `solves_ivp`, `differentiable_dependence`,
  `flow_add` (Picard–Lindelöf node) and `inverse_function_rn` (mean value
  inequality node); this node reuses `solves_ivp` as given there and
  takes the flows as solution families, as `flow_add` does.

**Obstacles.**

- Blocked by section 23's flows row (with differentiable dependence on
  the initial point) and its inverse function row; the row names only
  the flows row, and the map row adds the inverse function row
  (Michor's 3.17 uses it). Also by the open-subsets row.
- `solves_ivp` is forward in time, so `flows_commute` is stated for
  `0 ≤ s, t`; negative times are the flows of `-X` and `-Y`, which step 3
  needs, and section 23's `flow_add` relates the two.
- The flows row promises differentiable dependence; for a `C¹` chart
  that is enough, while a smooth chart needs smooth dependence. State
  the theorem at `C¹`, as above, unless the flows row gives more.
- `IsInvolutiveOn` asks for smooth coefficients `c`; Michor's
  definition asks only that brackets stay in `Γ(E)`. Over a frame the
  two agree (coefficients of a smooth field in a smooth frame are smooth
  by Cramer's rule), but that is a lemma to prove.
- Scope: the row is the local theorem; the global version (Michor 3.20)
  needs the vector fields on manifolds row (added on 2026-10-22), which
  holds the Lie bracket on a manifold.
- `lin_indep` needs `IsLeftModule R (fvec n)` from instance search; the
  scratch file found it with `Algebra/FreeModule` imported.

**Split.** (a) step 1 and step 2, brackets and commuting flows, after
section 23's flows row; (b) step 3; (c) step 4. Three batches.

**Checked against.** Michor, author's PDF, pp. 28, 31–33 (text; p. 32
rendered); Lee not read; the statements typechecked at `05b6a89`.

## De Rham cohomology

**Statements.**

- Michor, *Topics in Differential Geometry*, section 11, read in the
  author's PDF (text): 11.1, p. 131, `Hᵏ(M)` is closed `k`-forms modulo
  exact ones; 11.4, p. 132 (Lemma), `C^∞`-homotopic maps induce the same
  map in cohomology, the proof through the homotopy operator; 11.11,
  pp. 137–138, the axioms that determine de Rham cohomology (functor,
  point, homotopy, disjoint unions, Mayer–Vietoris), which Michor says
  other cohomology theories with real coefficients satisfy, so that
  they agree on manifolds, pointing to sheaf theory for the abstract de
  Rham theorem; 11.12, p. 138, a contractible manifold has `H⁰ = R` and
  `Hᵏ = 0` for `k > 0`.
- Sjamaar, revised 2017 edition, Theorem 10.8, p. 129 (homotopy formula,
  text) and Corollary 10.9, p. 129: homotopic maps pull closed forms
  back to cohomologous ones.

Bott and Tu was not read (closed). The de Rham theorem, de Rham
cohomology isomorphic to singular cohomology with real coefficients, is
stated here from memory; no open text read for this hint proves it.

**Landed (a), 2026-11-05.** `Differential/ClosedForms`, `DeRham` and
`DeRhamPullback`. They depart from the
sketch below in two ways. `IsSmoothFormOn` is `IsFormOn` with smooth
coefficients for each `v`, the shape of `IsHalfSmoothAt` and `IsSmoothForm`
(`ChartExtDeriv.form_family` turns it into one family), not a truncated family
at every order. `IsClosedOn` and `IsExactOn` quantify over every family `D` of
first partials (`IsFormDerivOn`), which is what `ext_deriv_of_pullback_on`
consumes; and `derham_pullback` takes a smooth `phi` with any Jacobian `J`, not
a family `Pphi`. Read those files, not the proposed statements, for (b) and (c).

**Landed (b), 2026-11-05.** `Differential/DeRhamHomotopy`, over `CylinderExact`,
`CylinderOp`, `CylinderSmooth` and `Analysis/CylinderPartial`, `CylinderIntegral`. For closed forms the proof
needs only `d κ η = i₁* η - i₀* η`, not the whole of Lemma 10.7, so no `κ (d η)`
term appears. The homotopy is on all of `U × R`, with `cyl_point x t` for `(x, t)`.
Step 6 can use it instead of smoothing `K`: for star-shaped `U`, take
`h (x, t) = x₀ + λ t (x - x₀)` for a smooth `λ` with values in `[0, 1]`, `λ 0 = 0`
and `λ 1 = 1` (the plain ray leaves `U` for `t` outside `[0, 1]`). Then `φ₁` is the
identity, `φ₀` is constant, and `φ₀* w` vanishes in degree at least 1.

**Landed (c), 2026-11-05.** `Differential/DeRhamStar`, over `StarContraction`, by the route above, with
`λ` the plateau on the line about `1` (`unit_ramp`). `Differential/Poincare`'s primitive
has no smoothness, so `poincare_lemma` does not give `IsExactOn`, and step 6 below
does not use it. `smooth_jacobian` gives a Jacobian of any smooth map with no choice.
Read on rendered pages of the authors' PDFs: Sjamaar 10.17 (p. 131) and 10.25
(p. 135), Michor 11.12 (p. 138). Degree `0` is `derham_star_degree_zero`, proved
by evaluating at `x₀`.

**Landed, on manifolds (a), 2026-11-05.** `Differential/ManifoldClosedForms`, `ManifoldDeRham`
and `ManifoldDeRhamPullback`, in the shape of the open-set files. `mform_d` takes proofs,
so `IsMClosed` quantifies over them and `mform_d_ext` says `d` ignores them. Every fact
about `d` goes to a chart through `mform_path_chart` and `chart_form_mform_d`. Michor 11.1
(p. 131) read on a rendered page. Row (b) needs homotopies on a manifold: Michor 11.4 takes
`h` on `R × M`, and no row gives `M × R` an atlas.

**Landed, the cylinder, 2026-11-05.** `Differential/CylinderAtlas`: `M × R`, the second factor
`R` so that `cyl_point` and `cyl_over` read a chart. Michor 1.14 (p. 11) read on a rendered page.
`open_mcyl` is not an instance: `Open (?M * R)` from `Open ?M` loops on an unresolved type until
memory runs out. A section with `M` fixed adds
`#[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances`, and passes
`issmoothatlas_mcyl` as a local instance. Row (b) needs Michor's `I₀¹ ∘ i_T` (11.4, p. 133): the
vector `∂ₜ` is chart-free, and `∫₀¹` of `θ(∂ₜ, T insₜ X)` is one number by uniqueness of the
integral, so no transition computation is needed.

**Landed, on manifolds (b), 2026-11-05.** `Differential/CylinderField`, `ManifoldCylinderOp` and
`ManifoldDeRhamHomotopy`, by that route. `cylinder_exact`'s identity is now `cylinder_op_deriv`,
for any `κ` that is a cylinder operator, since the manifold's `κ` is not the one `cyl_op_exists`
picks. The homotopy variable is `Hm`, as `H` is the name Rocq gives `ExcludedMiddle` in these
contexts. Row (c) waits on singular cohomology. Not done: `M × R` has `H(M)` by `fst*` and `ins₀*`,
which needs the homotopy `((p, t), s) ↦ (p, s t)` on the double cylinder; Mayer-Vietoris is in no row.

**Route.** On open subsets of `Rⁿ` first, with the forms row's
representation; on manifolds once the missing manifold infrastructure
exists.

1. Closed and exact forms on `U`, stated through every family of first
   partials (`IsClosedOn`, `IsExactOn`), so no family is chosen and both
   are propositions; `IsExactOn` at degree `0` means zero on `U`, as in
   Sjamaar (forms of degree `-1` are `0`).
2. `Hᵏ(U)` as the set quotient of closed smooth forms by "the difference
   is exact" (`Colimits.Quotient`). Forms equal on `U` are cohomologous
   at once. Its vector space structure comes later through
   `Algebra/QuotientModule`, once forms on `U` carry a module structure.
3. Exact forms are closed: the forms row's `d ∘ d = 0`.
4. Pullback induces a map on `Hᵏ`: `pullback_ext_deriv` (closed to
   closed, exact to exact) and the open-subsets row's composition (smooth
   to smooth).
5. Homotopy invariance: for `h : U × R → V` smooth with `h(·, 0) = φ₀`
   and `h(·, 1) = φ₁`, `φ₁*w - φ₀*w` is exact for closed `w`. The proof
   is the Poincaré row's homotopy formula with the cylinder operator
   `κ` of Sjamaar's 10.7 in place of the radial `K`: `κ` integrates the
   last coordinate over `[0, 1]` after inserting `∂/∂t` into the first
   slot.
6. Star-shaped `U`: `Hᵏ(U) = 0` for `k ≥ 1`, from the Poincaré row.
7. Far target, the de Rham theorem: needs singular (smooth singular)
   cohomology, Mayer–Vietoris for both theories and good covers. None of
   it is in any row.

**Lemmas in build order.**

```coq
(* proposed: Differential/DeRham, with the forms row's definitions in scope *)
Definition form_sub {n k : nat} (a b : form n k) : form n k := fun x v => a x v - b x v.
Definition IsSmoothFormOn {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k) : Type
  := prod (IsFormOn U w) (merely {P : list (Fin n) -> form n k & forall K, IsFormPartialsOn U K w P}).
Definition IsClosedOn {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k) : Type
  := forall P : list (Fin n) -> form n k, IsFormPartialsOn U 1 w P
     -> forall x, U x -> ext_deriv (fun j => P (j :: nil)) x = fun _ => 0.
Definition IsExactOn {n k : nat} (U : fvec (R := R) n -> HProp) : form n k -> Type
  := match k return form n k -> Type with
     | O => fun w => forall x, U x -> w x = fun _ => 0
     | S k' => fun w => merely {eta : form n k' & prod (IsSmoothFormOn U eta)
         (forall P : list (Fin n) -> form n k', IsFormPartialsOn U 1 eta P
            -> forall x, U x -> ext_deriv (fun j => P (j :: nil)) x = w x)}
     end.
Definition closed_form {n : nat} (U : fvec (R := R) n -> HProp) (k : nat) : Type
  := {w : form n k & prod (IsSmoothFormOn U w) (IsClosedOn U w)}.
Definition cohomologous {n : nat} (U : fvec (R := R) n -> HProp) (k : nat)
  (a b : closed_form U k) : Type
  := IsExactOn U (form_sub a.1 b.1).
Definition derham {n : nat} (U : fvec (R := R) n -> HProp) (k : nat) : Type
  := Quotient (cohomologous U k).

(* in a section over `{Funext} *)
Lemma exact_closed {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (w : form n k) (hw : IsSmoothFormOn U w) (he : IsExactOn U w) : IsClosedOn U w.
Lemma pullback_smooth {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (phi : fvec (R := R) n -> fvec (R := R) m) (hphi : forall x, U x -> V (phi x))
  (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R)
  (hPphi : forall i K, prod (IsIteratedPartialsOn U K (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U K (Pphi i)))
  (w : form m k) (hw : IsSmoothFormOn V w)
  : IsSmoothFormOn U (pullback phi (fun x i j => Pphi i (j :: nil) x) w).
Definition derham_pullback {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (phi : fvec (R := R) n -> fvec (R := R) m) (hphi : forall x, U x -> V (phi x))
  (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R)
  (hPphi : forall i K, prod (IsIteratedPartialsOn U K (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U K (Pphi i)))
  : derham V k -> derham U k.
Theorem homotopy_pullback_exact {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (h : fvec (R := R) n.+1 -> fvec (R := R) m)
  (hV : forall z, U (fun i => z (inl i)) -> V (h z))
  (Ph : Fin m -> list (Fin n.+1) -> fvec (R := R) n.+1 -> R)
  (hPh : forall i K,
     prod (IsIteratedPartialsOn (fun z : fvec (R := R) n.+1 => U (fun q => z (inl q))) K
             (fun z => h z i) (Ph i))
          (PartialsContinuousOn (fun z : fvec (R := R) n.+1 => U (fun q => z (inl q))) K (Ph i)))
  (w : form m k) (hw : IsSmoothFormOn V w) (cw : IsClosedOn V w)
  : let phi := fun (e : R) (x : fvec (R := R) n) => h (fin_insert n fin_last e x) in
    let J := fun (e : R) (x : fvec (R := R) n) i j => Ph i (inl j :: nil) (fin_insert n fin_last e x) in
    IsExactOn U (form_sub (pullback (phi 1) (J 1) w) (pullback (phi 0) (J 0) w)).
Theorem derham_star_shaped {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (a b : closed_form U k.+1)
  : cohomologous U k.+1 a b.
```

**Already in Quince.**

- HoTT's `Colimits.Quotient` (as `Algebra/QuotientModule` and
  `QuotientGroup` use it); `Algebra/QuotientModule.qm_carrier`,
  `qm_rec`, `Algebra/Submodule.IsSubmodule` for step 2's later module
  structure.
- From the rows above, once landed: `ext_deriv_ext_deriv`,
  `pullback_ext_deriv`, `pullback_compose`, `issmoothon_compose`,
  `homotopy_formula`, `poincare_lemma`.

**Obstacles.**

- The Poincaré row is present (2026-11-05): `Differential/Poincare`'s
  `homotopy_formula` and `poincare_lemma`, at `C¹`. On manifolds, also
  blocked by the smooth
  manifolds row and the missing forms on manifolds (see the Stokes on
  manifolds hint). The map row adds the manifolds prerequisite.
- Smoothness of `κw`: the Poincaré row works at `C¹`; here `κ` must
  keep forms smooth, so `param_derivative` is needed at every order
  (induction on the word, through (b′)'s families).
- The homotopy `h` is taken smooth on `U × R`, not on `U × [0, 1]`:
  Michor 11.4 does the same (`h ∈ C^∞(R × M, N)`) and remarks that
  continuous homotopy suffices, by smoothing; that refinement is not in
  the row.
- The de Rham theorem needs singular cohomology, in no row of the map;
  it stays a far target until one exists.
- `Quotient` needs the relation only, so step 2 needs no `Univalence`;
  equality in `derham` does (`path_quotient` uses `Univalence`).

**Split.** (a) steps 1–4, definitions, the induced maps; (b) step 5,
homotopy invariance; (c) step 6. Three batches on open subsets of `Rⁿ`;
the manifold version after the manifold infrastructure; the de Rham
theorem far.

**Checked against.** Michor, author's PDF, pp. 131–132, 137–138 (text);
Sjamaar, revised 2017 edition, p. 129 (text); Bott and Tu not read; the
de Rham theorem from memory; the statements typechecked at `05b6a89`.

## De Rham cohomology on open subsets of `R`ⁿ (a1)

Continues "De Rham cohomology"; (a) there has `derham U k` as a set
quotient, `derham_pullback` and `derham_const_inj`.

**Statements.**

- F1. Michor 11.1, p. 131: the closed forms `Z(M)` are a graded
  subalgebra and the exact forms `B(M)` a graded ideal in it,
  `B(M) ∧ Z(M) ⊂ B(M)`, "directly from the derivation property
  `d(φ ∧ ψ) = dφ ∧ ψ + (−1)^{deg φ} φ ∧ dψ`"; `H*(M) := Z(M)/B(M)` is a
  graded algebra, `H*(M) = ⊕ₖ Hᵏ(M)`; a smooth `f : M → N` gives an
  algebra homomorphism `f* : H*(N) → H*(M)`.
- F2. Michor 11.2, p. 131: `H⁰(M) = {f ∈ C∞(M) : df = 0}`, the space of
  locally constant functions on `M`, `= R^{b₀(M)}`.
- F3. Sjamaar, section 10.3, Example 10.24 and the definition after it,
  p. 135: `E/F` is a vector space with `[x] + [y] = [x + y]` and
  `c[x] = [cx]`; `H^k_DR(M) = E/F`, closed `k`-forms modulo exact ones.
- F4. Sjamaar, Proposition 2.5 (ii), p. 21:
  `d(αβ) = (dα)β + (−1)ᵏ α dβ` for all `k`-forms `α` and `l`-forms `β`.

The row does not ask for `R^{b₀(M)}` (path components are not in Quince);
F2 is taken up to "locally constant".

**Route.**

1. (F3) Pointwise `+`, `−`, scalar on `closed_form U k`; closed by
   `ext_deriv_plus`, `ext_deriv_sub` and `ext_deriv_unique`; equality of
   closed forms is equality of the forms (`ishprop_isclosedon`, and
   `IsSmoothFormOn` is a mere proposition). Exact forms are a submodule
   (`isexacton_sub`, `isexacton_zero`); `derham U k` is the quotient
   module through Coq-HoTT's `equiv_quotient_functor`
   (`Colimits/Quotient`), the two relations being
   `IsExactOn (a − b)` and the coset relation.
2. (F4) The Leibniz rule: by `isformderivon_wedge` the partials of
   `a ∧ b` are `Da_j ∧ b + a ∧ Db_j` (product rule in each coefficient);
   then `ext_deriv = Σⱼ dxⱼ ∧ D j` with `wedge_assoc` and `wedge_comm`
   moves `dxⱼ` past `a` with sign `(−1)ᵏ`. The degrees `l + k.+1` and
   `(l + k).+1` differ, hence the `transport Fin (nat_add_succ_r l k)`.
3. (F1) Closed ∧ closed is closed; exact ∧ closed is exact
   (`d(η ∧ b) = dη ∧ b` when `db = 0`) and closed ∧ exact likewise; so the
   wedge descends to `derham` (Coq-HoTT's `Quotient_rec2`),
   associative up to `nat_add_assoc`, with unit `[1]`; `f*` is
   multiplicative by `pullback_wedge` and linear by step 1.
4. (F2) A closed `0`-form is constant on every ball in `U`
   (`open_ball_inside`, `isstarshaped_open_ball`, `star_closed_const` on
   the ball, with closedness restricted to it, L20). Conversely a locally
   constant `f` on `U` extends by `0` off `U` (`ExcludedMiddle`) to a
   smooth closed `0`-form (`issmoothon_local`). Injectivity is
   `path_derham` in degree `0`.

**Lemmas in build order.**

L1. Sum, negative and scalar multiple of closed forms.
L2. `closed_form U k` is a real vector space.
L3. Exact forms are a submodule.
L4. `derham U k` is the quotient module (equivalence).
L5. The equivalence on classes.
L6. Linearity of `f*` on the quotient modules.
L7. Sum of forms.
L8. The wedge of smooth forms is smooth.
L9. Partials of a wedge (product rule).
L10. Leibniz rule (F4).
L11. Closed ∧ closed is closed.
L12–L13. Exact ∧ closed and closed ∧ exact are exact (F1).
L14. The wedge of closed forms.
L15. The wedge on `derham`, and its value on classes.
L16. Associativity.
L17. Unit.
L18. `f*` multiplicative (F1).
L19. Locally constant on `U`.
L20. Closed on `U` gives closed on an open `B ⊆ U`.
L21. A closed `0`-form is locally constant.
L22. `H⁰(U)` is the locally constant functions (F2).

```coq
(* section over `{Funext} {n} (U : fvec n -> HProp) (oU : IsOpenVec U) (k : nat) *)
Definition closed_plus (a b : closed_form U k) : closed_form U k.
Definition closed_neg (a : closed_form U k) : closed_form U k.
Definition closed_scale (c : R) (a : closed_form U k) : closed_form U k.
Global Instance plus_closed_form : Plus (closed_form U k) := closed_plus.
Global Instance zero_closed_form : Zero (closed_form U k) := closed_zero U oU k.
Global Instance neg_closed_form : Neg (closed_form U k) := closed_neg.
Global Instance scalar_closed_form : Scalar R (closed_form U k) := closed_scale.
Global Instance isleftmodule_closed_form : IsLeftModule R (closed_form U k).
Global Instance issubmodule_exact
  : IsSubmodule (R := R) (fun a : closed_form U k => IsExactOn U a.1).
Definition derham_qm : Type := qm_carrier (fun a : closed_form U k => IsExactOn U a.1).
Definition derham_equiv_qm : derham U k <~> derham_qm.
Lemma derham_equiv_qm_class (a : closed_form U k)
  : derham_equiv_qm (class_of _ a) = qm_class (fun a : closed_form U k => IsExactOn U a.1) a.

(* section over U oU V oV, phi hphi sphi J hJ as in DeRhamPullback *)
Global Instance ismodulehom_derham_pullback (k : nat)
  : IsModuleHom (R := R) (fun a : derham_qm V oV k =>
      derham_equiv_qm U oU k
        (derham_pullback U oU V oV phi hphi sphi J hJ k ((derham_equiv_qm V oV k)^-1 a))).

(* section over `{Funext} {n} U oU *)
Definition form_plus {k : nat} (a b : form n k) : form n k := fun x v => a x v + b x v.
Lemma issmoothformon_wedge {k l : nat} (a : form n k) (b : form n l)
  (ha : IsSmoothFormOn U a) (hb : IsSmoothFormOn U b) : IsSmoothFormOn U (wedge a b).
Lemma isformderivon_wedge {k l : nat} (a : form n k) (b : form n l)
  (Da : Fin n -> form n k) (Db : Fin n -> form n l)
  (ha : IsFormDerivOn U a Da) (hb : IsFormDerivOn U b Db)
  : IsFormDerivOn U (wedge a b) (fun j => form_plus (wedge (Da j) b) (wedge a (Db j))).
Theorem ext_deriv_wedge {k l : nat} (a : form n k) (b : form n l)
  (Da : Fin n -> form n k) (Db : Fin n -> form n l)
  (hDa : forall j, IsFormOn U (Da j)) (hDb : forall j, IsFormOn U (Db j))
  (ha : IsFormOn U a) (hb : IsFormOn U b)
  (x : fvec (R := R) n) (ux : U x) (v : Fin (l + k).+1 -> fvec (R := R) n)
  : ext_deriv (fun j => form_plus (wedge (Da j) b) (wedge a (Db j))) x v
    = wedge (ext_deriv Da) b x (fun i => v (transport Fin (nat_add_succ_r l k) i))
      + pow (- 1) k * wedge a (ext_deriv Db) x v.
Theorem isclosedon_wedge {k l : nat} (a : form n k) (b : form n l)
  (ha : IsSmoothFormOn U a) (hb : IsSmoothFormOn U b) (ca : IsClosedOn U a) (cb : IsClosedOn U b)
  : IsClosedOn U (wedge a b).
Theorem isexacton_wedge_l {k l : nat} (a : form n k) (b : form n l)
  (ea : IsExactOn U a) (hb : IsSmoothFormOn U b) (cb : IsClosedOn U b)
  : IsExactOn U (wedge a b).
Theorem isexacton_wedge_r {k l : nat} (a : form n k) (b : form n l)
  (ha : IsSmoothFormOn U a) (ca : IsClosedOn U a) (eb : IsExactOn U b)
  : IsExactOn U (wedge a b).
Definition closed_wedge {k l : nat} (a : closed_form U k) (b : closed_form U l)
  : closed_form U (l + k)
  := (wedge a.1 b.1; (issmoothformon_wedge a.1 b.1 (fst a.2) (fst b.2),
                      isclosedon_wedge a.1 b.1 (fst a.2) (fst b.2) (snd a.2) (snd b.2))).
Definition derham_wedge {k l : nat} : derham U k -> derham U l -> derham U (l + k).
Lemma derham_wedge_class {k l : nat} (a : closed_form U k) (b : closed_form U l)
  : derham_wedge (class_of _ a) (class_of _ b) = class_of _ (closed_wedge a b).
Theorem derham_wedge_assoc {k l m : nat} (a : derham U k) (b : derham U l) (c : derham U m)
  : transport (derham U) (nat_add_assoc m l k) (derham_wedge (derham_wedge a b) c)
    = derham_wedge a (derham_wedge b c).
Theorem derham_wedge_unit_l {k : nat} (b : derham U k)
  : derham_wedge (class_of _ (closed_const U oU 1)) b = transport (derham U) (nat_add_zero_r k)^ b.

(* section over `{Funext}, U oU V oV, phi hphi sphi J hJ as in DeRhamPullback *)
Theorem derham_pullback_wedge {k l : nat} (a : derham V k) (b : derham V l)
  : derham_pullback U oU V oV phi hphi sphi J hJ (l + k) (derham_wedge V oV a b)
    = derham_wedge U oU (derham_pullback U oU V oV phi hphi sphi J hJ k a)
        (derham_pullback U oU V oV phi hphi sphi J hJ l b).

(* section over {n} U oU *)
Definition IsLocallyConstantOn (f : {x : fvec (R := R) n & U x} -> R) : Type
  := forall p : {x : fvec (R := R) n & U x},
     merely {r : R & prod (0 < r) (forall q : {x : fvec (R := R) n & U x},
       dot (q.1 - p.1) (q.1 - p.1) < r -> f q = f p)}.
Lemma isclosedon_subset {k : nat} (B : fvec (R := R) n -> HProp) (oB : IsOpenVec B)
  (sBU : subset B U) (w : form n k) (cw : IsClosedOn U w) : IsClosedOn B w.
Theorem closed_zero_locally_constant (w : form n 0) (hw : IsSmoothFormOn U w)
  (cw : IsClosedOn U w)
  : IsLocallyConstantOn (fun p => w p.1 (fun i : Fin 0 => Empty_rec i)).
Theorem derham_degree_zero
  : derham U 0 <~> {f : {x : fvec (R := R) n & U x} -> R & IsLocallyConstantOn f}.
```

The four operation instances are global in a scratch file so that
`derham_qm`'s module operations resolve outside its section; a session
may prefer local instances and a module structure named once. Not
tested: L10's sign; it follows from `wedge_assoc` and `wedge_comm` in
Quince's conventions, by the argument of step 2, and was not evaluated
on a case. Graded commutativity (`[a][b] = (−1)^{kl} [b][a]`) is not in
the row or in Michor 11.1's words; it is left out (not typechecked: it
needs `transport (derham U) (nat_add_comm k l)`).

**Already in Quince.** `Differential/DeRham`: `closed_form`,
`cohomologous` (`IsExactOn U (form_sub a.1 b.1)`), `derham`
(`Quotient`), `closed_zero`, `closed_const`, `path_derham` (under
`Univalence`), `derham_const_inj`; `Differential/DeRhamPullback`:
`derham_pullback`; `Differential/DeRhamStar`: `star_closed_const`,
`derham_star_degree_zero`; `Differential/ClosedForms`:
`IsSmoothFormOn`, `IsFormDerivOn`, `IsClosedOn` (for every family of
first partials), `IsExactOn` (`0` in degree `0`), `form_sub`,
`ishprop_isclosedon`, `ext_deriv_unique`, `isexacton_ext`,
`isexacton_zero`, `isexacton_sub`, `exact_closed`,
`issmoothformon_zero`, `issmoothformon_sub`, `isformderivon_form_family`;
`Differential/FormSums`: `ext_deriv_plus`, `ext_deriv_sub`;
`Differential/Forms`: `wedge`, `isformon_wedge`, `wedge_assoc`,
`wedge_comm`; `Differential/Pullback`: `pullback_wedge`;
`Differential/SmoothForm`: `issmoothform_wedge` (the manifold case of L8,
a pattern for it); `Differential/ClosedBall`: `open_ball_inside`,
`isstarshaped_open_ball`; `Differential/SmoothLocal`: `issmoothon_local`;
`Algebra/QuotientModule`: `qm_carrier`, `qm_class`, `isleftmodule_qm`;
`Algebra/Submodule`: `IsSubmodule`. Quince lacks the Leibniz rule, the
module structure on closed forms, and everything after them.

**Obstacles.** `ExcludedMiddle` as in (a), and to extend a locally
constant function by `0` (L22). `closed_form` holds forms on all of `Rⁿ`,
so two closed forms equal on `U` are distinct but cohomologous; L22 is
an equivalence with functions on `{x & U x}`, not with closed forms.
Degree arithmetic: pitfall "ring_paths" in `ring-paths.md` (a hidden
`Fin (nat_add l k)` against `Fin (l + k)`), as `wedge_assoc` met.

**Split.**

- (a1)(x1): L1–L6, the vector spaces and linear `f*`; locator F3, F1.
- (a1)(x2): L7–L13, the Leibniz rule and the ideal; locators F4, F1.
- (a1)(x3): L14–L18, the graded algebra and multiplicative `f*`; F1.
- (a1)(x4): L19–L22, `H⁰`; F2. Independent of (x2)–(x3).

**Checked against.** Michor, *Topics in Differential Geometry*, p. 131
(rendered pages); Sjamaar, *Manifolds and Differential Forms*, pp. 21, 135
(rendered pages). Pages are printed pages: Lebl's equal the PDF's, Sjamaar's
(revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF) are PDF −
10. The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## De Rham cohomology on open subsets of `R`ⁿ (b1)

Continues "De Rham cohomology"; its "Landed (b)" note says the closed
case needed only `d κ η = ι₁* η − ι₀* η`. Short section:
Sjamaar's proof can be followed.

**Statement.** F1. Sjamaar, revised 2017 edition, Lemma 10.7, p. 128:
"Let `M` be a manifold. Then `ι₁*(α) − ι₀*(α) = κ(dα) + dκ(α)` for all
`k`-forms `α` on `M × [0, 1]`". The cylinder operator is defined on the
same page, for `M` open in `Rⁿ` and
`α = Σ_I f_I(x, t) dx_I + Σ_J g_J(x, t) dt dx_J`, by
`κ(α) = Σ_J (∫₀¹ g_J(x, t) dt) dx_J`.

**The source's proof.** p. 129, written for `M` open in `Rⁿ`: two cases,
`α = f dx_I` (FTC in `t`) and `α = g dt dx_J` (differentiation under the
integral). It is complete for open sets; no fault found. Quince's forms
are not sums `f dx_I`, so a session follows `cylinder_op_deriv`'s proof
instead, which is the same computation without the case split:

1. Generalise `cyl_closed_identity` to any `η`: by `ext_deriv_prepend`,
   `∂ₜ η(z)(J v) = (dη)(z)(cyl_slot v) + Σᵢ (−1)ⁱ Σ_q vᵢ_q ∂_q η(z)(cyl_slot (v without i))`.
2. Integrate over `t ∈ [0, 1]`: the left side is `ι₁* η − ι₀* η`
   (`cyl_ftc`), the first term is `κ(dη)` (the hypothesis `hkd`), and the
   sum is `d κ η` by `cyl_op_partial_value` and `ext_deriv_expand`.
3. Degree `0`: `κ η` is absent, and the identity is `cyl_ftc` alone.

Departure from the row and the source: Quince's cylinder is `U × R`
(`cyl_over U`, `cyl_point x t`), not `M × [0, 1]`; forms on `U × R`
restrict to it, and endpoint derivatives need no boundary.

**Typechecked statements.**

```coq
(* section over `{Funext} {n} U oU *)
Theorem cylinder_formula {k : nat} (eta : form n.+1 k.+1)
  (he : IsSmoothFormOn (cyl_over U) eta)
  (De : Fin n.+1 -> form n.+1 k.+1) (hDe : IsFormDerivOn (cyl_over U) eta De)
  (kd : form n k.+1) (hkd : IsCylinderOp U (ext_deriv De) kd)
  (kap : form n k) (hk : IsCylinderOp U eta kap)
  (Dk : Fin n -> form n k) (hD : IsFormDerivOn U kap Dk)
  (x : fvec (R := R) n) (ux : U x)
  : form_sub (pullback (fun x => cyl_point x 1) (fun _ => cyl_jacobian) eta)
      (pullback (fun x => cyl_point x 0) (fun _ => cyl_jacobian) eta) x
    = fun v => kd x v + ext_deriv Dk x v.
Theorem cylinder_formula_zero (eta : form n.+1 0) (he : IsSmoothFormOn (cyl_over U) eta)
  (De : Fin n.+1 -> form n.+1 0) (hDe : IsFormDerivOn (cyl_over U) eta De)
  (kd : form n 0) (hkd : IsCylinderOp U (ext_deriv De) kd)
  (x : fvec (R := R) n) (ux : U x)
  : form_sub (pullback (fun x => cyl_point x 1) (fun _ => cyl_jacobian) eta)
      (pullback (fun x => cyl_point x 0) (fun _ => cyl_jacobian) eta) x
    = kd x.
Lemma issmoothformon_ext_deriv {m k : nat} (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (w : form m k) (hw : IsSmoothFormOn V w)
  : IsSmoothFormOn V (ext_deriv (fun j => form_family V oV w (snd hw) (j :: nil))).
```

`issmoothformon_ext_deriv` lets `cyl_op_exists` produce `kd` for the
glued family; it combines `isformon_ext_deriv` (with
`isformon_partials`) and `ChartExtDeriv.issmoothon_ext_deriv`.

**Starts from.** `Differential/CylinderExact`: `cyl_ftc`,
`cyl_closed_identity`, `cylinder_op_deriv`, `cylinder_exact`;
`Differential/CylinderOp`: `IsCylinderOp`, `cyl_slot`, `cyl_op_exists`,
`issmoothformon_cyl_op`, `cyl_op_partial_value`;
`Differential/Poincare`: `ext_deriv_prepend`; `Differential/ExtDerivExpand`:
`ext_deriv_expand`; `Differential/ChartExtDeriv`: `form_family`,
`issmoothon_ext_deriv`; `Differential/ClosedForms`: `form_sub`,
`ext_deriv_unique`, `isformderivon_form_family`.

**Split.** One session: (b1) itself, in `Differential/CylinderExact` or a
new `CylinderFormula`; locator F1 (pp. 128–129).

**Checked against.** Sjamaar, *Manifolds and Differential Forms*, pp.
128–129 (rendered pages). Pages are printed pages: Lebl's equal the PDF's,
Sjamaar's (revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF)
are PDF − 10. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## De Rham cohomology on manifolds (a1)

Continues "De Rham cohomology", after (a).

**Statements.** Michor (2008), 11.1, p. 131 (rendered):

- F1. `Z(M)` is a graded subalgebra of `Ω(M)`: closed forms are closed
  under the wedge.
- F2. `B(M)` is a graded ideal in `Z(M)`, `B(M) ∧ Z(M) ⊂ B(M)`, "from
  the derivation property `d(φ ∧ ψ) = dφ ∧ ψ + (−1)^{deg φ} φ ∧ dψ`".
- F3. `H*(M) = Z(M)/B(M)` is an algebra, graded by
  `Hᵏ(M) = ker d / im d`. Each `Hᵏ(M)` is a real vector space.
- F4. For smooth `f : M → N`, `f*` induces an algebra homomorphism
  `H*(N) → H*(M)`, by 9.5 and 9.9.

The row adds "for `M` second countable, metrizable and possibly with
boundary". 11.1 opens with "a smooth manifold which may have boundary".

**Route.**

1. On an open set (L1–L3): the partials of `a ∧ b` follow the product
   rule (L1), from `IsFormDerivOn` and the bilinearity of `wedge`
   (`Tensor/WedgeLinear.wedge_alt_plus_r`). Leibniz for `ext_deriv`
   follows by summing over `j`, through `FormSums.ext_deriv_plus`.
   Then:
   - L2 is two zero terms;
   - L3: `b ∧ dβ = (−1)^l d(b ∧ β)` for closed `b` of degree `l`.

   The closed factor is written first, so that the degree
   `(k + 1) + l` reduces to `(k + l).+1`.
2. On a manifold, read every form in a chart. Use
   `SmoothForm.chart_form_wedge`, `ManifoldExtDeriv.chart_form_mform_d`
   and `FormChart.mform_path_chart`, and apply L1–L3 to the readings.
   This gives L4–L7.
3. Cup product: `mclosed_wedge` on representatives, and L7 for
   well-definedness on `Quotient`. Write `mderham_cup` by
   `Quotient_rec` twice, with `qglue` and `ManifoldClosedForms.mform_d_sub`
   for the bilinearity of the difference. The unit is `mclosed_const 1`.
4. `Hᵏ(M)` is a module: `mclosed_form` is a subspace, `mcohomologous`
   is congruence modulo the exact forms, and the operations pass to the
   quotient. `Algebra/QuotientModule.qm_carrier` is a model for a
   quotient module, but `mderham` is a `Quotient` of a relation, so prove
   the module laws by `Quotient_ind_hprop`.
5. `f*` is multiplicative on forms (`mform_pullback_wedge`), and
   `mderham_pullback` is defined on representatives.

**Lemmas in build order.** Context for L1–L3: `ExcludedMiddle`,
`Funext`, `U` open in `R`ⁿ (`oU : IsOpenVec U`).

L1. The product rule for partials,
`∂ⱼ(a ∧ b) = ∂ⱼa ∧ b + a ∧ ∂ⱼb`.

```coq
  Lemma isformderivon_wedge {k l : nat} (a : form n k) (b : form n l)
    (Da : Fin n -> form n k) (Db : Fin n -> form n l)
    (fa : IsFormOn U a) (fb : IsFormOn U b)
    (ha : IsFormDerivOn U a Da) (hb : IsFormDerivOn U b Db)
    : IsFormDerivOn U (wedge a b) (fun j y u => wedge (Da j) b y u + wedge a (Db j) y u).
```

L2. On `U`, closed forms are closed under the wedge.

```coq
  Theorem isclosedon_wedge {k l : nat} (a : form n k) (b : form n l)
    (ha : IsSmoothFormOn U a) (hb : IsSmoothFormOn U b)
    (ca : IsClosedOn U a) (cb : IsClosedOn U b)
    : IsClosedOn U (wedge a b).
```

L3. On `U`, a closed form wedge an exact form is exact.

```coq
  Theorem isexacton_wedge {k l : nat} (b : form n l) (a : form n k.+1)
    (hb : IsSmoothFormOn U b) (cb : IsClosedOn U b) (he : IsExactOn U a)
    : IsExactOn U (wedge b a).

  Example wedge_degree_succ {k l : nat} (b : form n l) (a : form n k.+1)
    : form n (k + l).+1
    := wedge b a.
```

Context for L4–L12: `ExcludedMiddle`, `PropResizing`, `Univalence`,
`IsTopology M`, `IsHausdorff M`, a smooth atlas;
`SM`, `CL` and `EX` are `IsSmoothMForm`, `IsMClosed` and `IsMExact`.

L4. A wedge of smooth forms is smooth.

```coq
  Lemma issmoothmform_wedge {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (ha : SM a) (hb : SM b) : SM (mform_wedge psi Vc a b).
```

L5. Michor's derivation property on `M`.

```coq
  Theorem mform_d_wedge {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (ha : SM a) (hb : SM b) (p : M) (X : Fin (l + k).+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc (mform_wedge psi Vc a b) (fst (issmoothmform_wedge a b ha hb))
        (snd (issmoothmform_wedge a b ha hb)) p X
      = transport (fun d => manifold_form psi Vc d) (nat_add_succ_r l k)
          (mform_wedge psi Vc (mform_d Uc phi psi Vc a (fst ha) (snd ha)) b) p X
        + pow (- 1) k * mform_wedge psi Vc a (mform_d Uc phi psi Vc b (fst hb) (snd hb)) p X.
```

The sign `(−1)^k` assumes that `wedge a b` puts `a`'s slots first, as
`ext_deriv`'s `wedge (dx j) (D j)` reads `dxⱼ ∧ Dⱼ`. This is an
inference. Check it on `k = 0` before proving.

L6. F1.

```coq
  Theorem ismclosed_wedge {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (ha : SM a) (hb : SM b) (ca : CL a) (cb : CL b) : CL (mform_wedge psi Vc a b).
```

L7. F2.

```coq
  Theorem ismexact_wedge {k l : nat} (b : manifold_form psi Vc l) (a : manifold_form psi Vc k.+1)
    (hb : SM b) (cb : CL b) (he : EX a) : EX (mform_wedge psi Vc b a).
```

L8. The cup product (F3).

```coq
  Definition mclosed_wedge {k l : nat} (a : mclosed_form Uc phi psi Vc k)
    (b : mclosed_form Uc phi psi Vc l) : mclosed_form Uc phi psi Vc (l + k)
    := (mform_wedge psi Vc a.1 b.1;
        (issmoothmform_wedge a.1 b.1 (fst a.2) (fst b.2),
         ismclosed_wedge a.1 b.1 (fst a.2) (fst b.2) (snd a.2) (snd b.2))).

  Definition mderham_cup {k l : nat} : mderham Uc phi psi Vc k -> mderham Uc phi psi Vc l
    -> mderham Uc phi psi Vc (l + k).

  Lemma mderham_cup_class {k l : nat} (a : mclosed_form Uc phi psi Vc k)
    (b : mclosed_form Uc phi psi Vc l)
    : mderham_cup (class_of _ a) (class_of _ b) = class_of _ (mclosed_wedge a b).
```

L9. `Hᵏ(M)` is a real vector space (F3).

```coq
  Definition mderham_plus {k : nat} : mderham Uc phi psi Vc k -> mderham Uc phi psi Vc k
    -> mderham Uc phi psi Vc k.

  Definition mderham_scale {k : nat} : R -> mderham Uc phi psi Vc k -> mderham Uc phi psi Vc k.

  Definition mderham_neg {k : nat} (c : mderham Uc phi psi Vc k) : mderham Uc phi psi Vc k
    := mderham_scale (- 1) c.

  #[local] Instance plus_mderham {k : nat} : Plus (mderham Uc phi psi Vc k) := mderham_plus.
  #[local] Instance zero_mderham {k : nat} : Zero (mderham Uc phi psi Vc k)
    := mderham_zero Uc phi psi Vc k.
  #[local] Instance neg_mderham {k : nat} : Neg (mderham Uc phi psi Vc k) := mderham_neg.
  #[local] Instance scalar_mderham {k : nat} : Scalar R (mderham Uc phi psi Vc k) := mderham_scale.

  Theorem isleftmodule_mderham (k : nat) : IsLeftModule R (mderham Uc phi psi Vc k).
```

L10. The unit: on the right the degree `0 + k` is `k` by computation.

```coq
  Theorem mderham_cup_one {k : nat} (c : mderham Uc phi psi Vc k)
    : mderham_cup (l := 0) c (class_of _ (mclosed_const Uc phi psi Vc 1)) = c.
```

L11. Associativity, with the degrees matched as in `Forms.wedge_assoc`.

```coq
  Theorem mderham_cup_assoc {k l m : nat} (a : mderham Uc phi psi Vc k)
    (b : mderham Uc phi psi Vc l) (c : mderham Uc phi psi Vc m)
    : mderham_cup (mderham_cup a b) c
      = transport (mderham Uc phi psi Vc) (nat_add_assoc m l k)^ (mderham_cup a (mderham_cup b c)).
```

L12. F4. Context: two Hausdorff manifolds, `F : M → N` with
`hF : IsSmoothMap psi Vc Uc' phi' F`.

```coq
  Theorem mderham_pullback_cup {k l : nat} (c : mderham Uc' phi' psi' Vc' k)
    (d : mderham Uc' phi' psi' Vc' l)
    : mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (l + k) (mderham_cup Uc' phi' psi' Vc' c d)
      = mderham_cup Uc phi psi Vc (mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF k c)
          (mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF l d).
```

L13. The same on an atlas with boundary: not typechecked. Quince has
`half_d` but no closed forms, exact forms or `mderham` on a half atlas
to state it against. It needs the analogue of `ManifoldClosedForms` and
`ManifoldDeRham` for `half_form`.

**Already in Quince.**

- Forms on open sets:
  - `Differential/Forms.v`: `wedge`, `isformon_wedge`, `wedge_comm`,
    `wedge_assoc`, `IsFormOn`.
  - `Differential/ExtDeriv.v`: `ext_deriv`.
  - `Differential/FormSums.v`: `ext_deriv_plus`.
  - `Differential/ClosedForms.v`: `IsFormDerivOn`, `IsClosedOn`,
    `IsExactOn`, `IsSmoothFormOn`, `exact_closed`, `ext_deriv_unique`.
  - `Tensor/WedgeLinear.v`: `wedge_alt_plus_r`.
- Forms on manifolds:
  - `Differential/ManifoldForm.v`: `mform_wedge`, `ismanifoldform_wedge`.
  - `Differential/SmoothForm.v`: `issmoothform_wedge`, `chart_form_wedge`.
  - `Differential/ManifoldExtDeriv.v`: `mform_d`, `chart_form_mform_d`.
  - `Differential/FormChart.v`: `chart_form`, `mform_path_chart`.
  - `Differential/ManifoldFormPullback.v`: `mform_pullback_wedge`.
- Cohomology:
  - `Differential/ManifoldClosedForms.v`: `IsMClosed`, `IsMExact`,
    `IsSmoothMForm`, `mform_sub`, `mform_d_sub`, `mexact_closed`.
  - `Differential/ManifoldDeRham.v`: `mderham`, `mclosed_form`,
    `mcohomologous`, `mderham_zero`, `mclosed_const`, `path_mderham`,
    `mderham_const_inj`.
  - `Differential/ManifoldDeRhamPullback.v`: `mderham_pullback`.
  - `Algebra/QuotientModule.v`: `qm_carrier`.

Quince lacks the following:

- the Leibniz rule for `d`, on `R`ⁿ and on manifolds;
- the product rule L1;
- every algebraic structure on `mderham`;
- de Rham cohomology on atlases with boundary.

**Obstacles.**

- Degrees. `nat_add` recurses on its first argument:
  - `k.+1 + l` and `0 + k` reduce;
  - `l + k.+1` does not.

  So a closed factor goes first (L3, L7). The `dα ∧ β` term of L5 needs
  `transport` along `nat_add_succ_r`, and associativity along
  `nat_add_assoc`, as in `Forms.wedge_assoc`. Graded commutativity, if
  wanted, is `Forms.wedge_comm` with `nat_add_comm`. 11.1 does not claim
  it.
- `IsExactOn` is a match on the degree. Degree `0` exact means zero, so
  L3 and L7 are stated for an exact factor of degree `k.+1`.
- Classical steps: `ExcludedMiddle` and `PropResizing`, through
  `mform_d`.
- Pitfalls: "Other tactics: truncations, destruct and induction", for
  `Quotient_ind_hprop` on two classes; "Instance search: searches that
  do not end", for the local `Plus`/`Scalar` instances on `mderham`.
  Keep them local.

**Split.**

- (a1a): L1–L3 on open sets, following 11.1, p. 131. These are shared
  with the open-subsets (a1) row: land them once, in `ClosedForms` or a
  new `WedgeDeriv`.
- (a1b): L4–L7, following 11.1, p. 131.
- (a1c): L8–L12, following 11.1, p. 131.
- (a1d): L13, with boundary; needs half-atlas closed forms first.
  The row's metrizable clause waits on Smooth manifolds (a3) and adds no
  mathematics here.

**Faults in the source.** None found. Two notes on the row: its "needs"
clause names (a) and Smooth manifolds (a3) but not the product rule,
which the open-subsets (a1) row would hold, and (a3) blocks only the
hypothesis wording.

**Checked against.** Michor, *Topics in Differential Geometry*, p. 131
(rendered pages). Pages are printed pages: Lebl's equal the PDF's, Sjamaar's
(revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF) are PDF −
10. The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## Smooth manifolds (e1)

Continues "Smooth manifolds" and the "Landed, the cylinder" note under
"De Rham cohomology" (`Differential/CylinderAtlas`, `M × R`), which is
the template: each lemma below has an `mcyl` counterpart.

**Statements.** Michor, 2008, author's PDF, 1.14, p. 11:

- F1. For smooth atlases `(U_α, u_α)_{α∈A}` of `M` and `(V_β, v_β)_{β∈B}`
  of `N`, the family
  `(U_α × V_β, u_α × v_β : U_α × V_β → Rᵐ × Rⁿ)_{(α,β)∈A×B}` is a smooth
  atlas for `M × N`.
- F2. The projections `pr₁ : M × N → M` and `pr₂ : M × N → N` are smooth.
- F3. For smooth `f : P → M` and `g : P → N`, `(f, g)(x) = (f(x), g(x))`
  is the unique smooth map with `pr₁ ∘ (f, g) = f` and
  `pr₂ ∘ (f, g) = g`.

The row adds what Quince's manifolds need: `M × N` Hausdorff and second
countable. F3 is not named in the row; L10 states its smoothness half
(uniqueness is by function extensionality) and may be dropped.

**Route.**

1. Chart: `(Uc i × Uc' j, fin_app m n (φᵢ p) (φ'ⱼ q))`, inverse
   `z ↦ (ψᵢ (z ∘ fin_l), ψ'ⱼ (z ∘ fin_r))`, codomain `Vc i × Vc' j` read in
   blocks. `fin_app m n f g` puts `f` on the places of `fin_l`, which for
   `m = n = 1` is the last place (L1's examples).
2. L2: an open set of each block gives an open set of `R^{m+n}`: for
   balls of radius `r` and `s`, the ball of radius `min r s` (by
   `dot_split`, each block's squared length is at most the whole's).
3. L4, field by field as `ischart_mcyl`: open domain `open_prod_subset`;
   open codomain L2; left inverse `path_prod'`; right inverse
   `fin_app_eta`; open image through a rectangle `P × Q ⊆ O` and
   `chart_open_image` in each factor; open preimage as
   `mcyl_preimage_open`, with two balls of radius `r/2`
   (`|a|² + |b|² < r²/2`, by `dot_app`).
4. L5: transitions are `fin_app` of the two factors' transitions after
   `z ↦ z ∘ fin_l` and `z ↦ z ∘ fin_r` (L3); split coordinates with
   `fin_split_ind`, rewrite by `fin_app_l`, `fin_app_r` under
   `issmoothon_ext`, then `issmoothon_compose`.
5. L6: as `ishausdorff_mcyl`: `ExcludedMiddle` decides whether the first
   coordinates are merely equal; separate in that factor.
6. L7: base `k ↦ B a × B' b` with `(a, b) = diag_pair k`; a point of an
   open set lies in a rectangle inside it (`open_prod` is
   `open_base rectangle`), then in `B a × B' b` inside that; the index is
   `diag_index (a, b)`, and `diag_pair_surjective` returns `(a, b)`.
   `issecondcountable_sub` is a model of the bookkeeping.
7. L8–L10: `continuous_fst`, `continuous_snd`, `continuous_pair`; the
   transitions by L3 and `issmoothon_compose`, as
   `issmoothmap_mcyl_fst`.

**Lemmas in build order.**

L1. The product chart's four parts.
L2. A product of open sets read in blocks is open.
L3. The two block projections are smooth (proved).
L4. Each product chart is a chart.
L5. The product atlas (F1).
L6. `M × N` is Hausdorff.
L7. `M × N` is second countable.
L8–L9. The projections are smooth (F2).
L10. `(f, g)` is smooth (F3).

```coq
Definition mprod_Uc {M N : Type} {I J : Type} (Uc : I -> M -> HProp) (Uc' : J -> N -> HProp)
  : I * J -> M * N -> HProp
  := fun ij => prod_subset (Uc (fst ij)) (Uc' (snd ij)).
Definition mprod_phi {M N : Type} {m n : nat} {I J : Type}
  (phi : I -> M -> fvec (R := R) m) (phi' : J -> N -> fvec (R := R) n)
  : I * J -> M * N -> fvec (R := R) (m + n)
  := fun ij q => fin_app m n (phi (fst ij) (fst q)) (phi' (snd ij) (snd q)).
Definition mprod_psi {M N : Type} {m n : nat} {I J : Type}
  (psi : I -> fvec (R := R) m -> M) (psi' : J -> fvec (R := R) n -> N)
  : I * J -> fvec (R := R) (m + n) -> M * N
  := fun ij z => (psi (fst ij) (fun a => z (fin_l m n a)), psi' (snd ij) (fun b => z (fin_r m n b))).
Definition mprod_Vc {m n : nat} {I J : Type}
  (Vc : I -> fvec (R := R) m -> HProp) (Vc' : J -> fvec (R := R) n -> HProp)
  : I * J -> fvec (R := R) (m + n) -> HProp
  := fun ij z => prod_subset (Vc (fst ij)) (Vc' (snd ij))
                   (fun a => z (fin_l m n a), fun b => z (fin_r m n b)).
Example mprod_phi_last {M N : Type} {I J : Type}
  (phi : I -> M -> fvec (R := R) 1) (phi' : J -> N -> fvec (R := R) 1) (ij : I * J) (q : M * N)
  : mprod_phi phi phi' ij q (inr tt) = phi (fst ij) (fst q) (inr tt)
  := idpath.
Example mprod_phi_first {M N : Type} {I J : Type}
  (phi : I -> M -> fvec (R := R) 1) (phi' : J -> N -> fvec (R := R) 1) (ij : I * J) (q : M * N)
  : mprod_phi phi phi' ij q (inl (inr tt)) = phi' (snd ij) (snd q) (inr tt)
  := idpath.

(* section over `{Funext} {m n : nat} *)
Lemma isopenvec_blocks (V : fvec (R := R) m -> HProp) (W : fvec (R := R) n -> HProp)
  (oV : IsOpenVec V) (oW : IsOpenVec W)
  : IsOpenVec (fun z : fvec (R := R) (m + n) =>
      prod_subset V W (fun a => z (fin_l m n a), fun b => z (fin_r m n b))).
Lemma issmoothmapon_block_l (U : fvec (R := R) (m + n) -> HProp) (oU : IsOpenVec U)
  : IsSmoothMapOn U (fun z : fvec (R := R) (m + n) => (fun a => z (fin_l m n a)) : fvec (R := R) m).
Proof. intro a. exact (issmoothon_coord _ oU (fin_l m n a)). Qed.
Lemma issmoothmapon_block_r (U : fvec (R := R) (m + n) -> HProp) (oU : IsOpenVec U)
  : IsSmoothMapOn U (fun z : fvec (R := R) (m + n) => (fun b => z (fin_r m n b)) : fvec (R := R) n).
Proof. intro b. exact (issmoothon_coord _ oU (fin_r m n b)). Qed.

(* section over `{PropResizing}, `{IsTopology M} `{IsTopology N},
   `{A : !IsSmoothAtlas Uc phi psi Vc} on M (dimension m, index I),
   `{A' : !IsSmoothAtlas Uc' phi' psi' Vc'} on N (dimension n, index J),
   #[local] Hint Extern 0 (Open (M * N)) => exact open_prod : typeclass_instances,
   and istopology_mprod := istopology_prod as a local instance *)
Lemma ischart_mprod (ij : I * J)
  : IsChart (mprod_Uc Uc Uc' ij) (mprod_phi phi phi' ij) (mprod_psi psi psi' ij)
      (mprod_Vc Vc Vc' ij).
Definition issmoothatlas_mprod
  : IsSmoothAtlas (mprod_Uc Uc Uc') (mprod_phi phi phi') (mprod_psi psi psi') (mprod_Vc Vc Vc').
Lemma ishausdorff_mprod `{!IsHausdorff M} `{!IsHausdorff N} : IsHausdorff (M * N).
Lemma issecondcountable_mprod `{!IsSecondCountable M} `{!IsSecondCountable N}
  : IsSecondCountable (M * N).
Theorem issmoothmap_mprod_fst
  : IsSmoothMap (mprod_psi psi psi') (mprod_Vc Vc Vc') Uc phi (fst : M * N -> M).
Theorem issmoothmap_mprod_snd
  : IsSmoothMap (mprod_psi psi psi') (mprod_Vc Vc Vc') Uc' phi' (snd : M * N -> N).
Theorem issmoothmap_mprod_pair {P : Type} `{IsTopology P} {p : nat} {K : Type}
  (Uc'' : K -> P -> HProp) (phi'' : K -> P -> fvec (R := R) p)
  (psi'' : K -> fvec (R := R) p -> P) (Vc'' : K -> fvec (R := R) p -> HProp)
  `{!IsSmoothAtlas Uc'' phi'' psi'' Vc''}
  (f : P -> M) (g : P -> N)
  (hf : IsSmoothMap psi'' Vc'' Uc phi f) (hg : IsSmoothMap psi'' Vc'' Uc' phi' g)
  : IsSmoothMap psi'' Vc'' (mprod_Uc Uc Uc') (mprod_phi phi phi') (fun x => (f x, g x)).
```

**Already in Quince.** `Differential/CylinderAtlas`: `ischart_mcyl`,
`issmoothatlas_mcyl`, `ishausdorff_mcyl`, `issmoothmap_mcyl_fst`,
`issmoothfunction_mcyl_snd` (the templates); `Differential/Chart`:
`IsChart` (eight fields), `chart_transition_open`; `Differential/Atlas`:
`IsSmoothAtlas`, `IsSecondCountable`, `atlas_open_cod`;
`Differential/SmoothMap`: `IsSmoothMap` (continuous, and smooth through
every pair of charts); `Differential/BoundaryAtlas`:
`issecondcountable_sub`; `Topology/ProductTopology`: `prod_subset`,
`open_prod`, `istopology_prod`, `open_prod_subset`, `continuous_fst`,
`continuous_snd`, `continuous_pair` (under `PropResizing`,
`Univalence`); `Topology/FilterLimit`: `IsHausdorff`;
`Hierarchy/FinBlocks`: `fin_app`, `fin_l`, `fin_r`, `fin_app_l`,
`fin_app_r`, `fin_app_eta`, `fin_split_ind`; `LinearAlgebra/BlockVector`:
`dot_split`, `dot_app`; `Hierarchy/DiagonalSum`: `diag_pair`,
`diag_index`, `diag_pair_surjective`; `Differential/SmoothOn`:
`issmoothon_coord`, `issmoothon_compose`; `Differential/SmoothLocal`:
`issmoothon_ext`; `Analysis/OpenSubsets`: `isopenvec_meet`. Quince lacks
L2 and L4–L10.

**Obstacles.** `ExcludedMiddle` for L6, as in `ishausdorff_mcyl`.
`Open (M * N)` must not be an instance: pitfall in
`instances-looping.md` (`Open (?M * R)` loops); a scratch file uses the
local `Hint Extern` of `CylinderAtlas`. `fin_app_l` is a path, not a
computation, for a variable `m`, so coordinates of a transition are
rewritten under `issmoothon_ext`. The cylinder of (e) is not the case
`N = R` of this row on the nose: `cyl_point` uses `Fin n.+1`, and
`Fin (n + 1)` is not definitionally `Fin n.+1`.

**Split.**

- (e1)(x1): L1–L5, the product atlas; locator F1.
- (e1)(x2): L6–L10, Hausdorff, second countable, projections and pairs;
  locators F2–F3.

**Checked against.** Michor, *Topics in Differential Geometry*, p. 11
(rendered pages). Pages are printed pages: Lebl's equal the PDF's, Sjamaar's
(revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF) are PDF −
10. The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## De Rham cohomology on manifolds (b1)

Continues "De Rham cohomology", after (b).

**Statements.**

- F1. Michor (2008), 11.4. The Lemma is stated on p. 132 (text), with a
  remark there; the proof is on p. 133 (rendered). The proof uses
  `T = ∂/∂t`, a smooth vector field on `R × M`, the insertion `i_T`, and
  `I₀¹ = ∫₀¹ dt`. With `h̄ := I₀¹ ∘ i_T ∘ h*`, it shows
  `(d ∘ I₀¹ ∘ i_T + I₀¹ ∘ i_T ∘ d) ∘ h* = h₁* − h₀*`, for every form.
- Sjamaar (2017), Lemma 10.7, p. 128 (text), the same identity for the
  cylinder operator `κ` on `M × [0, 1]`, with the homotopy formula
  Theorem 10.8, p. 129 (text).

In Quince's orientation `M × R`, the formula is: for every smooth `θ` on
the cylinder, `ins₁* θ − ins₀* θ = d(κθ) + κ(dθ)`.

**Route.**

1. L1: `mcyl_field` is a smooth section. In a cylinder chart
   `φᵢ × id` it is the chart vector of the last basis vector,
   `fbasis n.+1 last` (`CylinderField.mcyl_field_chart`). Its components
   are constant, so they are smooth.
2. L2: `d` of a smooth form is smooth: `ManifoldExtDeriv.issmoothform_mform_d`
   and `ismanifoldform_mform_d`, paired.
3. L3, in a chart. Read `θ` in the chart `φᵢ × id`, and use
   `ManifoldCylinderOp.iscylinderop_chart` to read `κθ` as the open-set
   cylinder operator of the reading. The open-set formula for every form
   is the open-subsets (b1) row (Sjamaar 10.7 on `U × R`). Prove it by
   splitting `θ = dt ∧ α + β` in the reading, or by the computation in
   `CylinderExact.cylinder_op_deriv`, keeping the `κ(dθ)` term.
4. Glue: both sides are manifold forms, so compare readings with
   `FormChart.mform_path_chart`, as `mcylinder_exact` does.
5. L4 is the degree-0 case, where `d(κθ)` is absent.

**Lemmas in build order.** Context as in `ManifoldDeRhamHomotopy`:
`ExcludedMiddle`, `PropResizing`, `Univalence`, `IsTopology M`,
`IsHausdorff M`, a smooth atlas, and the four cylinder hints:

```coq
  #[local] Hint Extern 0 (Open (M * R)) => exact open_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsTopology (M * R)) => exact istopology_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsHausdorff (M * R)) => exact ishausdorff_mcyl : typeclass_instances.
  #[local] Hint Extern 0 (IsSmoothAtlas (mcyl_Uc Uc) (mcyl_phi phi) (mcyl_psi psi) (mcyl_Vc Vc))
    => exact (issmoothatlas_mcyl Uc phi psi Vc) : typeclass_instances.
```

with `UcX`, `phiX`, `psiX` and `VcX` the cylinder atlas and
`pb e w` the pullback along `mcyl_ins e`.

L1. `T = ∂/∂t` is a smooth vector field on the cylinder.

```coq
  Theorem issmoothsection_mcyl_field
    : IsSmoothSection psiX VcX (fun q => mcyl_field Uc phi psi Vc (fst q) (snd q)).
```

L2. `d` keeps smoothness, as one pair.

```coq
  Lemma issmoothmform_mform_d {N : Type} `{IsTopology N} `{!IsHausdorff N} {m : nat} {J : Type}
    (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
    (Vc' : J -> fvec (R := R) m -> HProp) `{!IsSmoothAtlas Uc' phi' psi' Vc'} {k : nat}
    (w : manifold_form psi' Vc' k) (hw : IsSmoothMForm Uc' phi' psi' Vc' w)
    : IsSmoothMForm Uc' phi' psi' Vc' (mform_d Uc' phi' psi' Vc' w (fst hw) (snd hw)).
```

L3. F1, the homotopy formula for every form.

```coq
  Theorem mcylinder_formula {k : nat} (th : manifold_form psiX VcX k.+1)
    (hth : IsSmoothMForm UcX phiX psiX VcX th) (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_sub psi Vc (pb 1 th) (pb 0 th) p X
      = mform_d Uc phi psi Vc (mcyl_op Uc phi psi Vc th hth)
          (fst (issmoothmform_mcyl_op Uc phi psi Vc th hth))
          (snd (issmoothmform_mcyl_op Uc phi psi Vc th hth)) p X
        + mcyl_op Uc phi psi Vc (mform_d UcX phiX psiX VcX th (fst hth) (snd hth))
            (issmoothmform_mform_d UcX phiX psiX VcX th hth) p X.
```

L4. Degree 0: `ins₁* f − ins₀* f = κ(df)`.

```coq
  Theorem mcylinder_formula_zero (th : manifold_form psiX VcX 0)
    (hth : IsSmoothMForm UcX phiX psiX VcX th) (p : M) (X : Fin 0 -> tangent_space psi Vc p)
    : mform_sub psi Vc (pb 1 th) (pb 0 th) p X
      = mcyl_op Uc phi psi Vc (mform_d UcX phiX psiX VcX th (fst hth) (snd hth))
          (issmoothmform_mform_d UcX phiX psiX VcX th hth) p X.
```

I checked the sign of L3 by hand on `M = R`, for `θ = g dx` and
`θ = h dt`.

**Already in Quince.**

- The cylinder atlas: `Differential/CylinderAtlas.v`: `open_mcyl`,
  `istopology_mcyl`, `ishausdorff_mcyl`, `issmoothatlas_mcyl`, `mcyl_Uc`,
  `mcyl_ins`, `issmoothmap_mcyl_ins`, `issmoothmap_mcyl_fst`.
- The field `T`: `Differential/CylinderField.v`: `mcyl_field`,
  `mcyl_field_deriv`, `mcyl_field_chart`.
- The operator `κ`: `Differential/ManifoldCylinderOp.v`: `mcyl_op`,
  `mcyl_value`, `issmoothmform_mcyl_op`, `iscylinderop_chart`.
- The closed-form case:
  - `Differential/ManifoldDeRhamHomotopy.v`: `mcylinder_exact`,
    `chart_form_ins`.
  - `Differential/CylinderExact.v`: `cylinder_op_deriv`,
    `cylinder_exact`; both are for closed forms only.
  - `Differential/CylinderOp.v`: `IsCylinderOp`.
- Smoothness of `d`, sections and readings:
  - `Differential/ManifoldExtDeriv.v`: `ismanifoldform_mform_d`,
    `issmoothform_mform_d`.
  - `Differential/VectorField.v`: `IsSmoothSection`.
  - `Differential/FormChart.v`: `mform_path_chart`.

Quince lacks two things:

- the open-set formula for every form, the open-subsets (b1) row
  (absent);
- the smoothness of `mcyl_field` as a section.

**Obstacles.**

- Pitfalls ("Instance search: searches that do not end", the entry of
  2026-11-07): `Open (M * R)` must come from the `Hint Extern` lines
  above, never from `#[local] Existing Instance open_mcyl`.
- Michor's `R × M` is Quince's `M × R`: time is the last chart
  coordinate, as `mcyl_field_chart` shows. Keep that order.
- Classical steps: `ExcludedMiddle` and `PropResizing`, as in
  `ManifoldDeRhamHomotopy`.

**Split.**

- (b1a): L1–L2, following 11.4, p. 133.
- (b1b): L3–L4, following 11.4, pp. 132–133, and Sjamaar 10.7, p. 128.
  Needs the open-subsets (b1) row.

**Faults in the source.** Michor 11.4, p. 133 (rendered), the first
displayed line of the proof:

- It prints `(d ∘ I₀¹ ∘ i_T + I₀¹ ∘ i_T ∘ d) ∘ h* = d ∘ h̄ − h̄ ∘ d`.
  The right side should be `d ∘ h̄ + h̄ ∘ d`, since `h* ∘ d = d ∘ h*`
  (9.9). The next line of the proof uses `+`.
- I checked this by that algebra and by a hand computation on
  `M = R`.
- On the same page, "for `ω ∈ Ωᵏ(M)` with `dω = 0`" should read
  `Ωᵏ(N)`, since `ω` is pulled back by `f, g : M → N`.

Two notes on the row:

- Its "over (b) and Smooth manifolds (e1)" overstates one dependency
  and misses another. L1–L4 typecheck on Quince's Hausdorff cylinder
  atlas without second countability, so (e1) is not needed for them.
- The open-subsets (b1) row, which the row does not name, is needed.

**Checked against.** Michor, *Topics in Differential Geometry*, p. 132 (page
text), p. 133 (rendered pages); Sjamaar, *Manifolds and Differential Forms*,
pp. 128–129 (page text). Pages are printed pages: Lebl's equal the PDF's,
Sjamaar's (revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF)
are PDF − 10. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## De Rham cohomology on manifolds (b2)

Continues "De Rham cohomology", after (b). A short hint: the sources
give a complete proof that a session can follow.

**Statements and proof.**

- Sjamaar (2017):
  - Example 10.5, p. 127 (rendered): the definition of contractible.
  - Theorem 10.17, p. 131 (rendered), the Poincaré lemma, with its
    complete proof on the same page: `dβ = α` for `β = κφ*(α)`.
  - Theorem 10.25, p. 135 (rendered): `H^k_DR(M) = R` for `k = 0` and
    `0` for `k ≥ 1`.
- Michor (2008), 11.12, p. 138 (rendered): the same, through
  `H*(c) = H*(Id_M)` by 11.4.

**Proof to follow.**

- Degree `k + 1`: apply `ManifoldDeRhamHomotopy.mderham_homotopy` to the
  contraction, with `F₁ = id` and `F₀` the constant map. Then:
  - `mderham_pullback_idmap` handles `F₁`;
  - L1–L3 below show that the pullback along a constant map kills
    degree `k + 1`.
- Degree 0: `ismexact_homotopy` makes `f − f(p₀)` exact in degree 0,
  that is zero. So the closed 0-forms are the constants without any
  connectivity argument. Then `mderham_const_inj` and `mclosed_const`
  give the equivalence with `R`, as `DeRhamStar.derham_star_degree_zero`
  does on a star-shaped set.

**Gaps.**

- Sjamaar's contraction is on `M × [0, 1]`; Quince's homotopies are on
  `M × R`. Take the contraction on `M × R`, as stated below. A
  contraction on `M × [0, 1]` gives one after a smooth step `R → [0, 1]`
  (`SmoothStep`). This is my own remark, not the source's.
- Michor's "since `M` is connected" is not needed, by the degree-0 step
  above.
- The pullback along a constant map (L1–L3) is not in Quince.

**Typechecked statements.** Section `Const`:
`ExcludedMiddle`, `Univalence`, `M` and `N` with `IsTopology` and smooth
atlases.

L1. A constant map is smooth.

```coq
  Lemma issmoothmap_const (q : N) : IsSmoothMap psi Vc Uc' phi' (fun _ : M => q).
```

L2. Its tangent map is zero.

```coq
  Lemma tangent_map_const (q : N) (p : M) (X : tangent_space psi Vc p)
    (g : smooth_function psi' Vc')
    : (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' (fun _ => q) (issmoothmap_const q) p X).1 g = 0.
```

L3. It pulls back forms of positive degree to zero; in degree 0 it gives
the value at `q`.

```coq
  Lemma mform_pullback_const {k : nat} (q : N) (w : manifold_form psi' Vc' k.+1)
    (hw : IsManifoldForm psi' Vc' w) (p : M) (v : Fin k.+1 -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' (fun _ => q) (issmoothmap_const q) w p v = 0.

  Example mform_pullback_const_degree_zero (q : N) (w : manifold_form psi' Vc' 0) (p : M)
    (v : Fin 0 -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' (fun _ => q) (issmoothmap_const q) w p v
      = w q (fun a => Empty_rec a).
  Proof. unfold mform_pullback. apply ap. apply path_forall. intros []. Defined.
```

Section `Contraction`: the context of `ManifoldDeRhamHomotopy` and its
four cylinder hints.

L4. The contraction (Sjamaar 10.5).

```coq
  Definition IsSmoothContraction (Hm : M * R -> M) (p0 : M) : Type
    := prod (IsSmoothMap (mcyl_psi psi) (mcyl_Vc Vc) Uc phi Hm)
         (prod (forall p, Hm (p, 0) = p0) (forall p, Hm (p, 1) = p)).

  Context (Hm : M * R -> M) (p0 : M) (hc : IsSmoothContraction Hm p0).
```

L5. Sjamaar 10.17.

```coq
  Theorem contraction_exact {k : nat} (w : manifold_form psi Vc k.+1)
    (hw : IsSmoothMForm Uc phi psi Vc w) (cw : IsMClosed Uc phi psi Vc w)
    : IsMExact Uc phi psi Vc w.
```

L6. Closed 0-forms are constant.

```coq
  Theorem contraction_closed_const (w : manifold_form psi Vc 0)
    (hw : IsSmoothMForm Uc phi psi Vc w) (cw : IsMClosed Uc phi psi Vc w)
    (p : M) (v : Fin 0 -> tangent_space psi Vc p)
    : w p v = w p0 (fun a => Empty_rec a).
```

L7. Sjamaar 10.25, both degrees.

```coq
  Theorem mderham_contraction_zero (k : nat) (c : mderham Uc phi psi Vc k.+1)
    : c = mderham_zero Uc phi psi Vc k.+1.

  Theorem mderham_contraction_degree_zero : mderham Uc phi psi Vc 0 <~> R.
```

**Starts from.**

- `Differential/ManifoldDeRhamHomotopy.v`: `mderham_homotopy`,
  `ismexact_homotopy`.
- `Differential/ManifoldDeRhamPullback.v`: `mderham_pullback`,
  `mderham_pullback_idmap`.
- `Differential/ManifoldDeRham.v`: `mderham_const_inj`, `mclosed_const`,
  `mderham_zero`, `path_mderham`.
- `Differential/ManifoldFormPullback.v`: `mform_pullback`.
- `Differential/TangentMap.v`: `tangent_map`.
- `Differential/Tangent.v`: `derivation_const`, `smooth_const`.
- `Tensor/Multilinear.v`: `multilinear_zero`.
- `Differential/SmoothMap.v`: `issmoothmap_idmap`.
- `Topology/Space.v`: `continuous_const`.
- `Differential/SmoothOn.v`: `issmoothon_const`.
- `Differential/DeRhamStar.v`: `derham_star_degree_zero`, as a model.

**Split.**

- (b2a): L1–L3, the constant map.
- (b2b): L4–L7, following Sjamaar 10.17, p. 131, and 10.25, p. 135.

**Faults in the source.** None in Sjamaar 10.17 or 10.25. For 11.4,
which Michor's 11.12 uses, see (b1).

**Checked against.** Sjamaar, *Manifolds and Differential Forms*, pp. 127,
131, 135 (rendered pages); Michor, *Topics in Differential Geometry*, p. 138
(rendered pages). Pages are printed pages: Lebl's equal the PDF's, Sjamaar's
(revised edition, 2017) are PDF − 6, Michor's (2008, author's PDF) are PDF −
10. The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.
