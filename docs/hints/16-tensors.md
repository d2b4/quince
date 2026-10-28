# Hints: 16. Multilinear algebra and tensors

Hints for the absent original nodes of section 16 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`; the two using S2-9's lemma against
`5e55066`.

## Tensor calculus on `R`ⁿ (b′)

**Statements.** Lebl, *Basic Analysis II*, version 6.3 (dated
2026-05-15), section 8.6, read in the author's PDF, text and rendered
pages:

- Definition 8.6.1, p. 60: for `U ⊂ Rⁿ` open, `f : U → R` is `Cᵏ` when
  all its partial derivatives of every order up to `k` exist and are
  continuous on `U`. The order-`k` partial `∂ᵏf / ∂x_{ℓₖ} ⋯ ∂x_{ℓ₁}`
  takes `ℓ₁` first, as `Tensor/IteratedPartials` reads a word
  `ℓₖ ⋯ ℓ₁`: the last letter first.
- Proposition 8.6.2, p. 60 (proof on p. 61, remark on p. 62): for
  `U` open and `f` of class `C²` on `U`, the two mixed second partials
  in `ℓ` and `m` are equal on `U`. The remark says only those two
  partials need be continuous.
- Exercise 8.6.3, p. 62: for `f` of class `Cᵏ` on open `U`, `p ∈ U`
  and a permutation `σ` of `1, …, k`, the partial along
  `ℓₖ ⋯ ℓ₁` at `p` equals the partial along `ℓ_{σₖ} ⋯ ℓ_{σ₁}`. This is
  the node: (b) on an open set. As (b) does, state it for adjacent
  transpositions, which generate the permutations.

Spivak, *Calculus on Manifolds*, chapter 2, states the symmetry of the
mixed partials for partials continuous in an open set containing the
point. That is from memory, not reading: the book is closed and was
not read for this hint, so cite Lebl.

**Route.**

1. Known defect S2-9 landed `Analysis/Derivatives.derivable_pt_lim_near`:
   maps equal at `x` and near `x` have the same derivatives at `x`. A
   ball `Rdist y x < d` gives both hypotheses, so the ball form
   `derivable_pt_lim_local` below is a three-line corollary (proved in
   the scratch file at `5e55066`, through `near_of_ball`); it can also be
   inlined at its two uses.
2. Lift it to partials: if `f` and `g` agree on a ball `dot k k < r`
   around `y`, the line `t ↦ y + t eⱼ` stays in the ball for
   `|t| < min 1 r`, because `dot (t eⱼ) (t eⱼ) = t²` and `t² < r` there.
   So step 1 applied along the line moves a partial of `f` at `y` to `g`
   (`rpartial_local`). The bound `t² < r` is a product bound, which
   `linarith` does not prove (`pitfalls.md`, linarith).
3. Open sets. `Tensor/` cannot import `Topology/`, so state openness
   in `Analysis/`'s vocabulary, with the squared radius `Analysis/`
   uses everywhere (`SecondPartials`, `Taylor2`, `SecondOrder`): each
   point of `U` is the centre of a ball `dot k k < r` inside `U`. Prove
   it equivalent to the Euclidean metric's open sets in `Topology/`
   (`isopenvec_iff_open`), as `hierarchy.md`'s rule of one definition
   per concept asks.
4. Restate (b)'s two predicates on `U`: the iterated partials and their
   continuity are asked only at points of `U`. Maps stay total on
   `Rⁿ`, and their values off `U` do not matter
   (`iterated_partials_on_unique`, by induction on the word, using
   step 2 at each letter).
5. The front swap: `Analysis/SecondPartials`' `hessian_symmetric` is
   already local, taking its hypotheses on a ball `dot k k < r`. Take
   the radius from openness at `y`; the goal is a path in `R`, so the
   truncation can be eliminated, as `hessian_symmetric`'s own proof
   does.
6. A prefix: as in (b)'s `partials_swap`, induct on the prefix, with
   the induction hypothesis at every point of `U`. Where (b) uses
   `path_forall` to say that the two maps are equal, take a ball inside
   `U` around `y`, on which the induction hypothesis makes them equal,
   and use step 2. `uniqueness_limite` finishes as in (b).
7. The arrays: `partials_array_at_symmetric_on` and its corollary at
   the front copy (b)'s proofs, with `U y` passed through.
8. (b) is the case of the whole space: the three `_full` lemmas carry
   (b)'s hypotheses over. (b)'s theorems stay as they are. Rederiving
   them from (b′) is optional and would remove a second induction of
   about fifteen lines.

Steps 5 and 6 were compiled in a scratch file at `05b6a89`, from
`rpartial_local` admitted and `derivable_pt_lim_local` proved from
S2-9's lemma (at `5e55066`). The proofs are (b)'s with the changes above.

**Lemmas in build order.**

```coq
(* Analysis/Derivatives: the ball form of S2-9's derivable_pt_lim_near *)
Lemma near_of_ball (x d : R) (pd : 0 < d) (P : R -> Type)
  (h : forall y, Rdist y x < d -> P y) : near x P.
Lemma derivable_pt_lim_local (f g : R -> R) (x l d : R) (pd : 0 < d)
  (h : forall y, Rdist y x < d -> f y = g y)
  : derivable_pt_lim f x l -> derivable_pt_lim g x l.

(* Analysis/PartialIncrement *)
Lemma rpartial_local {n : nat} (f g : fvec (R := R) n -> R) (y : fvec n) (j : Fin n) (l r : R)
  (pr : 0 < r) (h : forall k, dot k k < r -> f (y + k) = g (y + k))
  : rpartial f y j l -> rpartial g y j l.

(* proposed shape, Analysis/FrechetDerivative beside continuous_at_vec *)
Definition IsOpenVec {n : nat} (U : fvec (R := R) n -> HProp) : Type
  := forall y, U y -> merely {r : R & prod (0 < r) (forall k, dot k k < r -> U (y + k))}.

(* Topology/EuclideanCompact, section 2, with isinnerproduct_dot as there *)
Theorem isopenvec_iff_open `{Funext} {n : nat} (U : fvec (R := R) n -> HProp)
  : IsOpenVec U <-> @is_open _ (open_metric (inner_dist dot)) U.

(* Tensor/IteratedPartialsOpen; proposed shapes *)
Definition IsIteratedPartialsOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R) : Type
  := (forall y, U y -> P nil y = f y)
     * (forall w, (length w < K)%nat -> forall y, U y -> forall i,
          rpartial (P w) y i (P (i :: w) y)).
Definition PartialsContinuousOn {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (P : list (Fin n) -> fvec (R := R) n -> R) : Type
  := forall w, (length w < K)%nat -> forall y, U y
     -> continuous_at_vec (fun z i => P (i :: w) z) y.

Lemma isopenvec_full {n : nat} : IsOpenVec (n := n) (fun _ => Build_HProp Unit).
Lemma isiteratedpartials_on_full {n : nat} (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartials K f P)
  : IsIteratedPartialsOn (fun _ => Build_HProp Unit) K f P.
Lemma partialscontinuous_on_full {n : nat} (K : nat) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hc : PartialsContinuous K P) : PartialsContinuousOn (fun _ => Build_HProp Unit) K P.
Lemma iterated_partials_on_unique {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (K : nat) (f g : fvec (R := R) n -> R) (P Q : list (Fin n) -> fvec (R := R) n -> R)
  (hfg : forall y, U y -> f y = g y)
  (hP : IsIteratedPartialsOn U K f P) (hQ : IsIteratedPartialsOn U K g Q)
  : forall w, (length w <= K)%nat -> forall y, U y -> P w y = Q w y.

(* in a section over `{ExcludedMiddle} `{Funext}, as (b)'s *)
Lemma partials_swap_front_on {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
  (i j : Fin n) (w : list (Fin n)) (hl : (length (i :: j :: w) <= K)%nat)
  (y : fvec n) (u : U y)
  : P (i :: j :: w) y = P (j :: i :: w) y.
Theorem partials_swap_on {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (K : nat) (f : fvec (R := R) n -> R) (P : list (Fin n) -> fvec (R := R) n -> R)
  (hP : IsIteratedPartialsOn U K f P) (hc : PartialsContinuousOn U K P)
  : forall u i j w, (length (u ++ i :: j :: w) <= K)%nat
    -> forall y, U y -> P (u ++ i :: j :: w) y = P (u ++ j :: i :: w) y.
Theorem partials_array_at_symmetric_on {n : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
  (hc : PartialsContinuousOn U K P) (p k : nat) (hl : (p + S (S k) <= K)%nat)
  (y : fvec n) (u : U y)
  : array_transpose_at n n (shape_repeat k n) (shape_repeat p n) (partials_array_at P p k y)
    = partials_array_at P p k y.
Corollary partials_array_symmetric_on {n : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
  (hc : PartialsContinuousOn U K P) (k : nat) (hl : (S (S k) <= K)%nat)
  (y : fvec n) (u : U y)
  : array_transpose_at n n (shape_repeat k n) nil (partials_array P (S (S k)) y)
    = partials_array P (S (S k)) y.
```

The `Tensor/` file imports what `Tensor/IteratedPartials` imports,
plus `Tensor/IteratedPartials` itself; the scratch file added `Reals`
`Order`, `Abs`, `Dist` and `Analysis/FunctionLimits` for the assumed
S2-9 lemma.

**Already in Quince.**

- `Tensor/IteratedPartials`: `IsIteratedPartials`,
  `PartialsContinuous`, `length_swap`, `partials_array`,
  `partials_array_at`, and `partials_swap` and
  `partials_array_at_symmetric`, whose proofs are the model.
- `Analysis/SecondPartials.hessian_symmetric`, local on a ball
  `dot k k < r`: step 5 with no change.
- `Analysis/PartialIncrement.rpartial`, `Analysis/Derivatives.uniqueness_limite`
  and `derivable_pt_lim_ext` (the global congruence that step 1
  localises).
- `Analysis/FrechetDerivative.continuous_at_vec`.
- `Analysis/SecondOrder.dot_scalar_basis`:
  `dot (scalar t (fbasis n j)) (scalar t (fbasis n j)) = t * t`, step
  2's identity. It sits in an `ExcludedMiddle` section of a file that
  `PartialIncrement` cannot import, since `SecondOrder` imports
  `SecondPartials`, which imports `PartialIncrement`. Move it, do not
  copy it, to `LinearAlgebra/DotProduct`; its proof uses only
  `dot_scalar_l`, `dot_scalar_r`, `dot_fbasis_r`, `kronecker_refl` and
  `ring_paths`.
- Near-point congruences of other kinds, which S2-9's lemma does not
  replace: `Analysis/Reciprocal.limit_near_ext` (limits, punctured
  `near`) and `Analysis/Rolle.deriv_locally_const`.
- `Topology/Metric.open_metric_iff` and `locally_metric_iff`, and
  `Topology/InnerNorm.inner_norm` (`sqrt (ip v v)`), for
  `isopenvec_iff_open`: a ball of radius `e` holds the squared ball of
  radius `e * e`, and a squared ball of radius `r` holds the ball of
  radius `sqrt r`. `Topology/EuclideanCompact.open_sup_iff_inner` is
  the neighbouring statement.

**Obstacles.**

- S2-9 has landed (`2669a23`); nothing blocks the node.
- `ExcludedMiddle` enters through `hessian_symmetric`, as in (b). The
  definitions, the bridges, `rpartial_local` and the uniqueness lemma
  need none.
- No open-set notion exists below `Topology/`. `IsOpenVec` is a second
  definition of the Euclidean open sets, so `isopenvec_iff_open` must
  land with it. Section 24's row "Calculus on open subsets of `R`ⁿ"
  will want the same predicate: define it once, in `Analysis/`.
- Scope. Section 24's row says that section 16's tensor calculus (b)
  covers only all of `R`ⁿ; once (b′) lands, that note is stale. (c)
  and (d), the derivative forms, stay over all of `R`ⁿ, and nothing in
  this section asks for them on an open set. Section 24's row is the
  natural home for that.
- `U` is an `HProp`-valued predicate, as `Hierarchy/Subsets` uses; the
  whole space is `fun _ => Build_HProp Unit`, which typechecked.
- Universes, numerals and instance search raised nothing in the
  scratch file.

**Split.** One batch: `rpartial_local`, the move of
`dot_scalar_basis`, `IsOpenVec` with its `Topology/` agreement, and
`Tensor/IteratedPartialsOpen`.

**Checked against.** Lebl, *Basic Analysis II*, version 6.3,
pp. 60–62 (Definition 8.6.1, Proposition 8.6.2, Exercise 8.6.3), text
and rendered pages; Spivak from memory, not cited; the statements
typechecked at `05b6a89`, and the proofs of steps 5–6 compiled there
from `rpartial_local` admitted; `near_of_ball` and
`derivable_pt_lim_local` proved at `5e55066`.

**Landed** (2026-10-28), as listed, plus `lt_of_mult_self_lt` in
`Topology/EuclideanCompact` and the example
`partials_array_symmetric_full`. (b)'s theorems were not rederived from
(b′). The squared ball of radius `r` holds the metric ball of radius
`min 1 r`, so no square root is needed; `minus_sym` takes the inner
product explicitly (`minus_sym dot y x`). `PartialIncrement` now
imports `Reals/MinMax`.
