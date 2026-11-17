# Hints: 23. Differential calculus in normed spaces

Hints for the absent original nodes of section 23 of the concept map,
[23-differential-calculus.md](../concept-map/23-differential-calculus.md);
[README.md](README.md) says what a hint holds. The statements below
typecheck, with their proofs `Admitted`, against `05b6a89`. The section
says each node is split before work starts; each hint ends with the
proposed split.

Two absent nodes of section 27 come first: normed spaces (a) and (b).
Their definitive shape is in section 27's hint,
[normed spaces (a)](27-functional.md), which generalizes the block
below to any scalars with an absolute value: `IsNormed` and `IsBanach`
there are notations for its real case, with the same field names. The
block below is kept so these hints read on their own; build section
27's classes, not these. The statements in this file were typechecked
over section 27's declarations as well, unchanged.

The proposed shape, shared by every hint (typechecked at `05b6a89`):

```coq
(* proposed for section 27's normed spaces (a) *)
Class IsNormed (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) := {
  normed_module :: IsLeftModule R V ;
  normed_nonneg : forall v : V, 0 ≤ nrm v ;
  normed_zero : forall v : V, nrm v = 0 -> v = 0 ;
  normed_scalar : forall (c : R) (v : V), nrm (scalar c v) = Rabs c * nrm v ;
  normed_triangle : forall u v : V, nrm (u + v) ≤ nrm u + nrm v }.
Definition norm_dist {V : Type} `{Plus V, Neg V} (nrm : V -> R) (u v : V) : R := nrm (u - v).
Class IsBanach (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) := {
  banach_normed :: IsNormed V nrm ;
  banach_complete :: IsComplete (norm_dist nrm) }.
Class IsBoundedLinear {E F : Type} `{Plus E, Scalar R E} `{Plus F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) := {
  bounded_hom :: IsModuleHom (R := R) A ;
  bounded_const : merely {c : R & prod (0 ≤ c) (forall v, nF (A v) ≤ c * nE v)} }.
Section Proposed.
  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}.
  Global Instance ismetric_norm_dist : IsMetric (norm_dist nrm).
End Proposed.
Section HilbertNormed.
  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.
  Global Instance isnormed_inner : IsNormed V (inner_norm ip).
  Example norm_dist_inner (u v : V) : norm_dist (inner_norm ip) u v = inner_dist ip u v := idpath.
End HilbertNormed.
Global Instance isnormed_Rabs : IsNormed R Rabs.

(* proposed for section 27's normed spaces (b) *)
Class IsBoundedMultilinear {E F : Type} `{Plus E, Scalar R E} `{Plus F, Scalar R F}
  (nE : E -> R) (nF : F -> R) {k : nat} (Q : (Fin k -> E) -> F) := {
  bml_multilinear :: IsMultilinear (R := R) (M := fun _ => E) Q ;
  bml_const : merely {c : R & prod (0 ≤ c)
    (forall vs, nF (Q vs) ≤ c * prod_fin k (fun i => nE (vs i)))} }.
```

Notes on the shape:

- The names avoid `norm_nonneg`, `norm_zero_eq` and `norm_triangle`,
  which `LinearAlgebra/EuclideanNorm` already declares for `R`ⁿ.
- `isnormed_inner` makes section 12's inner product spaces normed
  (`Topology/InnerNorm` proves every field: `inner_norm_nonneg`,
  `inner_norm_zero_eq`, `inner_norm_scalar`, `inner_norm_triangle`), and
  `norm_dist (inner_norm ip)` is `inner_dist ip` by `idpath`, so
  `Topology/Hilbert`'s `iscomplete_dot` makes `R`ⁿ Banach with no new
  proof.
- The hints never use an operator-norm function. A bound on a linear map
  is a constant `c` with `‖A v‖ ≤ c ‖v‖`, as `Topology/LinearFunctional`'s
  `IsBounded` does for functionals. If section 27 wants the function, it
  is definable without choice: `Reals/Completeness`'s `completeness`
  returns the least upper bound of `{‖A v‖ : ‖v‖ ≤ 1}` as data, and
  `bounded_const` gives the bound it asks for (merely).
- `prod_fin` is `LinearAlgebra/PermSum`'s, and `IsMultilinear` is
  `Tensor/Multilinear`'s, over `Hierarchy/Update`'s `update`, so the bounded multilinear maps
  refine section 16's multilinear maps.

## The Fréchet derivative between normed spaces

(a1) and (a3) landed 2026-11-06 in `Differential/FDeriv`, `FDerivChain` and
`FDerivEuclid`, with these departures from the block below; (a2) starts at
step 6. `IsBoundedLinear` takes its scalars implicitly, so `HasFDerivAt` says
`IsBoundedLinear (K := R) nE nF L`. Added: `fsmall_diff_bound`, `fsmall_unique`
(pointwise, no `Funext`), `fsmall_of_vanishing`, `fremainder_split`,
`fremainder_compose`, `dot_norm_square`, and comparisons of squares, since
2026-11-13 (S24-4) `OrderedSquares`' `square_le` and `le_of_square_le` and
`Reals/AbsTriangle`'s `sqr_lt_compat`. The local-agreement lemma is `fderiv_local`.
`isinnerproduct_dot` is not a global instance, so a file that needs it declares
it `#[local] Existing Instance`. Wang's definition is on an open `U`, and these
maps are total; `fderiv_local` is the bridge. Wang's section 2 assumes Banach
spaces, and nothing here needs completeness.

(a2) landed 2026-11-06 in `Algebra/ProductModule`, `Functional/ProductNorm` and
`Differential/FDerivBilinear`, with these departures. `Algebra/ProductRing`'s
`plus_prod`, `zero_prod` and `neg_prod` ask only for the operations, so no
`plus_biprod` was added and the obstacle below about two instances does not
arise: the new instances are `scalar_prod`, `isleftmodule_prod` and
`isnormedmodule_prod`, the last over any absolute value. `fderiv_mult_bilinear`
takes a separate domain `D` and any `B : E -> F -> G`, and its proof is the chain
rule on `fderiv_pair` and `fderiv_bilinear`. `Algebra/Bilinear`'s
`isbilinear_mult` and `ismodulehom_bilinear_r`, `_l` already existed. Added:
`isboundedlinear_fst`, `_snd`, `_pair`, `isboundedlinear_bilinear_r`, `_l`,
`fderiv_square`.

**Statements.** C.-L. Wang, *Banach Calculus*, lecture notes, National
Taiwan University (dated 2012-04-26), section 2.1, pp. 4–5, read in the
author's PDF (`https://www.math.ntu.edu.tw/~dragon/Lecture%20Notes/Banach%20Calculus%202012.pdf`,
16 pages; its page numbers are the PDF's):

- Definition (p. 4): `f` is differentiable at `x` when there is a bounded
  linear `T` with `f (x + h) - f x = T h + o(h)`; Exercise 6: `T` is
  unique; `f` is then continuous at `x`; a bounded linear map is its own
  derivative.
- 2.1.1 (p. 4): sums and scalar multiples.
- 2.1.2, the Leibniz rule (p. 5): for a bounded bilinear `(,)` and
  differentiable `f`, `g`, `(f, g)' (x) h = (f' (x) h, g x) + (f x, g' (x) h)`.
- 2.1.4, the chain rule (p. 5): `(g ∘ f)' (x) = g' (f x) ∘ f' (x)`.

Coquelicot's `filterdiff` (file `theories/Derive.v`, read at commit
`52e16ff` of a GitHub mirror) asks for an `is_linear` map that carries a
norm bound, `linear_norm`, and Mathlib's `HasFDerivAt`
(`Mathlib/Analysis/Calculus/FDeriv/Defs.lean`, last changed in commit
`25a7b5e`) asks for a continuous linear map with a little-o remainder.
Both agree with the shape below. Dieudonné's chapter VIII is
"Differential calculus" (chapter titles read in Wikipedia's contents list
of the *Treatise on Analysis*, which says the numbering carries over);
its section numbers are not checked here.

**Route.**

1. State the derivative as section 5's `HasDerivativeAt` is stated, with
   norms in place of squared dot products: a bounded linear `L` and, for
   every `ε > 0`, merely a `δ > 0` with `‖r h‖ ≤ ε ‖h‖` when `‖h‖ < δ`.
   No filters are needed. Section 12's filter limits would also do, but
   the `ε`–`δ` form keeps the proofs in the style of
   `Analysis/FrechetDerivative` and `VecChainRule`.
2. Uniqueness: the difference `D = L - L'` is linear with
   `‖D h‖ ≤ ε ‖h‖` for small `h`. Scaling a fixed `v` into the small
   ball gives `‖D v‖ ≤ ε ‖v‖` for every `ε`, so `D v = 0`.
3. Constants, bounded linear maps, sums and scalars: copy
   `FrechetDerivative`'s proofs, replacing `dot_plus_le` by the triangle
   inequality. The proofs get shorter, since no square is taken.
4. The increment bound `‖f (x + h) - f x‖ ≤ C ‖h‖` near `x`, then
   continuity, as `VecChainRule.deriv_increment` and
   `FrechetDerivative.deriv_continuous` do, with `bounded_const` in place
   of `VectorBounds.linear_bound`.
5. The chain rule splits the remainder of `g ∘ f` into `M` applied to
   `f`'s remainder plus `g`'s remainder at the increment `f (x + h) - f x`,
   as `VecChainRule.remainder_compose` does; step 4 bounds the increment.
6. Products of normed spaces need a product of modules, which Quince lacks
   (`Algebra/Biproduct` has the abelian group, `Algebra/ProductRing` the
   ring). Add the scalar action on `Algebra/Biproduct`'s `biprod_op`, and
   the max norm. The bilinear derivative is then
   `(u, w) ↦ B (fst p) w + B u (snd p)`, and its remainder is
   `B (fst h) (snd h)`, at most `c ‖h‖²`. The product rule
   (`fderiv_mult_bilinear`) is the bilinear derivative composed with the
   pairing `y ↦ (f y, g y)`. Prove it directly too, since it needs no
   product space.
7. Agreement with section 5: `HasDerivativeAt f x L` is equivalent to
   `HasFDerivAt (inner_norm dot) (inner_norm dot) f x L`. A linear map
   on `fvec` is bounded by `VectorBounds.linear_bound`, through the
   square root of `matrix_bound`. Squared and plain remainders are
   compared by `ε ↦ ε²` in one direction and `ε ↦ √ε` in the other, with
   `Analysis/Sqrt` and `inner_norm_square`.

**Lemmas in build order.**

```coq
Definition fremainder {E F : Type} `{Plus E} `{Plus F, Neg F} (f : E -> F) (x : E) (L : E -> F) (h : E) : F
  := f (x + h) - f x - L h.
Definition fsmall {E F : Type} `{Plus E} `{Plus F, Neg F} (nE : E -> R) (nF : F -> R)
  (f : E -> F) (x : E) (L : E -> F) : Type
  := forall eps : R, 0 < eps
     -> merely {d : R & prod (0 < d)
          (forall h, nE h < d -> nF (fremainder f x L h) ≤ eps * nE h)}.
Definition HasFDerivAt {E F : Type} `{Plus E, Scalar R E} `{Plus F, Neg F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (f : E -> F) (x : E) (L : E -> F) : Type
  := prod (IsBoundedLinear nE nF L) (fsmall nE nF f x L).

(* in a section over normed E, F, G with norms nE, nF, nG *)
Lemma fderiv_unique `{Funext} (f : E -> F) (x : E) (L L' : E -> F)
  (hL : HasFDerivAt nE nF f x L) (hL' : HasFDerivAt nE nF f x L') : L = L'.
Theorem fderiv_const (c : F) (x : E) : HasFDerivAt nE nF (fun _ => c) x (fun _ => 0).
Theorem fderiv_bounded_linear (A : E -> F) `{!IsBoundedLinear nE nF A} (x : E)
  : HasFDerivAt nE nF A x A.
Theorem fderiv_plus (f g : E -> F) (x : E) (L L' : E -> F)
  (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nE nF g x L')
  : HasFDerivAt nE nF (fun y => f y + g y) x (fun v => L v + L' v).
Theorem fderiv_scal (c : R) (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
  : HasFDerivAt nE nF (fun y => scalar c (f y)) x (fun v => scalar c (L v)).
Lemma fderiv_increment (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
  : merely {d : R & {C : R & prod (prod (0 < d) (0 ≤ C))
      (forall h, nE h < d -> nF (f (x + h) - f x) ≤ C * nE h)}}.
Theorem fderiv_continuous (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
  : forall eps : R, 0 < eps
    -> merely {d : R & prod (0 < d) (forall h, nE h < d -> nF (f (x + h) - f x) < eps)}.
Theorem fderiv_compose (f : E -> F) (g : F -> G) (x : E) (L : E -> F) (M : F -> G)
  (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nF nG g (f x) M)
  : HasFDerivAt nE nG (fun y => g (f y)) x (fun v => M (L v)).

(* proposed, for Algebra/: the product of two modules *)
Global Instance plus_biprod {A B : Type} `{Plus A, Plus B} : Plus (A * B)
  := biprod_op (opA := plus) (opB := plus).
Global Instance zero_biprod {A B : Type} `{Zero A, Zero B} : Zero (A * B) := (0, 0).
Global Instance neg_biprod {A B : Type} `{Neg A, Neg B} : Neg (A * B)
  := biprod_inv (invA := neg) (invB := neg).
Global Instance scalar_biprod {K A B : Type} `{Scalar K A, Scalar K B} : Scalar K (A * B)
  := fun r p => (scalar r (fst p), scalar r (snd p)).
Global Instance isleftmodule_biprod {K A B : Type} `{IsRing K}
  `{Plus A, Zero A, Neg A, Scalar K A} `{!IsLeftModule K A}
  `{Plus B, Zero B, Neg B, Scalar K B} `{!IsLeftModule K B}
  : IsLeftModule K (A * B).
Definition prod_norm {E F : Type} (nE : E -> R) (nF : F -> R) (p : E * F) : R
  := Rmax (nE (fst p)) (nF (snd p)).

(* in a section over normed E, F, G *)
Theorem fderiv_mult_bilinear (B : F -> G -> E) `{!IsBilinear (R := R) B}
  (bB : merely {c : R & prod (0 ≤ c) (forall u w, nE (B u w) ≤ c * (nF u * nG w))})
  (f : E -> F) (g : E -> G) (x : E) (L : E -> F) (M : E -> G)
  (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nE nG g x M)
  : HasFDerivAt nE nE (fun y => B (f y) (g y)) x (fun v => B (f x) (M v) + B (L v) (g x)).
Global Instance isnormed_prod : IsNormed (E * F) (prod_norm nE nF).
Theorem fderiv_bilinear (B : E -> F -> G) `{!IsBilinear (R := R) B}
  (bB : merely {c : R & prod (0 ≤ c) (forall u w, nG (B u w) ≤ c * (nE u * nF w))})
  (p : E * F)
  : HasFDerivAt (prod_norm nE nF) nG (fun q => B (fst q) (snd q)) p
      (fun q => B (fst p) (snd q) + B (fst q) (snd p)).
Theorem fderiv_pair (f : E -> F) (g : E -> G) (x : E) (L : E -> F) (M : E -> G)
  (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nE nG g x M)
  : HasFDerivAt nE (prod_norm nF nG) (fun y => (f y, g y)) x (fun v => (L v, M v)).

(* agreement with section 5, in a section with `{Funext} *)
Global Instance isnormed_dot {n : nat} : IsNormed (fvec (R := R) n) (inner_norm dot) := _.
Lemma isboundedlinear_hom {n m : nat} (L : fvec (R := R) n -> fvec (R := R) m)
  `{!IsModuleHom (R := R) L}
  : IsBoundedLinear (inner_norm dot) (inner_norm dot) L.
Theorem fderiv_iff_deriv {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m)
  : iff (HasFDerivAt (inner_norm dot) (inner_norm dot) f x L) (HasDerivativeAt f x L).
Theorem fderiv_compose_rn {n m k : nat} (f : fvec (R := R) n -> fvec (R := R) m)
  (g : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
  (L : fvec n -> fvec m) (M : fvec m -> fvec k)
  (hf : HasDerivativeAt f x L) (hg : HasDerivativeAt g (f x) M)
  : HasFDerivAt (inner_norm dot) (inner_norm dot) (fun y => g (f y)) x (fun v => M (L v)).
```

**Already in Quince.**

- `Analysis/FrechetDerivative` (`HasDerivativeAt`, `small_remainder`,
  `deriv_const`, `deriv_linear`, `deriv_plus`, `deriv_scal`,
  `deriv_continuous`) and `Analysis/VecChainRule` (`deriv_increment`,
  `remainder_compose`, `deriv_compose`) are the `R`ⁿ proofs to follow
  step by step.
- `Analysis/VectorBounds.linear_bound` and `matrix_bound` bound a linear
  map on `fvec`; `Algebra/MatrixRing.matrix_of_hom` gives its matrix.
- `Topology/InnerNorm` proves the normed-space fields for any inner
  product, `inner_norm_square` relates the two remainders, and
  `Topology/Hilbert.iscomplete_dot` makes `R`ⁿ complete.
- `Algebra/Bilinear.IsBilinear` with `bilinear_zero_l`/`_r`, and
  `Algebra/Biproduct.biprod_op`, `isabgroup_biprod` for the product
  module.

**Obstacles.**

- The section 5 proof is classical-free, and this one is too: no
  `ExcludedMiddle`, no choice. `Funext` enters through `fderiv_unique`
  and the agreement with `R`ⁿ (functions on `Fin n`).
- `Algebra/ProductRing` declares `plus_prod`, `zero_prod` and `neg_prod`
  as global instances for rings, so the module instances need other
  names (`plus_biprod` above). For two rings both instances apply. They
  are both `biprod_op` and convertible, but a `rewrite` may see two
  terms. Check that `linarith` and `ring_paths` on `R * R` pick one.
- `HasFDerivAt` takes total maps `E -> F`. The inverse function and
  calculus of variations nodes only need local statements on balls. A
  local-agreement lemma (maps equal near `x` have equal derivatives)
  should be stated here as well. Section 16's hint records the
  one-variable lemma of this kind, `derivable_pt_lim_near`, from known
  defect S2-9; it is not at `05b6a89`.
- Section 24's first row asks for this row's derivative on open subsets
  of `R`ⁿ. The local-agreement lemma is the bridge, so state it in
  this node.
- Numerals: `2` and `1 / 2` suffice here (`pitfalls.md`, Notations).

**Split.** (a1) the derivative, uniqueness, constants, bounded linear
maps, sums, scalars, increment, continuity and the chain rule; (a2) the
product module in `Algebra/`, the max norm, the bilinear derivative and
the product rule; (a3) agreement with section 5's `HasDerivativeAt`.
(a1) and (a3) fit one batch once section 27's normed spaces (a) has
landed; (a2) is a second batch.

**Checked against.** Wang, *Banach Calculus*, pp. 4–5 (text, and p. 5
rendered); Coquelicot `Derive.v` (`is_linear`, `filterdiff`, at
`52e16ff`) and Mathlib `FDeriv/Defs.lean` (`HasFDerivAt`, at `25a7b5e`),
for shape only; Dieudonné's chapter title from Wikipedia's contents
list, the chapter's contents from memory; the statements typechecked at
`05b6a89`.

## The mean value inequality

**Statements.**

- Mean value inequality: Wang (2012), 2.2.3, p. 7: if `f` is
  differentiable on the segment `[x, y]`, then
  `‖f x - f y‖ ≤ ‖f' (c)‖ ‖x - y‖` for some `c` on it. Wang gives two
  proofs, one through the integral of `f'` (for `C¹` maps) and one
  through a Hahn–Banach functional. Quince has neither: no Banach-valued
  integral, and Hahn–Banach is section 27's absent row. Lebl,
  *Basic Analysis II*, version 6.3 (2026-05-15), Lemma 8.4.1 and
  Proposition 8.4.2, p. 46, proves the `R`ⁿ case on a convex open set:
  a bound `M` on `‖f'‖` makes `f` `M`-Lipschitz. Lemma 8.4.1 uses the
  dot product.
- Inverse function theorem: Wang, 3.2, pp. 10–11: for a `Cᵖ` map with
  `f' (x₀)` an isomorphism, `f` is locally invertible with a `Cᵖ`
  inverse. The fixed point of `x ↦ y + x - f x` (after normalising
  `f' (x₀) = I`) is the inverse, on a closed ball where that map halves
  distances; `(f⁻¹)' (b) = f' (f⁻¹ b)⁻¹`. Lebl, Theorem 8.5.1, p. 51,
  states the `R`ⁿ case and proves it the same way, by a contraction on a
  closed ball. It uses his Proposition 8.2.6 (p. 23), that invertible
  operators form an open set on which inversion is continuous.
- Implicit function theorem: Wang, 3.3, p. 11: for `f : U × V → G` with
  `D₂ f (a, b)` an isomorphism, there is a unique continuous `g` near `a`
  with `g a = b` and `f (x, g x) = f (a, b)`, and `g` is `Cᵖ`. The proof
  applies the inverse function theorem to `(x, y) ↦ (x, f (x, y))`.
  Lebl, Theorem 8.5.6, p. 55, is the `R`ⁿ case.

**Route.**

1. The mean value inequality without integral or Hahn–Banach, by
   continuous induction (this route is from memory: Dieudonné's
   proof is of this kind). For a curve `g` on `[0, 1]` with
   `‖g' (t)‖ ≤ M`, fix `ε > 0` and let `c` be the least upper bound
   (`Reals/Completeness.completeness`) of the `t` up to which
   `‖g s - g 0‖ ≤ (M + ε) s + ε` holds. Continuity of `g` at `c` puts
   `c` in the set. If `c < 1`, differentiability at `c` extends the
   inequality a little past `c`, a contradiction refuted by decidable
   order (`Rle_lt_dec`), not by `ExcludedMiddle`. Let `ε → 0`.
2. The segment `t ↦ f (x + t (y - x))` has derivative
   `s ↦ s L (y - x)` by the chain rule of the Fréchet row, so step 1
   gives `‖f y - f x‖ ≤ M ‖y - x‖` for `‖L z‖ ≤ M` along the segment.
3. Applied to `f - A`: if `‖L z - A‖ ≤ k` on a ball (balls are convex),
   then `f - A` is `k`-Lipschitz there (`lipschitz_near`). This is the
   estimate the contraction needs.
4. Closed balls of a Banach space are complete: the closed ball is a
   subtype carrying the restricted distance. A Cauchy sequence in it
   converges in `E`, and its limit stays in the ball by an argument
   like `Topology/ClosedLimit.lim_dist_le`.
5. Inverse function theorem. With `B = A⁻¹` bounded by `K_B`, take `r`
   so that `‖L z - A‖ ≤ 1 / (2 (K_B + 1))` on `B(x₀, 2r)`. Then
   `φ_y x = x + B (y - f x)` halves distances on the closed ball
   `B̄(x₀, r)` and maps it into itself when `‖y - f x₀‖` is small. Its
   fixed point (`Topology/Contraction.banach_fixed_point`) is `g y`.
   Uniqueness in the ball is `fixed_point_unique`. The Lipschitz bound
   `‖g y - g y'‖ ≤ 2 K_B ‖y - y'‖` comes from the same halving.
6. The derivative of `g` at `f x₀` is `B`, from `f`'s remainder at `x₀`
   and the Lipschitz bound, as in Wang p. 11. The derivative at every
   `y` near `f x₀` needs `L (g y)` invertible with a bounded inverse,
   which is the operators row (`invertible_open`). Build the operators
   row first.
7. Implicit function theorem: lift `f` to `(x, y) ↦ (x, f (x, y))` on
   `E × F` (the product module of the Fréchet row), check that its
   derivative at `(a, b)` is invertible from `C = (D₂ f (a, b))⁻¹`, apply
   step 5, and read `g x` off the second component at `(x, f (a, b))`.
8. `R`ⁿ as the case: `fderiv_iff_deriv` of the Fréchet row turns
   section 5 hypotheses into the Banach ones, and `Topology/Hilbert`
   makes `fvec n` Banach.

**Lemmas in build order.**

```coq
(* (b1), over normed E, F *)
Lemma mvi_curve_eps (g : R -> F) (w : R -> F) (M : R)
  (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (fun s => scalar s (w t)))
  (hw : forall t, 0 ≤ t -> t ≤ 1 -> nF (w t) ≤ M)
  (eps : R) (he : 0 < eps) (t : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  : nF (g t - g 0) ≤ (M + eps) * t + eps.
Theorem mvi_curve (g : R -> F) (w : R -> F) (M : R)
  (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (fun s => scalar s (w t)))
  (hw : forall t, 0 ≤ t -> t ≤ 1 -> nF (w t) ≤ M)
  : nF (g 1 - g 0) ≤ M.
Lemma fderiv_segment (f : E -> F) (x y : E) (t : R) (L : E -> F)
  (hf : HasFDerivAt nE nF f (x + scalar t (y - x)) L)
  : HasFDerivAt Rabs nF (fun s => f (x + scalar s (y - x))) t (fun s => scalar s (L (y - x))).
Theorem mean_value_ineq (f : E -> F) (L : E -> E -> F) (x y : E) (M : R)
  (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt nE nF f (x + scalar t (y - x)) (L (x + scalar t (y - x))))
  (hM : forall t v, 0 ≤ t -> t ≤ 1 -> nF (L (x + scalar t (y - x)) v) ≤ M * nE v)
  : nF (f y - f x) ≤ M * nE (y - x).
Corollary lipschitz_near (f : E -> F) (L : E -> E -> F) (A : E -> F) (x0 : E) (r k : R)
  (hd : forall z, nE (z - x0) < r -> HasFDerivAt nE nF f z (L z))
  (hk : forall z v, nE (z - x0) < r -> nF (L z v - A v) ≤ k * nE v)
  (u w : E) (hu : nE (u - x0) < r) (hw : nE (w - x0) < r)
  : nF ((f u - A u) - (f w - A w)) ≤ k * nE (u - w).

(* (b2) *)
Definition cball {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R) : Type
  := {x : E & nE (x - x0) ≤ r}.
Definition cball_dist {E : Type} `{Plus E, Neg E} (nE : E -> R) (x0 : E) (r : R)
  (p q : cball nE x0 r) : R := norm_dist nE p.1 q.1.
(* over `{Funext}, Banach E, normed F *)
Global Instance ismetric_cball (x0 : E) (r : R) : IsMetric (cball_dist nE x0 r).
Global Instance iscomplete_cball (x0 : E) (r : R) : IsComplete (cball_dist nE x0 r).
(* with f : E -> F, L : E -> E -> F, x0, A, B bounded linear, B (A v) = v,
   A (B w) = w, every L z a derivative of f, L x0 = A, and
   hc : forall eps, 0 < eps -> merely {d & 0 < d *
          forall z v, nE (z - x0) < d -> nF (L z v - A v) ≤ eps * nE v} *)
Definition ift_step (y : F) (x : E) : E := x + B (y - f x).
Lemma ift_step_fixed (y : F) (x : E) : ift_step y x = x <-> f x = y.
Lemma ift_step_contraction (KB r : R) (hKB : forall w, nE (B w) ≤ KB * nF w)
  (hr : forall z v, nE (z - x0) < r + r -> nF (L z v - A v) ≤ (1 / (2 * (KB + 1))) * nE v)
  (y : F) (u w : E) (hu : nE (u - x0) ≤ r) (hw : nE (w - x0) ≤ r)
  : nE (ift_step y u - ift_step y w) ≤ (1 / 2) * nE (u - w).
Theorem inverse_function
  : merely {r : R & {s : R & {g : F -> E & prod (prod (0 < r) (0 < s))
      (forall y, nF (y - f x0) < s
        -> prod (prod (nE (g y - x0) ≤ r) (f (g y) = y))
             (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y))}}}.
Theorem inverse_function_lipschitz (r s : R) (g : F -> E)
  (hg : forall y, nF (y - f x0) < s
        -> prod (prod (nE (g y - x0) ≤ r) (f (g y) = y))
             (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y))
  (KB : R) (hKB : forall w, nE (B w) ≤ KB * nF w)
  (hr : forall z v, nE (z - x0) < r + r -> nF (L z v - A v) ≤ (1 / (2 * (KB + 1))) * nE v)
  (y y' : F) (hy : nF (y - f x0) < s) (hy' : nF (y' - f x0) < s)
  : nE (g y - g y') ≤ 2 * KB * nF (y - y').
Theorem inverse_function_deriv (r s : R) (g : F -> E) (hs : 0 < s)
  (hg : forall y, nF (y - f x0) < s
        -> prod (prod (nE (g y - x0) ≤ r) (f (g y) = y))
             (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y))
  : HasFDerivAt nF nE g (f x0) B.

(* (b3), over `{Funext}, Banach E and F, normed G, f : E * F -> G with
   derivatives L p, C bounded linear inverting w ↦ L (a, b) (0, w), and
   hc as above for L at (a, b) under prod_norm nE nF *)
Definition implicit_lift (p : E * F) : E * G := (fst p, f p).
Theorem fderiv_implicit_lift (p : E * F)
  : HasFDerivAt (prod_norm nE nF) (prod_norm nE nG) implicit_lift p (fun v => (fst v, L p v)).
Theorem implicit_function
  : merely {r : R & {s : R & {g : E -> F & prod (prod (0 < r) (0 < s))
      (prod (g a = b)
        (forall x, nE (x - a) < s
          -> prod (prod (nF (g x - b) ≤ r) (f (x, g x) = f (a, b)))
               (forall y, nF (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x)))}}}.

(* (b4), over `{Funext}, f : fvec n -> fvec n with HasDerivativeAt f z (L z),
   B a linear inverse of L x0, and hc in squared dot products *)
Theorem inverse_function_rn
  : merely {r : R & {s : R & {g : fvec n -> fvec n & prod (prod (0 < r) (0 < s))
      (forall y, dot (y - f x0) (y - f x0) < s
        -> prod (prod (dot (g y - x0) (g y - x0) ≤ r) (f (g y) = y))
             (forall x, dot (x - x0) (x - x0) ≤ r -> f x = y -> x = g y))}}}.
```

**Already in Quince.**

- `Topology/Contraction`: `IsContraction`, `banach_fixed_point` (a fixed
  point as data from `merely X`), `fixed_point_unique`,
  `banach_iter_lim`, `iter_tail_le`.
- `Topology/CompleteMetric`: `IsCauchy`, `IsComplete`, `lim_complete`,
  `lim_unique`; `Topology/ClosedLimit.lim_dist_le` is the model for the
  closed ball's completeness.
- `Reals/Completeness.completeness` (least upper bounds as data) and
  `Reals/Order`'s decidable `Rle_lt_dec` for step 1.
- `Analysis/MeanValue` and `Analysis/Rolle` are the one-variable
  theorems Lebl's `R`ⁿ proof uses. The Banach route of step 1 does not
  use them.

**Obstacles.**

- No `ExcludedMiddle` should be needed. Step 1 refutes `c < 1` through
  decidable order, and the contraction needs only completeness and
  `Funext`. If the continuous induction needs a case split on a
  non-order proposition, take `ExcludedMiddle` as a section hypothesis
  and say so.
- The curve's derivative is two-sided at `0` and `1`, because
  `HasFDerivAt` takes total maps. That is a stronger hypothesis than
  Wang's one-sided one, and harmless for the segment, whose ends are
  interior when the ball is open.
- The derivative at every point of the inverse needs the operators row.
  The concept map lists the operators row after this one; this hint asks
  for it before (b2)'s step 6, and the map row now says so.
- `1 / (2 * (KB + 1))` keeps numerals at or below `4`.

**Split.** (b1) the mean value inequality and `lipschitz_near`; (b2) the
inverse function theorem (closed balls complete, the contraction, the
local inverse, its Lipschitz bound and derivative), after the operators
row; (b3) the implicit function theorem; (b4) the `R`ⁿ case of both.
Four batches.

**Landed (b1)** 2026-11-07, in `Differential/MeanValueCurve`
(`curve_increment`, `below_lub`, `mvi_curve_eps`, `mvi_curve`) and
`Differential/MeanValueIneq` (`isboundedlinear_line`, `fderiv_line`,
`fderiv_segment`, `segment_ball`, `mean_value_ineq`, `lipschitz_near`).
Two changes from the statements above. `mvi_curve` takes the derivative as
a map `D t : R -> F` with `‖D t 1‖ ≤ M`, so the chain rule's
`fun s => L (scalar s (y - x))` needs no conversion, and it concludes
`‖g t - g 0‖ ≤ M t` at every `t ∈ [0, 1]`. The step's inequality is
`‖g s - g 0‖ ≤ (M + ε) s`, without the `+ ε`: the two-sided derivative at
the supremum `c` gives both the inequality at `c` and its extension past
`c`, so continuity at `c` is not used. The set whose supremum is taken is
`merely (...)`, which is a proposition without `Funext`. Neither file uses
`ExcludedMiddle`, `Funext` or choice.

**Landed (b2)** 2026-11-07, in `Functional/NormBall` (`cball`,
`iscomplete_cball`), `Differential/StrictDeriv` (`IsStrictAt`,
`strict_of_deriv`), `Differential/InverseFunction` (`ift_step`,
`ift_step_half`, `ift_step_maps`, `ift_inverse`, `ift_inverse_spec`,
`inverse_function`) and `Differential/InverseFunctionDeriv`
(`inverse_function_lipschitz`, `inverse_function_deriv`,
`inverse_function_fderiv`). Three changes from the plan above. The
hypothesis is strict differentiability at `x₀` (`f - A` is `ε`-Lipschitz
near `x₀` for every `ε`), which `strict_of_deriv` derives from the plan's
`hd` and `hc`; (b3) should feed it the same way. The step is
`x ↦ B (y - (f x - A x))`, equal to `x + B (y - f x)` but with the
difference of two steps a single `B (…)`. The inverse is a total map,
`x₀` where `‖y - f x₀‖ ≤ s` fails, decided by `Rle_lt_dec`. Only the
derivative at `f x₀` is proved; the derivative at every `y` near `f x₀`
(through `invertible_open`) is not, and (b3) does not need it.
`InverseFunction`'s lemmas take their section variables in an order that
depends on which they use (`ift_step_of_fixed` takes `nF` but not `nE`);
check with `About` before applying them.

**Landed (b3)** 2026-11-07, in `Functional/ProductBanach` (`iscomplete_prod`,
`isbanach_prod`), `Differential/ImplicitLift` (`implicit_lift`,
`fderiv_implicit_lift`, `strict_implicit_lift`, `fderiv_pair_const`,
`lift_inverse`, `lift_inverse_left`, `lift_inverse_right`) and
`Differential/ImplicitFunction` (`implicit_function`,
`implicit_function_of_deriv`). Two changes from the plan above. The main
hypothesis is strict differentiability of `f` at `(a, b)` with derivative
`D`, and `C` inverts `w ↦ D (0, w)`; `implicit_function_of_deriv` takes the
plan's `L` and `hc` through `strict_of_deriv`. The conclusion adds the
derivative of `g` at `a`, `u ↦ - C (D (u, 0))` (Lebl's
`g' (p) = - (A_y)⁻¹ A_x`), by the chain rule through `x ↦ (x, f (a, b))`.
The neighbourhood is `‖x - a‖ < min s r`, so that `(x, y)` with
`‖y - b‖ ≤ r` lies in the inverse's ball. The inverse of the lift's
derivative is `(u, z) ↦ (u, C (z - D (u, 0)))`.

**Landed (b4)** 2026-11-07, in `Differential/InverseFunctionRn`
(`dot_lt_of_norm_lt`, `norm_lt_of_dot_lt`, `dot_le_of_norm_le`,
`norm_le_of_dot_le`, `deriv_near_norm`, `inverse_function_rn`) and
`Differential/ImplicitFunctionRn` (`implicit_function_rn`). Two changes
from the plan above. `inverse_function_rn` also concludes
`HasDerivativeAt g (f x₀) B`, and `B` need only be a module map, since
`isboundedlinear_hom` bounds it. `implicit_function_rn` keeps the product
`fvec n * fvec m` under `prod_norm` of the Euclidean norms for its
hypotheses, because no concatenation `fvec n * fvec m ≃ fvec (n + m)`
exists to state them through section 5's derivative; its conclusion is
in squared dot products, with `HasDerivativeAt g a`. Neither invertibility
is stated by a determinant: over `R` the library has no inverse from
`det A` apart from `0` (`LinearAlgebra/DetInvertible` decides it over a
field with decidable paths, which `R` is not).

**Checked against.** Wang, pp. 7 and 10–11 (text, and p. 10 rendered);
Lebl, version 6.3, pp. 46, 51 and 55 (text, and p. 51 rendered); step 1
is from memory; Dieudonné's chapter titles (VIII "Differential
calculus", X "Existence theorems") from Wikipedia's contents list, its
sections not checked; the statements typechecked at `05b6a89`.

## The mean value inequality (b1a)

This section and the next three, to (b4a), continue "The mean value
inequality"; the direct method's (e1a), (e2a) and (e2b) and Operators (b)
follow later in this file. Works read for all eight: Wang, *Banach
Calculus*, NTU lecture notes dated April 26, 2012, printed page = PDF
page; Lebl, *Basic Analysis II*, version 6.3, printed page = PDF page;
Schmidt, *Calculus of Variations*, Hamburg, version of March 9, 2020,
and Garguichevich, Gariboldi, Marangunic and Pallara, *Direct Methods in
the Calculus of Variations*, MAT Serie A 13 (2006), both printed page =
PDF page − 2. "p." is the printed page. A statement shown inside a
section takes that section's `Context` as hypotheses; a proof must use
them all (`Admitted` statements drop unused section variables, so do
not read the hypotheses off `About`).

(b1) landed a bound form; this row asks for Wang's point form.

**Statements.**

- (F1) Wang (2012-04-26), 2.2.3, p. 7: for `f : U → F` with the segment
  `xy` inside `U` and `f' (c)` existing at every `c` of the segment,
  `|f (x) − f (y)| ≤ |f' (c)| |x − y|` for some `c` of the segment.
  Wang's `|f' (c)|` is the operator norm, defined on p. 2. Wang gives two
  proofs on p. 7: one through the integral of `f'`, for `f ∈ C¹ (U, F)`,
  and one through a Hahn–Banach functional and the scalar mean value
  theorem.
- Form to prove (this hint's): `f : E → F` total, as in (b1)'s
  `mean_value_ineq`, with a derivative `L z` at every point
  `z = x + t (y − x)`, `t ∈ [0, 1]`. Then there is a `t ∈ [0, 1]`, given
  as data, with `‖f y − f x‖ ≤ ‖L (x + t (y − x)) (y − x)‖` (F2). This is
  sharper than Wang's, which follows by `op_norm_le` (F3). The order of
  `x` and `y` is swapped against Wang's; the norms are equal.

**Route.**

1. (R1) The curve `g s = f (x + s (y − x))` has derivative
   `s ↦ L (…) (s (y − x))` by `fderiv_segment`, so the theorem reduces to
   curves `g : R → F` with derivatives `D t` on `[0, 1]`.
2. (R2) Bisection. Let `K = ‖g 1 − g 0‖`. Halve `[u, v]` at `m` and keep
   `[u, m]` if `K (m − u) ≤ ‖g m − g u‖`, else `[m, v]`. The triangle
   inequality shows the kept half again satisfies
   `K (length) ≤ ‖g (right) − g (left)‖`. `Rle_lt_dec` decides the
   choice, so the intervals are data and no `ExcludedMiddle` enters. The
   step follows `Analysis/MonotoneContinuity`'s `halve_step` and
   `nested`.
3. (R3) The `k`-th interval `[a k, b k]` has length `half_pow k`. Its
   left ends rise and its right ends fall, so the least upper bound `c`
   of the left ends (`completeness`, as in `MonotoneContinuity`) lies in
   every interval.
4. (R4) At `c`, take `ε` and the `δ` of `g`'s derivative, and `k` with
   `half_pow k < δ` (`half_pow_small`). With `r = fremainder g c (D c)`,
   `g (b k) − g (a k) = r (b k − c) − r (a k − c) + (b k − a k) D c 1`,
   so `K (b k − a k) ≤ (ε + ‖D c 1‖) (b k − a k)`. Divide by the length;
   since `ε` is arbitrary, `K ≤ ‖D c 1‖`.
5. (R5) Back on the segment, `D c 1 = L (x + c (y − x)) (y − x)` by
   `scalar_one`; F3 by `op_norm_le`.

Tested by hand: `g t = t²` on `R`, so `K = 1`. At `m = 1/2`,
`‖g m − g 0‖ = 1/4 < 1/2`, so `[1/2, 1]` is kept, and every later `c`
satisfies `|g' (c)| = 2c ≥ 1 = K`.

**Lemmas in build order.**

(L1) the halving step and its interval sequence; (L2) the kept half
keeps the increment bound and halves the length; (L3) the `k`-th length
is `half_pow k`.

```coq
(* over a normed F *)
Definition mvt_halve (g : R -> F) (K : R) (I : R * R) : R * R
  := let u := fst I in let v := snd I in let m := (u + v) / 2 in
     match Rle_lt_dec (K * (m - u)) (nF (g m - g u)) with
     | inl _ => (u, m)
     | inr _ => (m, v)
     end.
Definition mvt_nested (g : R -> F) (K : R) (k : nat) : R * R
  := nat_iter k (mvt_halve g K) (0, 1).
Example mvt_nested_zero (g : R -> F) (K : R) : mvt_nested g K 0 = (0, 1) := idpath.
Lemma mvt_halve_spec (g : R -> F) (K : R) (I : R * R) (hI : fst I < snd I)
  (hK : K * (snd I - fst I) ≤ nF (g (snd I) - g (fst I)))
  : prod (prod (fst I ≤ fst (mvt_halve g K I)) (snd (mvt_halve g K I) ≤ snd I))
      (prod (snd (mvt_halve g K I) - fst (mvt_halve g K I) = (snd I - fst I) / 2)
         (K * (snd (mvt_halve g K I) - fst (mvt_halve g K I))
            ≤ nF (g (snd (mvt_halve g K I)) - g (fst (mvt_halve g K I))))).
Lemma mvt_nested_length (g : R -> F) (K : R) (k : nat)
  : snd (mvt_nested g K k) - fst (mvt_nested g K k) = half_pow k.
```

(L4) the point form for curves: some `c ∈ [0, 1]` with
`‖g 1 − g 0‖ ≤ ‖D c 1‖`.

```coq
Theorem mvt_curve_point (g : R -> F) (D : R -> R -> F)
  (hd : forall t, 0 ≤ t -> t ≤ 1 -> HasFDerivAt Rabs nF g t (D t))
  : {c : R & prod (prod (0 ≤ c) (c ≤ 1)) (nF (g 1 - g 0) ≤ nF (D c 1))}.
```

(L5) F2 on a segment of `E`, and (L6) F3, Wang's form with the operator
norm.

```coq
(* over normed E, F *)
Theorem mean_value_point (f : E -> F) (L : E -> E -> F) (x y : E)
  (hd : forall t, 0 ≤ t -> t ≤ 1
        -> HasFDerivAt nE nF f (x + scalar t (y - x)) (L (x + scalar t (y - x))))
  : {t : R & prod (prod (0 ≤ t) (t ≤ 1))
      (nF (f y - f x) ≤ nF (L (x + scalar t (y - x)) (y - x)))}.
Corollary mean_value_op_norm (f : E -> F) (L : E -> E -> F)
  `{hL : forall z, IsBoundedLinear (K := R) nE nF (L z)} (x y : E)
  (hd : forall t, 0 ≤ t -> t ≤ 1
        -> HasFDerivAt nE nF f (x + scalar t (y - x)) (L (x + scalar t (y - x))))
  : {t : R & prod (prod (0 ≤ t) (t ≤ 1))
      (nF (f y - f x) ≤ op_norm (K := R) nE nF (L (x + scalar t (y - x))) * nE (y - x))}.
```

**Already in Quince.**

- `Differential/MeanValueCurve.v`: `mvi_curve` (the bound form, by
  continuous induction); `Differential/MeanValueIneq.v`:
  `fderiv_segment`, `mean_value_ineq`.
- `Differential/FDeriv.v`: `HasFDerivAt`, `fremainder`.
- `Analysis/MonotoneContinuity.v`: `halve_step`, `nested`,
  `nested_lo_le_hi`, the model for R2–R3.
- `Analysis/HalfPow.v`: `half_pow`, `half_pow_small`;
  `Reals/Derived.v`: `Rle_lt_dec`; `Reals/Completeness.v`:
  `completeness`.
- `Functional/OperatorNorm.v`: `op_norm`, `op_norm_le`.

Quince lacks only the point form. No statement of it exists in the
theories or in another section's map.

**Obstacles.**

- No `ExcludedMiddle` and no choice: the bisection decides by
  `Rle_lt_dec`, and `c` is data. The proof is constructive relative to
  `R`'s decidable order, which `standards/proofs.md` says is of LPO
  strength.
- Wang's `f` is on an open `U`; Quince's maps are total (row (a4) is
  absent), and the derivative at the ends of the segment is two-sided,
  as in (b1).

**Split.** One sub-node, (b1a x1): L1–L6 in one file, for instance
`Differential/MeanValuePoint`. Locators: Wang 2.2.3, p. 7.

**Faults in the source.** None found in 2.2.3 (rendered p. 7).

**Checked against.** Wang, *Banach Calculus*, pp. 2, 7 (rendered pages). The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The inverse function theorem (b2a)

Continues "The mean value inequality", whose route steps 5–6 and
"Landed (b2)" note describe (b2).

**Statements.**

- (F1) Wang 3.2, p. 10: for `f : (U ⊂ E) → F` of class `Cᵖ` (`p ≥ 1`)
  between Banach spaces with `f' (x₀) : E → F` an isomorphism, `f` is
  locally `Cᵖ` invertible at `x₀`. On p. 11, after normalising `x₀ = 0`,
  `f (0) = 0`, `F = E`, `f' (0) = I_E`: `f` restricted to `V` is a
  homeomorphism onto `B_{r/2} (0)`, `(f⁻¹)' (b) = f' (f⁻¹ (b))⁻¹`, and
  `f⁻¹ ∈ Cᵖ (B_{r/2} (0), E)`. `C¹` is defined on p. 5 (`f'` continuous
  into `L (E, F)`), `Cᵖ` in 2.3.2, p. 8 (text only).
- (F2) Lebl, Theorem 8.5.1, p. 51: for `U ⊂ Rⁿ` open, `f : U → Rⁿ`
  continuously differentiable, `p ∈ U` with `f' (p)` invertible, there
  are open `V`, `W` with `p ∈ V ⊂ U`, `f (V) = W`, `f|_V` one-to-one;
  its inverse `g : W → V` is continuously differentiable with
  `g' (y) = (f' (x))⁻¹` for `x ∈ V`, `y = f (x)`.
- Forms to prove (this hint's departures): maps are total; `W` is the
  open ball `‖y − f x₀‖ < s` and `V` the open set
  `‖x − x₀‖ < r ∧ ‖f x − f x₀‖ < s`. (F3) `inverse_function_open`: `g`
  inverts `f` between them and is differentiable at every `y ∈ W` with
  the inverse of `L (g y)`. (F4) `inverse_function_c1`: for `L`
  continuous near `x₀`, `y ↦ g' (y)` is continuous on `W`, stated
  pointwise (`‖Dg y' w − Dg y w‖ ≤ ε ‖w‖`), which is continuity for the
  operator norm by `bl_norm_least`. (F5) Wang's `Cᵖ`: blocked.

**Route.**

1. (R1) From (b2): `strict_of_deriv` and `lipschitz_near` give the
   closed ball of radius `r` on which `f − A` is
   `1 / (2 (K_B + 1))`-Lipschitz (`A = L x₀`), and `ift_inverse` the
   inverse `g`, unique in that ball, for `‖y − f x₀‖ ≤ ift_radius K_B r`.
2. (R2) Take `s = ift_radius K_B r`. By `inverse_function_lipschitz`,
   `‖g y − x₀‖ ≤ 2 K_B ‖y − f x₀‖ < 2 K_B s < r`, so `g` maps `W` into
   the open ball, and uniqueness gives `g (f x) = x` on `V`.
3. (R3) At `x = g y`, `‖L x v − A v‖ ≤ c ‖v‖` with
   `c = 1 / (2 (K_B + 1))`, and `c K_B ≤ 1/2 < 1`, so
   `invertible_open` inverts `L x` (`perturb_inv`), with
   `‖Dg y w‖ ≤ 2 K_B ‖w‖`.
4. (R4) L1 (`fderiv_right_inverse`, new): if `f ∘ g = id` near `y`, `g`
   is Lipschitz at `y` and `f` has derivative `C` at `g y` with inverse
   `B'`, then `g (y') − g (y) − B' (y' − y) = − B' (r_f (h))` with
   `h = g (y') − g (y)` and `‖h‖ ≤ K ‖y' − y‖`, so `B'` is `g`'s
   derivative. This generalizes `inverse_function_deriv`'s argument
   (Lebl, p. 53) from `f x₀` to every `y`.
5. (R5) L2 (`inverse_op_continuous`): `inverse_continuous` of
   `Differential/InverseDeriv`, centred at `L x` with inverse `Dg x`,
   bounds `‖Dg z w − Dg x w‖` by a constant times
   `sup ‖L z − L x‖` (as `c`). Compose with `g`'s Lipschitz bound for F4.
6. (R6) `Cᵖ` (F5) needs `p`-th derivatives (the higher-derivatives row):
   `g' = inv ∘ L ∘ g`, with inversion smooth on the invertibles, by
   induction on `p`, as Wang's last paragraph of 3.2 (p. 11) does.

Tested by hand: `f x = x³` on `R` at `x₀ = 1`: `L z v = 3 z² v`,
`g y = y^(1/3)`, and `g' (y) = 1 / (3 g (y)²)`, the inverse of
`L (g y)`, as F3 says.

**Lemmas in build order.**

(L1) a Lipschitz local right inverse is differentiable with the inverse
derivative; (L2) inverses of a continuous family of operators vary
continuously.

```coq
(* over normed E, F *)
Lemma fderiv_right_inverse (f : E -> F) (g : F -> E) (y : F) (C : E -> F) (B' : F -> E)
  (hC : IsInverseOp nE nF C B') (hf : HasFDerivAt nE nF f (g y) C)
  (K d : R) (pd : 0 < d)
  (hK : forall y', nF (y' - y) < d -> nE (g y' - g y) ≤ K * nF (y' - y))
  (hfg : forall y', nF (y' - y) < d -> f (g y') = y')
  : HasFDerivAt nF nE g y B'.
Lemma inverse_op_continuous (L : E -> E -> F) (Dg : E -> F -> E) (x0 x : E) (r0 : R)
  (hinv : forall z, nE (z - x0) < r0 -> IsInverseOp nE nF (L z) (Dg z))
  (hx : nE (x - x0) < r0)
  (hL : forall eps, 0 < eps -> merely {d : R & prod (0 < d)
         (forall z v, nE (z - x) < d -> nF (L z v - L x v) ≤ eps * nE v)})
  : forall eps, 0 < eps -> merely {d : R & prod (0 < d)
      (forall z w, nE (z - x0) < r0 -> nE (z - x) < d -> nE (Dg z w - Dg x w) ≤ eps * nF w)}.
```

(L3) F3 and (L4) F4, over this context:

```coq
Context `{Funext} {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} (nE : E -> R) (nF : F -> R) `{!IsBanach E nE}
  `{!IsNormed F nF} (f : E -> F) (L : E -> E -> F) (x0 : E) (r0 : R) (pr0 : 0 < r0)
  (hd : forall z, nE (z - x0) < r0 -> HasFDerivAt nE nF f z (L z))
  (B : F -> E) `{!IsBoundedLinear (K := R) nF nE B}
  (hBA : forall v, B (L x0 v) = v) (hAB : forall w, L x0 (B w) = w)
  (KB : R) (hK0 : 0 ≤ KB) (hK : forall w, nE (B w) ≤ KB * nF w)
  (hc : forall eps, 0 < eps -> merely {d : R & prod (0 < d)
         (forall z v, nE (z - x0) < d -> nF (L z v - L x0 v) ≤ eps * nE v)}).
Theorem inverse_function_open
  : merely {r : R & {s : R & {g : F -> E & {Dg : F -> F -> E &
      prod (prod (0 < r) (0 < s))
      (prod (prod
        (forall y, nF (y - f x0) < s
           -> prod (prod (nE (g y - x0) < r) (f (g y) = y))
                (forall x, nE (x - x0) ≤ r -> f x = y -> x = g y))
        (forall x, nE (x - x0) < r -> nF (f x - f x0) < s -> g (f x) = x))
        (forall y, nF (y - f x0) < s
           -> prod (IsInverseOp nE nF (L (g y)) (Dg y)) (HasFDerivAt nF nE g y (Dg y))))}}}}.
Theorem inverse_function_c1
  (hL : forall x, nE (x - x0) < r0 -> forall eps, 0 < eps -> merely {d : R & prod (0 < d)
         (forall z v, nE (z - x) < d -> nF (L z v - L x v) ≤ eps * nE v)})
  : merely {r : R & {s : R & {g : F -> E & {Dg : F -> F -> E &
      prod (prod (0 < r) (0 < s))
      (prod (forall y, nF (y - f x0) < s
              -> prod (prod (nE (g y - x0) < r) (f (g y) = y))
                   (prod (IsInverseOp nE nF (L (g y)) (Dg y)) (HasFDerivAt nF nE g y (Dg y))))
        (forall y, nF (y - f x0) < s -> forall eps, 0 < eps -> merely {d : R & prod (0 < d)
           (forall y' w, nF (y' - f x0) < s -> nF (y' - y) < d
            -> nE (Dg y' w - Dg y w) ≤ eps * nF w)}))}}}}.
```

**Already in Quince.**

- `Differential/StrictDeriv.v`: `IsStrictAt`, `strict_of_deriv`;
  `Differential/MeanValueIneq.v`: `lipschitz_near`.
- `Differential/InverseFunction.v`: `ift_inverse`, `ift_inverse_spec`,
  `ift_radius`, `inverse_function`; `Differential/InverseFunctionDeriv.v`:
  `inverse_function_lipschitz`, `inverse_function_deriv`,
  `inverse_function_fderiv` (the derivative at `f x₀` only).
- `Differential/OperatorInverse.v`: `IsInverseOp`, `invertible_open`,
  `perturb_inv`, `inverse_bound`; `Differential/InverseDeriv.v`:
  `inverse_continuous`.
- `Differential/FDerivChain.v`: `fderiv_continuous`, for the openness of
  `V`; `Functional/BoundedLinearSpace.v`: `bl_norm_least`.

Quince lacks the derivative away from `f x₀`, the open sets, the
continuity of the derivative, and every `Cᵖ` statement.

**Obstacles.**

- No `ExcludedMiddle`, no choice; `Funext` and completeness of `E`
  through (b2)'s closed ball.
- With `hC : IsInverseOp nE nF C B'` in context, instance search for
  `IsModuleHom C` can run to the memory cap; `pose proof (fst (fst hC))`
  first (`pitfalls.md`, Instance search: searches that do not end, entry
  of 2026-11-07).
- `InverseFunction`'s lemmas take section variables in an order that
  depends on which they use; check with `About` (the "Landed (b2)" note).
- F5 (`Cᵖ`) is blocked on the higher-derivatives row, which needs
  section 27's normed spaces (b); both are absent.

**Split.**

- (b2a x1): L1, L3. Wang 3.2, pp. 10–11; Lebl 8.5.1, p. 51, and its
  proof, pp. 51–53.
- (b2a x2): L2, L4. Lebl, proof of 8.5.1, pp. 53–54; Lebl,
  Proposition 8.2.6, pp. 23–24.
- (b2a x3), blocked: Wang's `Cᵖ`, p. 11, after the higher-derivatives
  row.

**Faults in the source.** Wang, p. 11 (rendered), in the proof of 3.2:

- `|x₁ − x₂| = |y₁ − y₂ + g (x₁) − g (x₂)| < |y₁ − y₂| + ½ |x₁ − x₂|`
  is false when `x₁ = x₂` (it reads `0 < 0`); the correct inequality is
  `≤`, giving `|x₁ − x₂| ≤ 2 |y₁ − y₂|`. The same holds for `|x₁| < 2 |y₁|`
  at `x₁ = 0`. Checked by substituting `x₁ = x₂`.
- The display `f(a)⁻¹ (y − b) − (f⁻¹ (y) − f⁻¹ (b)) = f(a)⁻¹ o(x − a)`
  should read `f' (a)⁻¹`: the inverse of the derivative, not of the
  value. Checked against the line above it, `f (x) − f (a) − f' (a) (x − a) = o (x − a)`.
- The limit bound ends `≤ 0 · ½ = 0`; the factor
  `|x − a| / |y − b|` is at most `2` by the first estimate, so it should
  read `0 · 2`. The conclusion is unaffected.

**Checked against.** Wang, *Banach Calculus*, pp. 5, 10–11 (rendered pages),
p. 8 (page text); Lebl, *Basic Analysis II*, p. 51 (rendered pages), pp. 23,
51 (page text). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The implicit function theorem (b3a)

Continues "The mean value inequality", whose route step 7 and
"Landed (b3)" note describe (b3).

**Statements.**

- (F1) Wang 3.3, p. 11: for `U ⊂ E`, `V ⊂ F` open in Banach spaces,
  `f : U × V → G` of class `Cᵖ` and `D₂ f (a, b) ∈ L (F, G)` an
  isomorphism, there is a unique continuous `g : U₀ → V` on a possibly
  smaller open `U₀ ∋ a` with `g (a) = b` and `f (x, g (x)) = f (a, b)`,
  and `g` is `Cᵖ`. Uniqueness is left as Exercise 13, p. 11.
- (F2) Lebl, Theorem 8.5.6, p. 55: for `U ⊂ Rⁿ⁺ᵐ` open, `f : U → Rᵐ` in
  `C¹ (U)`, `f (p, q) = 0` and `∂ (f₁, …, fₘ) / ∂ (y₁, …, yₘ) (p, q) ≠ 0`,
  there are open `W ∋ p`, `W' ∋ q` with `W × W' ⊂ U` and `g ∈ C¹ (W)`,
  `g : W → W'`, `g (p) = q`, such that for every `x ∈ W`, `g (x)` is the
  unique point of `W'` with `f (x, g (x)) = 0`; and
  `g' (p) = − (A_y)⁻¹ A_x` for `[A_x A_y] = f' (p, q)`.
- Forms to prove (this hint's): (F3) `implicit_function_lipschitz`,
  (b3)'s conclusion with `g` Lipschitz on its ball; (F4)
  `implicit_unique_continuous`, Wang's uniqueness: a continuous `h` with
  `h (a) = b` solving the equation on the ball equals `g`; (F5)
  `implicit_function_c1`: Lebl's theorem in Banach spaces, with
  uniqueness in the open ball `‖y − b‖ < r` and the derivative at every
  `x` of the ball, `g' (x) u = − C_x (L (x, g x) (u, 0))`. Lebl states the
  derivative at `p` only; F5's form at every `x` is the same theorem
  applied at `(x, g x)`, so it is sharper as stated. (F6) Wang's `Cᵖ`:
  blocked.

**Route.**

1. (R1) F3: the lift's local inverse from (b3)
   (`implicit_lift`, `lift_inverse`) is Lipschitz by
   `inverse_function_lipschitz`; `g x` is its second component at
   `(x, f (a, b))`, so `g` is Lipschitz.
2. (R2) F4 by continuous induction along the segment from `a` to `x`,
   in the style of `MeanValueCurve`: shrink `s` so that
   `‖g − b‖ ≤ r/2` on the ball (F3). Let `c` be the least upper bound of
   the `t ∈ [0, 1]` up to which `h = g` on the segment. Continuity of
   `h` at `c` puts `h` within `r/2 + ε ≤ r` of `b` near `c`, where
   uniqueness in the `r`-ball gives `h = g`, at `c` and a little past
   it; `Rle_lt_dec` refutes `c < 1`. The proposition `h = g` is a path
   in `F`; truncate it, as `mvi_curve`'s set is `merely (…)`.
3. (R3) F5: the lift `(x, y) ↦ (x, f (x, y))` has derivative
   `(u, v) ↦ (u, L (x, y) (u, v))`, inverted by
   `(u, z) ↦ (u, C_x (z − L (x, y) (u, 0)))` (`lift_inverse`'s formula at
   `(x, y)`). (b2a x1)'s `inverse_function_open` on `E × F` gives the
   inverse's derivative at every point of its ball, and the chain rule
   through `x ↦ (x, f (a, b))` (`fderiv_pair_const`) gives
   `g' (x) u = − C_x (L (x, g x) (u, 0))`. Continuity from (b2a x2).
4. (R4) F6 (`Cᵖ`): after the higher-derivatives row, from (b2a x3).

Tested by hand: `f (x, y) = x² + y² − 1` at `(a, b) = (0, 1)`, with
`g x = √(1 − x²)`. The continuous `h = −√(1 − x²)` is excluded by
`h (0) = b`, and a jump to the lower branch is excluded by continuity,
as F4 says.

**Lemmas in build order.**

(L1) F3, over (b3)'s hypotheses:

```coq
Context `{Funext} {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R)
  (nF : F -> R) (nG : G -> R) `{!IsBanach E nE} `{!IsBanach F nF} `{!IsNormed G nG}
  (f : E * F -> G) (D : E * F -> G) (C : G -> F)
  `{!IsBoundedLinear (K := R) (prod_norm nE nF) nG D} `{!IsBoundedLinear (K := R) nG nF C}
  (hCD : forall w, C (D (0, w)) = w) (hDC : forall z, D (0, C z) = z) (a : E) (b : F)
  (hs : IsStrictAt (prod_norm nE nF) nG f D (a, b)).
Theorem implicit_function_lipschitz
  : merely {r : R & {s : R & {K : R & {g : E -> F &
      prod (prod (prod (0 < r) (0 < s)) (g a = b))
      (prod (forall x, nE (x - a) < s
               -> prod (prod (nF (g x - b) ≤ r) (f (x, g x) = f (a, b)))
                    (forall y, nF (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x))
        (forall x x', nE (x - a) < s -> nE (x' - a) < s
           -> nF (g x - g x') ≤ K * nE (x - x')))}}}}.
```

(L2) F4, Wang's uniqueness among continuous solutions:

```coq
(* over normed E, F, G, f : E * F -> G, a : E, b : F *)
Theorem implicit_unique_continuous (g h : E -> F) (r s : R) (pr : 0 < r)
  (hg : forall x, nE (x - a) < s
        -> prod (prod (nF (g x - b) ≤ r / 2) (f (x, g x) = f (a, b)))
             (forall y, nF (y - b) ≤ r -> f (x, y) = f (a, b) -> y = g x))
  (hha : h a = b) (hh : forall x, nE (x - a) < s -> f (x, h x) = f (a, b))
  (hcont : forall x, nE (x - a) < s -> forall eps, 0 < eps
           -> merely {d : R & prod (0 < d)
                (forall x', nE (x' - x) < d -> nF (h x' - h x) < eps)})
  : forall x, nE (x - a) < s -> h x = g x.
```

(L3) F5, Lebl's theorem with `g` `C¹` on the ball:

```coq
Context `{Funext} {E F G : Type} `{Plus E, Zero E, Neg E, Scalar R E}
  `{Plus F, Zero F, Neg F, Scalar R F} `{Plus G, Zero G, Neg G, Scalar R G} (nE : E -> R)
  (nF : F -> R) (nG : G -> R) `{!IsBanach E nE} `{!IsBanach F nF} `{!IsNormed G nG}
  (f : E * F -> G) (L : E * F -> E * F -> G) (C : G -> F)
  `{!IsBoundedLinear (K := R) nG nF C} (a : E) (b : F)
  (hCD : forall w, C (L (a, b) (0, w)) = w) (hDC : forall z, L (a, b) (0, C z) = z)
  (r0 : R) (pr0 : 0 < r0)
  (hd : forall z, prod_norm nE nF (z - (a, b)) < r0
        -> HasFDerivAt (prod_norm nE nF) nG f z (L z))
  (hL : forall z, prod_norm nE nF (z - (a, b)) < r0 -> forall eps, 0 < eps
        -> merely {d : R & prod (0 < d)
             (forall z' v, prod_norm nE nF (z' - z) < d
              -> nG (L z' v - L z v) ≤ eps * prod_norm nE nF v)}).
Theorem implicit_function_c1
  : merely {r : R & {s : R & {K : R & {g : E -> F & {Cx : E -> G -> F &
      prod (prod (prod (0 < r) (0 < s)) (g a = b))
      (prod (forall x, nE (x - a) < s
               -> prod (prod (nF (g x - b) < r) (f (x, g x) = f (a, b)))
                    (forall y, nF (y - b) < r -> f (x, y) = f (a, b) -> y = g x))
        (prod (forall x x', nE (x - a) < s -> nE (x' - a) < s
                -> nF (g x - g x') ≤ K * nE (x - x'))
          (forall x, nE (x - a) < s
             -> prod (prod (forall w, Cx x (L (x, g x) (0, w)) = w)
                           (forall z, L (x, g x) (0, Cx x z) = z))
                  (prod (HasFDerivAt nE nF g x (fun u => - Cx x (L (x, g x) (u, 0))))
                     (forall eps, 0 < eps -> merely {d : R & prod (0 < d)
                        (forall x' u, nE (x' - a) < s -> nE (x' - x) < d
                         -> nF (Cx x' (L (x', g x') (u, 0)) - Cx x (L (x, g x) (u, 0)))
                            ≤ eps * nE u)})))))}}}}}.
```

**Already in Quince.**

- `Differential/ImplicitFunction.v`: `implicit_function`,
  `implicit_function_of_deriv`; `Differential/ImplicitLift.v`:
  `implicit_lift`, `strict_implicit_lift`, `fderiv_pair_const`,
  `lift_inverse`.
- `Differential/InverseFunctionDeriv.v`: `inverse_function_lipschitz`.
- `Differential/MeanValueCurve.v`: `mvi_curve`, the model for the
  continuous induction of R2.

Quince lacks every part: `implicit_function` proves no continuity of `g`
(its header says so) and the derivative at `a` only.

**Obstacles.**

- No `ExcludedMiddle`, no choice. R2's case split is on order
  (`Rle_lt_dec`), not on `h x = g x`.
- On `E × F`, `IsMetric (norm_dist (prod_norm nE nF))` by search can run
  without end; give it as a local instance (`pitfalls.md`, Instance
  search: searches that do not end, entry of 2026-11-07).
- F6 is blocked on the higher-derivatives row.

**Split.**

- (b3a x1), ready over (b3) and (b2): L1, L2. Wang 3.3 and Exercise 13,
  p. 11.
- (b3a x2), after (b2a x1) and (b2a x2): L3. Lebl 8.5.6, p. 55, and its
  proof, pp. 55–57.
- (b3a x3), blocked: Wang's `Cᵖ`, p. 11, after the higher-derivatives
  row and (b2a x3).

**Faults in the source.** None found in 3.3's statement (rendered
p. 11). Its proof says only that `g` is `Cᵖ` because `h` is, and leaves
uniqueness to Exercise 13; R2 supplies the uniqueness.

**Checked against.** Wang, *Banach Calculus*, p. 11 (rendered pages); Lebl,
*Basic Analysis II*, p. 55 (rendered pages), p. 55 (page text). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The inverse and implicit function theorems on `R`ⁿ (b4a)

Continues "The mean value inequality", whose "Landed (b4)" note
describes (b4). Blocked on (b2a x1–x2) and (b3a x2), of which it is the
case; so this hint gives statements and a split.

**Statements.**

- (F1) Lebl, Theorem 8.5.1, p. 51, as in (b2a)'s F2.
- (F2) Lebl, Theorem 8.5.6, p. 55, as in (b3a)'s F2.
- Forms to prove (this hint's): F1 concludes `IsC1DiffeoOn V W f g Df Dg`
  of `Differential/C1Diffeo`, the shape the change of variables uses.
  F2 is on `fvec n * fvec m` under `prod_norm` of Euclidean norms,
  since no concatenation `fvec n * fvec m ≃ fvec (n + m)` exists (the
  "Landed (b4)" note); Lebl's `f (p, q) = 0` becomes
  `f (x, g x) = f (a, b)`. Lebl's determinant condition becomes an
  inverse (`Ainv`, or `C`), because over `R` the library has no inverse
  from `det A ≠ 0`.

**Lemmas in build order.**

(L1) F1, (L2) F2:

```coq
(* in a section with `{Funext} and #[local] Existing Instance isinnerproduct_dot *)
Theorem inverse_function_rn_diffeo {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
  (f : fvec (R := R) n -> fvec n) (Df : fvec (R := R) n -> matrix (R := R) n n)
  (hd : forall x, U x -> HasDerivativeAt f x (matrix_apply (Df x)))
  (hc : forall x, U x -> forall i, continuous_at_vec (fun z => Df z i) x)
  (p : fvec n) (up : U p) (Ainv : matrix (R := R) n n)
  (hl : matrix_mult Ainv (Df p) = identity_matrix n)
  (hr : matrix_mult (Df p) Ainv = identity_matrix n)
  : merely {V : fvec n -> HProp & {W : fvec n -> HProp & {g : fvec n -> fvec n &
      {Dg : fvec n -> matrix (R := R) n n &
      prod (prod (V p) (forall x, V x -> U x)) (IsC1DiffeoOn V W f g Df Dg)}}}}.
Theorem implicit_function_rn_c1 {n m : nat}
  (f : fvec (R := R) n * fvec (R := R) m -> fvec (R := R) m)
  (L : fvec (R := R) n * fvec (R := R) m -> fvec (R := R) n * fvec (R := R) m -> fvec (R := R) m)
  (C : fvec (R := R) m -> fvec (R := R) m)
  `{!IsModuleHom (R := R) C} (a : fvec (R := R) n) (b : fvec (R := R) m)
  (hCD : forall w, C (L (a, b) (0, w)) = w) (hDC : forall z, L (a, b) (0, C z) = z)
  (r0 : R) (pr0 : 0 < r0)
  (hd : forall z, prod_norm (inner_norm dot) (inner_norm dot) (z - (a, b)) < r0
        -> HasFDerivAt (prod_norm (inner_norm dot) (inner_norm dot)) (inner_norm dot) f z (L z))
  (hL : forall z, prod_norm (inner_norm dot) (inner_norm dot) (z - (a, b)) < r0
        -> forall eps, 0 < eps -> merely {d : R & prod (0 < d)
             (forall z' v, prod_norm (inner_norm dot) (inner_norm dot) (z' - z) < d
              -> inner_norm dot (L z' v - L z v)
                 ≤ eps * prod_norm (inner_norm dot) (inner_norm dot) v)})
  : merely {W : fvec n -> HProp & {W' : fvec m -> HProp & {g : fvec n -> fvec m &
      {Dg : fvec n -> matrix (R := R) m n &
      prod (prod (prod (IsOpenVec W) (IsOpenVec W')) (prod (prod (W a) (W' b)) (g a = b)))
      (prod (forall x, W x -> prod (prod (W' (g x)) (f (x, g x) = f (a, b)))
                               (forall y, W' y -> f (x, y) = f (a, b) -> y = g x))
        (prod (forall x, W x -> HasDerivativeAt g x (matrix_apply (Dg x)))
          (prod (forall x, W x -> forall i, continuous_at_vec (fun z => Dg z i) x)
            (forall u, matrix_apply (Dg a) u = - C (L (a, b) (u, 0))))))}}}}.
```

**Already in Quince.** `Differential/InverseFunctionRn.v`:
`inverse_function_rn`, `dot_lt_of_norm_lt`, `norm_lt_of_dot_lt`;
`Differential/ImplicitFunctionRn.v`: `implicit_function_rn`;
`Differential/FDerivEuclid.v`: `fderiv_iff_deriv`;
`Differential/C1Diffeo.v`: `IsC1DiffeoOn`; `Algebra/MatrixRing.v`:
`matrix_of_hom`; `Analysis/FrechetDerivative.v`: `continuous_at_vec`;
`Analysis/OpenVec.v`: `IsOpenVec`.

**Obstacles.** `isinnerproduct_dot` is not a global instance; declare it
`#[local] Existing Instance` (`pitfalls.md`, Instance search: missing or
wrong instances). Continuity of the rows of `Dg` comes from the operator
continuity of (b2a x2) through `dot_lt_of_norm_lt`.

**Split.** (b4a x1): L1, after (b2a x2); Lebl 8.5.1, p. 51. (b4a x2):
L2, after (b3a x2); Lebl 8.5.6, p. 55.

**Checked against.** Lebl, *Basic Analysis II*, pp. 51, 55 (rendered pages).
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Higher derivatives as bounded multilinear maps

**Statements.** Wang (2012), 2.3, pp. 7–8, read in the PDF:

- The second derivative is the derivative of `x ↦ f' (x)`, an element of
  `L(E, L(E, F)) = L(E, E; F)`; the `p`-th is a bounded `p`-linear map.
- 2.3.1: for `f ∈ C²` the second derivative is symmetric. The proof goes
  through the second difference `f (x + th + sk) - f (x + th) - f (x + sk) + f x`
  divided by `ts`. Exercise 10: `f⁽ᵖ⁾ (x)` is symmetric for `f ∈ Cᵖ`.
- 2.3.3: Taylor's formula with integral remainder for `Cᵖ⁺¹` maps,
  `f (x + h) = Σ_{k ≤ p} f⁽ᵏ⁾ (x) h⁽ᵏ⁾ / k! + ∫₀¹ (1 - t)ᵖ / p! f⁽ᵖ⁺¹⁾ (x + th) h⁽ᵖ⁺¹⁾ dt`;
  Exercise 11 bounds the remainder by
  `max ‖f⁽ᵖ⁺¹⁾‖ ‖h‖ᵖ⁺¹ / (p + 1)!`.

Cartan, *Differential Calculus*, part I, is closed and not read; its
contents are cited from memory.

**Route.**

1. Avoid a norm on `L(E, F)` by stating the derivative of a `k`-linear
   valued map pointwise and uniformly: `Q` is the derivative of
   `x ↦ P x` at `x` when, for every `ε`, merely a `δ` gives
   `‖P (x + h) vs - P x vs - Q (vs, h)‖ ≤ ε ‖h‖ Π ‖vᵢ‖` for `‖h‖ < δ` and
   all `vs`. This is Fréchet differentiability in the multilinear norm,
   with the norm unfolded. Section 27 (b)'s norm, once it exists,
   restates it as `HasFDerivAt`.
2. A derivative tower `D` of order `n` is a family with `D 0 x _ = f x`
   and `D (k + 1) x` the derivative of `D k` for `k < n`. `D 1` is the
   Fréchet derivative (`derivtower_one`), and fixing the last argument
   shifts a tower down by one (`derivtower_shift`). The new argument goes
   last, through `Hierarchy/FinSnoc.fin_snoc`.
3. Schwarz, by this hint's route: apply the mean value inequality of
   the mean value row to `s ↦ f (x + su + tv) - f (x + su)` and compare with
   `D 2 x (u, v)`, then exchange the roles of `u` and `v`. The second
   difference is symmetric in `u` and `v`. The route needs only `D 2` at
   `x` and `D 1` near `x`. Wang's route writes the second difference as
   integrals of `f'` and asks `C²`; the mean value route avoids the
   Banach-valued integral.
4. Symmetry of order `k`: induction with step 2, as
   `Tensor/HigherDerivative.derivative_form_symmetric` does on `R`ⁿ.
   Exchanging the last two arguments is step 3 applied to the shifted
   tower, and the others come from the induction hypothesis.
5. Taylor with a little-o remainder: induction on `n`, applying the mean
   value inequality to the remainder, whose derivative is the
   remainder of order `n - 1` of the derivative.
6. The integral remainder needs an integral of `F`-valued maps (Wang
   2.2), which Quince lacks. Prove it for real-valued `f`, where
   section 5's `RiemannInt` applies: integrate by parts
   (`Analysis/IntegrationRules.RiemannInt_by_parts`) `n` times along
   `t ↦ f (x + th)`, as `Analysis/Taylor` does for the Lagrange form.
   The `F`-valued case waits for a Banach-valued integral (see
   Obstacles).
7. On `R`ⁿ, a tower agrees with section 16's `derivative_form` of the
   iterated partials.

**Lemmas in build order.**

```coq
(* over `{Funext}, normed E, F *)
Definition HasFDerivML {k : nat} (P : E -> (Fin k -> E) -> F) (x : E)
  (Q : (Fin (S k) -> E) -> F) : Type
  := prod (IsBoundedMultilinear nE nF Q)
       (forall eps : R, 0 < eps -> merely {d : R & prod (0 < d)
          (forall h, nE h < d -> forall vs : Fin k -> E,
             nF (P (x + h) vs - P x vs - Q (fin_snoc vs h))
               ≤ eps * nE h * prod_fin k (fun i => nE (vs i)))}).
Definition IsDerivTower (n : nat) (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F)
  : Type
  := prod (forall x vs, D 0%nat x vs = f x)
          (forall (k : nat) (x : E), (k < n)%nat -> HasFDerivML (D k) x (D (S k) x)).
Lemma derivtower_one (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F) (n : nat)
  (hD : IsDerivTower (S n) f D) (x : E)
  : HasFDerivAt nE nF f x (fun v => D 1%nat x (fun _ => v)).
Lemma derivtower_shift (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F) (n : nat)
  (hD : IsDerivTower (S n) f D) (vs0 : E)
  : IsDerivTower n (fun x => D 1%nat x (fun _ => vs0)) (fun k x vs => D (S k) x (fin_snoc vs vs0)).
Definition swap_last {k : nat} (vs : Fin (S (S k)) -> E) : Fin (S (S k)) -> E
  := fin_snoc (fin_snoc (fun l => vs (inl (inl l))) (vs (inr tt))) (vs (inl (inr tt))).
Theorem schwarz (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F)
  (hD : IsDerivTower 2 f D) (x : E) (vs : Fin 2 -> E)
  : D 2%nat x (swap_last vs) = D 2%nat x vs.
Theorem derivtower_swap_last (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F)
  (n : nat) (hD : IsDerivTower n f D) (k : nat) (hk : (S (S k) <= n)%nat) (x : E)
  (vs : Fin (S (S k)) -> E)
  : D (S (S k)) x (swap_last vs) = D (S (S k)) x vs.
Fixpoint taylor_sum (D : forall k : nat, E -> (Fin k -> E) -> F) (x h : E) (n : nat) : F
  := match n with
     | O => D 0%nat x (fun _ => h)
     | S m => taylor_sum D x h m + scalar (/ Rfact (S m)) (D (S m) x (fun _ => h))
     end.
Theorem taylor_little_o (f : E -> F) (D : forall k : nat, E -> (Fin k -> E) -> F) (n : nat)
  (hD : IsDerivTower n f D) (x : E)
  : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d)
      (forall h, nE h < d -> nF (f (x + h) - taylor_sum D x h n) ≤ eps * pow (nE h) n)}.

(* over `{Funext} `{ExcludedMiddle}, normed E *)
Theorem taylor_integral (f : E -> R) (D : forall k : nat, E -> (Fin k -> E) -> R) (n : nat)
  (hD : IsDerivTower nE Rabs (S n) f D) (x h : E)
  (pr : Riemann_integrable
          (fun t => pow (1 - t) n / Rfact n * D (S n) (x + scalar t h) (fun _ => h)) 0 1)
  : f (x + h) = taylor_sum D x h n
      + RiemannInt (fun t => pow (1 - t) n / Rfact n * D (S n) (x + scalar t h) (fun _ => h))
          0 1 pr.
```

**Already in Quince.**

- `Tensor/Multilinear` (`IsMultilinear`, `multilinear_zero`) and `Hierarchy/Update` (`update`)
  `Hierarchy/FinSnoc` (`fin_snoc`, `fin_snoc_eta`) and
  `Tensor/MultilinearExpand` (`fin_snoc_update_last`).
- `Tensor/ArrayForm.swap_at` exchanges adjacent arguments, but only on
  `fvec n`. Generalise it to any type of entries (it uses only `fin_snoc`)
  rather than keep `swap_last` as a copy.
- `Tensor/HigherDerivative` (`derivative_form`,
  `derivative_form_symmetric`), `Tensor/IteratedDirectional` and
  `Analysis/SecondPartials.hessian_symmetric` are the `R`ⁿ case; step 7
  connects them.
- `Analysis/TaylorPoly.Rfact`, `Analysis/Taylor.taylor_lagrange` and
  `Analysis/IntegrationRules.RiemannInt_by_parts` for step 6.
- `LinearAlgebra/PermSum.prod_fin` for the multilinear bound.

**Obstacles.**

- Missing prerequisite: an integral of continuous maps `[a, b] → F`
  into a Banach space (Wang 2.2: Riemann sums, Cauchy by uniform
  continuity). Section 5's integral is real-valued. The integral needs
  uniform continuity of a continuous map from `[a, b]` into a metric
  space; section 5's Heine–Cantor is for `R → R` and section 12's
  compact-metric row (with Heine–Cantor) is absent. The map row has no
  node for this integral. It is reported to the lead rather than added
  here; until it exists, the integral remainder is stated for real
  values.
- `fin_snoc` needs no `Funext`, but `fin_snoc_eta` does, so the
  statements on towers that use it do too.
- `ExcludedMiddle` enters only in step 6, through section 5's integral
  (`continuity_implies_RiemannInt`, `FTC_Riemann`).
- `taylor_sum` scales by `/ Rfact (S m)`; `Rfact` is `INR (factorial k)`,
  positive, so its inverse needs no side condition beyond
  `Rfact_pos`-style lemmas, which should be checked to exist in
  `TaylorPoly` before writing one.

**Split.** (c1) bounded multilinear maps (section 27 (b)), towers,
`derivtower_one`, `derivtower_shift`; (c2) Schwarz and the symmetry of
order `k`; (c3) Taylor with the little-o remainder; (c4) the integral
remainder for real-valued maps; (c5) agreement with section 16 on `R`ⁿ.
(c1) and (c2) are one batch, the rest one batch each.

**Checked against.** Wang, pp. 7–8 (text); Cartan from memory, not read;
step 3's mean value route is this hint's suggestion; the statements
typechecked at `05b6a89`.

## Faà di Bruno's formula

**Statements.** M. Hardy, "Combinatorics of partial derivatives",
*Electronic Journal of Combinatorics* 13 (2006), #R1, read in its arXiv
source (math/0601149):

- Proposition 1 (section 2): `∂ⁿ f(y) / ∂x₁ ⋯ ∂xₙ = Σ_π f⁽|π|⁾ (y) Π_{B ∈ π} ∂^|B| y / Π_{j ∈ B} ∂xⱼ`,
  summed over the set partitions `π` of `{1, …, n}`. The order of each
  derivative of `f` is the number of blocks.
- Proposition 2 (section 2): when some of the variables become
  indistinguishable, so do the corresponding terms, and nothing else
  changes. The introduction recalls the classical one-variable formula,
  with coefficients `k! / (1!^{m₁} ⋯ k!^{mₖ} m₁! ⋯ mₖ!)`.
- The proof of Proposition 1 (section 3) is by induction on `n`, through the standard
  generation of partitions of `{1, …, n + 1}` from those of `{1, …, n}`:
  add `{n + 1}` as a new block, or add `n + 1` to one existing block.

Hardy states the formula for scalar functions. The Banach-space
form below, with `D^{|π|} g (f x)` applied to the blocks' derivatives, is
the same statement with multilinear maps in place of products. Hardy
does not state it in that form; the restatement is this hint's.

**Route.**

1. Encode set partitions by Hardy's generation step: an inductive family
   `SetPart n k` (partitions of `Fin n` into `k` blocks) with a
   constructor for the new singleton block and one for adding the new
   element to block `b`. Each partition then has exactly one
   construction, and `setparts n k` lists them all. The counts are the
   Stirling numbers of the second kind (`3` partitions of a 3-set into 2
   blocks, `7` of a 4-set). The two `Example`s below check this by
   `idpath`.
2. `sp_blocks p b` lists block `b`'s elements. The new element is
   `inr tt`, the last place, matching `fin_snoc`.
3. The formula's term for `p` applies `D^k g (f x)` to the `k` vectors
   `D^{|B|} f x (vs restricted to B)`. Restriction is `list_map vs`
   followed by `list_to_fun`, so the arguments of a block come in list
   order. Under the symmetry of the higher-derivative row that order does
   not matter.
4. Induction on `n` as Hardy does. Differentiating the term of `p` in
   the new direction gives one term for the new singleton block (the
   chain rule on `D^k g ∘ f`) plus one term per block (the product rule
   on that block's factor). These are exactly the two constructors.
5. Prove the induction step as a statement about lists:
   `setparts (n + 1)` is the image of the two constructors. Then the
   analytic step is the product rule over a list of factors.

**Lemmas in build order.**

```coq
(* proposed, for Combinatorics/ *)
Fixpoint fin_enum (n : nat) : list (Fin n)
  := match n with
     | O => nil
     | S m => (inr tt : Fin (S m)) :: list_map (fun i => (inl i : Fin (S m))) (fin_enum m)
     end.
Inductive SetPart : nat -> nat -> Type :=
| sp_nil : SetPart 0 0
| sp_new {n k : nat} : SetPart n k -> SetPart (S n) (S k)
| sp_ins {n k : nat} : SetPart n k -> Fin k -> SetPart (S n) k.
Fixpoint setparts (n k : nat) : list (SetPart n k)
  := match n, k with
     | O, O => sp_nil :: nil
     | O, S _ => nil
     | S _, O => nil
     | S m, S j => list_map sp_new (setparts m j)
                   ++ list_concat (list_map (fun p => list_map (sp_ins p) (fin_enum (S j)))
                                            (setparts m (S j)))
     end.
Example setparts_3_2 : length (setparts 3%nat 2%nat) = 3%nat := idpath.
Example setparts_4_2 : length (setparts 4%nat 2%nat) = 7%nat := idpath.
Fixpoint sp_blocks {n k : nat} (p : SetPart n k) : Fin k -> list (Fin n)
  := match p in SetPart n k return Fin k -> list (Fin n) with
     | sp_nil => fun j => Empty_rec j
     | @sp_new n k q => fun j => match j with
         | inl j' => list_map (fun i => (inl i : Fin (S n))) (sp_blocks q j')
         | inr _ => (inr tt : Fin (S n)) :: nil
         end
     | @sp_ins n k q b => fun j =>
         let old := list_map (fun i => (inl i : Fin (S n))) (sp_blocks q j) in
         match dec (j = b) with
         | inl _ => (inr tt : Fin (S n)) :: old
         | inr _ => old
         end
     end.

(* for Differential/ *)
Fixpoint list_to_fun {E : Type} `{Funext} (l : list E) : Fin (length l) -> E
  := match l with
     | nil => fun j => Empty_rec j
     | x :: l' => fin_snoc (list_to_fun l') x
     end.
Definition apply_list {E F : Type} `{Funext} (P : forall k : nat, (Fin k -> E) -> F) (l : list E) : F
  := P (length l) (list_to_fun l).

(* over `{Funext}, normed E, F, G *)
Definition fdb_term (Df : forall k : nat, E -> (Fin k -> E) -> F)
  (Dg : forall k : nat, F -> (Fin k -> F) -> G) (x : E) {n j : nat}
  (vs : Fin n -> E) (p : SetPart n j) : G
  := Dg j (Df 0%nat x (fun i => Empty_rec i))
        (fun b => apply_list (fun m ws => Df m x ws) (list_map vs (sp_blocks p b))).
Fixpoint fdb_upto (Df : forall k : nat, E -> (Fin k -> E) -> F)
  (Dg : forall k : nat, F -> (Fin k -> F) -> G) (n : nat) (x : E) (vs : Fin n -> E)
  (j : nat) : G
  := list_sum (list_map (fdb_term Df Dg x vs) (setparts n j))
     + match j with O => 0 | S j' => fdb_upto Df Dg n x vs j' end.
Definition fdb_sum (Df : forall k : nat, E -> (Fin k -> E) -> F)
  (Dg : forall k : nat, F -> (Fin k -> F) -> G) (n : nat) (x : E) (vs : Fin n -> E) : G
  := fdb_upto Df Dg n x vs n.
Theorem faa_di_bruno (f : E -> F) (g : F -> G) (n : nat)
  (Df : forall k : nat, E -> (Fin k -> E) -> F) (Dg : forall k : nat, F -> (Fin k -> F) -> G)
  (hf : IsDerivTower nE nF n f Df) (hg : IsDerivTower nF nG n g Dg)
  : IsDerivTower nE nG n (fun x => g (f x)) (fun k x vs => fdb_sum Df Dg k x vs).
```

**Already in Quince.**

- `Combinatorics/ListSum.list_sum`, `Combinatorics/ListConcat.list_concat`
  and `list_concat_cons`; `Hierarchy/List` for `list_map`
  and `length`.
- `Hierarchy/FinSnoc.fin_snoc` for `list_to_fun`.
- The higher-derivative row's towers, and the Fréchet row's chain and
  product rules.

**Obstacles.**

- `concat` is the path-concatenation notation under HoTT; use
  `list_concat`. Open `list_scope` for `::` (both were met while
  typechecking this hint).
- `dec (j = b)` uses the kernel's decidable paths on `Fin k`. `sp_blocks`
  computes on closed terms, so `Example`s can pin small cases, as the
  two counts above do.
- Section 30's labelled classes (combinatorial classes (b)) need set
  partitions too. `SetPart`, `setparts` and `sp_blocks` belong in
  `Combinatorics/` with no analysis, as the row says, so that section 30
  shares them. The Bell and Stirling counts are a natural first lemma
  there.
- The formula's statement needs the towers to share one `n`; a tower of
  higher order restricts to a lower one (state that restriction lemma in
  the higher-derivative row).

**Split.** (d1) set partitions in `Combinatorics/`: `SetPart`,
`setparts`, `sp_blocks`, completeness and no duplicates of `setparts`,
the Stirling recurrence; (d2) the formula in `Differential/`. Two
batches.

**Checked against.** Hardy (2006), arXiv source, the introduction,
Propositions 1–2 (section 2) and the proof of Proposition 1 (section 3); the Banach-space restatement and the
inductive encoding are this hint's; the statements typechecked at
`05b6a89`, the two `Example`s by `idpath`.

## Calculus of variations (a)

**Statements.** D. Liberzon, *Calculus of Variations and Optimal
Control Theory*, the author's preliminary copy of the Princeton book,
dated August 9, 2011 (`http://liberzon.csl.illinois.edu/teaching/cvoc.pdf`;
page numbers differ from the book, and printed page `p` is PDF page
`p + 10`):

- 1.3.2, p. 16: the first variation `δJ|_y` is the linear functional
  with `J (y + αη) = J y + δJ|_y (η) α + o(α)`; it is the Gâteaux
  derivative `d/dα J (y + αη)` at `α = 0`; at a local minimum it
  vanishes.
- 2.3.1, pp. 28–30: for `J y = ∫ₐᵇ L (x, y, y')`, the first variation is
  `∫ (L_y η + L_z η')` (2.14); after integration by parts, and with
  Lemma 2.1 (p. 30: a continuous `ξ` with `∫ ξ η = 0` for every `C¹` `η`
  vanishing at `a` and `b` is zero), the Euler–Lagrange equation
  `L_y = d/dx L_z` (2.17).
- 2.3.3, p. 33: Lemma 2.2 (du Bois-Reymond: `∫ ξ η' = 0` for all such `η`
  makes `ξ` constant) gives the integral form
  `L_z (x, y, y') = ∫ₐˣ L_y + C` (2.23). This form needs no second
  derivative of `y`.
- 1.3.1, pp. 14–15: `C¹ ([a, b], Rⁿ)` with the 1-norm `max |y| + max |y'|`,
  (1.31), p. 15.

Gelfand and Fomin is closed. Its chapter titles (1 "Elements of the
Theory", 2 "Further Generalizations") were checked through a web page's
contents list, read through a web summary; its sections are cited from
memory.

**Route.**

1. Abstract part (any normed `E`): the Gâteaux derivative along lines;
   a Fréchet derivative is one (compose with `s ↦ y + s h`); at a local
   minimum along a line it vanishes, by `Analysis/Rolle.deriv_local_min`.
2. The first variation of the action: differentiate under the integral
   sign in `s` (`Analysis/ParamDerivative.param_derivative`), with the
   chain rule in the two slots of `L`.
3. The fundamental lemma, Liberzon's way. For `x̄` with `ξ x̄ > 0`,
   continuity gives an interval `[c, d]` where `ξ > 0`; the bump
   `(x - c)² (x - d)²` on `[c, d]`, zero outside, is `C¹`, vanishes at
   `a` and `b`, and makes the integral positive. The negative case is
   symmetric, so `ξ x̄ = 0` follows by decidable order. The bump is
   defined by cases on `Rle_lt_dec`. Its derivative at `c` and `d` needs
   one-sided limits matched by hand.
4. du Bois-Reymond: with `C` the mean of `ξ`, the test function
   `η x = ∫ₐˣ (ξ - C)` vanishes at both ends, and `∫ ξ η' = 0` turns into
   `∫ (ξ - C)² = 0`.
5. Euler–Lagrange in integral form: integrate the `L_y η` term by parts
   against `∫ₐˣ L_y` (`RiemannInt_by_parts` and
   `Analysis/Primitive.derivable_pt_lim_primitive`), so that the first
   variation is `∫ (L_z - ∫ₐˣ L_y) η'`, then apply step 4.
6. `C¹ [a, b]` as a Banach space and `J` Fréchet differentiable on it.
   This is the infinite-dimensional part of the row, needing the
   Fréchet row and section 27 (a); see Obstacles for the carrier.

**Lemmas in build order.**

```coq
(* (a1), over normed E *)
Definition HasGateauxAt (J : E -> R) (y : E) (dJ : E -> R) : Type
  := prod (IsModuleHom (R := R) dJ)
          (forall h, derivable_pt_lim (fun a => J (y + scalar a h)) 0 (dJ h)).
Theorem fderiv_gateaux (J : E -> R) (y : E) (L : E -> R) (hJ : HasFDerivAt nE Rabs J y L)
  : HasGateauxAt J y L.
Theorem gateaux_local_min (J : E -> R) (y : E) (dJ : E -> R) (hJ : HasGateauxAt J y dJ)
  (h : E) (d : R) (hd : 0 < d) (hmin : forall a, Rabs a < d -> J y ≤ J (y + scalar a h))
  : dJ h = 0.

(* (a2), over `{ExcludedMiddle} (a b : R) (hab : a < b) *)
Definition IsVariation (eta deta : R -> R) : Type
  := prod (prod (forall x, derivable_pt_lim eta x (deta x)) (continuous_on deta a b))
          (prod (eta a = 0) (eta b = 0)).
Lemma fundamental_lemma (xi : R -> R) (hxi : continuous_on xi a b)
  (h0 : forall eta deta, IsVariation eta deta
        -> forall pr, RiemannInt (fun x => xi x * eta x) a b pr = 0)
  : forall x, a ≤ x -> x ≤ b -> xi x = 0.
Lemma du_bois_reymond (xi : R -> R) (hxi : continuous_on xi a b)
  (h0 : forall eta deta, IsVariation eta deta
        -> forall pr, RiemannInt (fun x => xi x * deta x) a b pr = 0)
  : forall x, a ≤ x -> x ≤ b -> xi x = xi a.
(* with a Lagrangian Lag and its partials Ly, Lz in the second and third
   slots, Lag continuous along continuous curves, and y with derivative dy *)
Definition action (u du : R -> R) (pr : Riemann_integrable (fun x => Lag x (u x) (du x)) a b)
  : R := RiemannInt (fun x => Lag x (u x) (du x)) a b pr.
Theorem first_variation (eta deta : R -> R) (he : IsVariation eta deta)
  (pr : forall s, Riemann_integrable
          (fun x => Lag x (y x + s * eta x) (dy x + s * deta x)) a b)
  (pv : Riemann_integrable
          (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b)
  : derivable_pt_lim
      (fun s => action (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr s)) 0
      (RiemannInt (fun x => Ly x (y x) (dy x) * eta x + Lz x (y x) (dy x) * deta x) a b pv).
Theorem euler_lagrange
  (pr : forall u du, Riemann_integrable (fun x => Lag x (u x) (du x)) a b)
  (hmin : forall eta deta, IsVariation eta deta
          -> merely {d : R & prod (0 < d) (forall s, Rabs s < d
               -> action y dy (pr y dy)
                  ≤ action (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr _ _))})
  (pLy : forall x, Riemann_integrable (fun w => Ly w (y w) (dy w)) a x)
  : forall x, a ≤ x -> x ≤ b
    -> Lz x (y x) (dy x) = Lz a (y a) (dy a) + RiemannInt (fun w => Ly w (y w) (dy w)) a x (pLy x).

(* (a3), proposed carrier of C¹ [a, b]: C¹ maps whose derivative is
   constant outside [a, b] *)
Record C1ab (a b : R) := {
  c1_fun : R -> R ;
  c1_der : R -> R ;
  c1_deriv : forall x, derivable_pt_lim c1_fun x (c1_der x) ;
  c1_cont : forall x, continuity_pt c1_der x ;
  c1_left : forall x, x ≤ a -> c1_der x = c1_der a ;
  c1_right : forall x, b ≤ x -> c1_der x = c1_der b }.
```

**Already in Quince.**

- `Analysis/ParamDerivative.param_derivative` (step 2) and
  `ParamContinuity`.
- `Analysis/IntegrationRules.RiemannInt_by_parts`,
  `Analysis/Primitive.derivable_pt_lim_primitive`, `Analysis/FTC.FTC_Riemann`,
  `Analysis/IntegralContinuous.continuity_implies_RiemannInt`.
- `Analysis/Rolle.deriv_local_min` and `deriv_local_max` (steps 1 and 5).
- `Analysis/ExtremeValue.continuity_ab_maj` and `continuity_ab_bound`
  for the maxima in the `C¹` norm.

**Obstacles.**

- The carrier of `C¹ [a, b]`. Functions `R → R` with the norm
  `max_{[a,b]} |y| + max_{[a,b]} |y'|` give only a seminorm: two maps
  that agree on `[a, b]` have distance zero, and `normed_zero` fails.
  This hint proposes the maps whose derivative is constant outside
  `[a, b]` (`C1ab`). Such a map is affine outside `[a, b]`, so it is
  determined by its restriction, and every `C¹` map on `[a, b]` (one-sided
  derivatives at the ends) has one such extension. The alternatives are
  a set quotient (`Colimits.Quotient`) or maps on the subtype `[a, b]`,
  whose derivatives section 5 does not define. The choice is the
  batch's. Section 27's normed spaces (a) may want the same device for
  `C [a, b]` (the Picard row).
- `ExcludedMiddle` enters through section 5's integral and extreme value
  theorem, as a section hypothesis; the abstract part (a1) needs none.
- Integrability proofs are explicit arguments (`pr`, `pv`, `pLy`), as
  `RiemannInt` takes one. A batch may prefer to build them from
  continuity inside the statements; keep the statements' `RiemannInt`
  terms identical so that rewriting works (`pitfalls.md`, linarith,
  atoms).
- Scope: the row says "Gâteaux and Fréchet derivatives of functionals".
  The Fréchet part (a3) is the only part that needs section 27 at all,
  so it is split off; (a1)–(a2) can land before section 27.

**Split.** (a1) Gâteaux derivatives, `fderiv_gateaux`, the vanishing at
a minimum (after the Fréchet row); (a2) the fundamental lemma, du
Bois-Reymond, the first variation and Euler–Lagrange, over section 5
only; (a3) `C¹ [a, b]` as a Banach space and the action Fréchet
differentiable with the first variation as derivative. Three batches.

**Landed.** (a1), 2026-11-07, in `Differential/Gateaux`: `HasGateauxAt`
as stated above, `gateaux_unique` (under `Funext`), `fderiv_gateaux`,
`gateaux_local_min` and `gateaux_local_max`, and their Fréchet forms
`fderiv_local_min` and `fderiv_local_max` over a ball `nE (z - y) < d`.
In `E`, `rewrite monoid_unit_r` can match an `R`-sum first and fail on
its instance; rewrite with a named path `y + 0 = y` instead.

(a2), 2026-11-07, in `Differential/FundamentalLemma`,
`Differential/Lagrangian` and `Differential/EulerLagrange`. Departures from the statements above:

- The fundamental lemma goes through du Bois-Reymond, not the bump of
  step 3: with `F` the primitive of `ξ`, `∫ ξ η = - ∫ F η'`, so `F` is
  constant and `ξ = F'` vanishes (`deriv_flat`, endpoints included).
  `ξ` continuous only on `[a, b]` is first read through
  `Reals/MinMax.clamp a b`, which makes it continuous on `R`, so that
  section 5's `primitive` applies.
- The Lagrangian's hypotheses are `HasDeriv2` (differentiable in the two
  last slots, error against `|h| + |k|`) and `cont3_at` (joint
  continuity) for `L`, `L_y` and `L_z`; `y` is `C¹` on all of `R`.
- `euler_lagrange` quantifies the integrability proofs in `hmin` and in
  its conclusion instead of taking `pr` and `pLy`, whose types were too
  strong (every `u`, `du`) to be satisfiable.

(a3) was split on 2026-11-07 into (a3a) the normed space, (a3b)
completeness and (a3c) the action Fréchet differentiable. (a3a),
2026-11-07, in `Differential/C1Interval`: the carrier `C1ab` as proposed
above, as a sigma type over the pair `(y, y')` with the four proofs, so
that `path_c1ab` needs only pointwise equality of map and derivative; the
norm adds `Topology/IntervalSup.sup_abs` of `y` and `y'`. For (a3b), a
`C¹`-Cauchy sequence converges uniformly with its derivatives on
`[a, b]`; `Analysis/UniformDerivative.derivable_pt_lim_cvu` gives the
derivative of the limit only on the open interval, so the endpoints and
the affine extension outside need their own argument. For (a3c), the
pointwise `HasDeriv2` of `Differential/Lagrangian` is not enough: the
remainder must be small uniformly on a compact neighbourhood of the
curve's graph.

(a3b), 2026-11-07, in `Differential/C1Complete`: `isbanach_c1ab`. The
endpoints needed no argument of their own: the derivatives converge
uniformly on all of `R`, since they are constant outside `[a, b]`, so
`derivable_pt_lim_cvu` and `cvu_continuity` apply on `[x - 1, x + 1]`
for every `x`. The values converge pointwise everywhere, by the bound
`|y(x)| ≤ ‖y‖ (1 + |x - a|)` (`c1_fun_le`), and the limits come from
`Analysis/CauchyComplete.R_complete`, untruncated.

(a3c), 2026-11-07, in `Differential/ActionDerivative` (`action_fderiv`), over
`Differential/LagrangianUniform`. The hypotheses are `EulerLagrange`'s:
`HasDeriv2` and `cont3_at` everywhere. The uniform remainder came from
uniform continuity of `L_y` and `L_z` along the graph, not from a uniform
`HasDeriv2`: `uniform_along` gets one radius for all `x` of `[a, b]` from a
finite subcover (`interval_uniform`), and `increment_line` bounds the
error on the segment by the variation of the partials, through
`increasing_of_deriv_on` on `[0, 1]`. The error integrand is at most
`ε (|η| + |η'|) ≤ ε ‖η‖`, so `ε` is divided by `b - a + 1`.

**Checked against.** Liberzon, preliminary copy, pp. 14–16 and 28–33
(text, and p. 30 rendered); Gelfand and Fomin's chapter titles through a
web summary of a contents list, sections from memory; the `C1ab`
carrier is this hint's suggestion; the statements typechecked at
`05b6a89`.

## Calculus of variations (b)

**Statements.** Liberzon, preliminary copy:

- 2.6, pp. 46–50: the second variation is
  `∫ (L_yy η² + 2 L_yz η η' + L_zz η'²)`. Written as
  `∫ (P η'² + Q η²)` with `P = ½ L_zz` (2.58)–(2.59), it is
  nonnegative at a minimum (2.61). Legendre's condition (2.62):
  `L_zz (x, y, y') ≥ 0` along a minimum.
- 2.5.1, pp. 42–44: an integral constraint `C (y) = C₀`. A multiplier
  `λ` with `δJ + λ δC = 0` exists when `y` is not an extremal of `C`.
  Liberzon shows by example why that regularity is needed, and leaves
  the full proof to the finite-dimensional argument of 1.2.2.

Gelfand and Fomin: chapter 2 "Further Generalizations" and chapter 5
"The Second Variation" (titles checked as in (a)). The `L²` gradient as a Riesz representative
is not in either text; it is section 12's Riesz theorem applied to a
derivative.

**Route.**

1. Second variation: differentiate the first variation once more in
   `s` under the integral (`param_derivative` again). At a minimum the
   one-variable second-derivative test (section 5's Taylor, or the
   first derivative at `0` vanishing and the function minimal) makes it
   nonnegative.
2. Legendre, following Liberzon pp. 48–49: suppose `L_zz < 0` at `x̄`,
   so `L_zz ≤ -δ` on some `[c, d]` around it. Take `η_ε` equal to `1` on
   `[c + ε, d - ε]`, `0` outside `[c, d]`, and linear in between, so that
   `η_ε'` has pulses of height `1/ε`. The `η²` and `η η'` terms stay
   bounded as `ε → 0`, while the `η'²` term is at most a negative
   constant times `1/ε`. So the second variation is negative for small
   `ε`. Liberzon describes `η_ε` by a figure and smooth ramps. The
   piecewise-linear ramps above are this hint's choice; they are not
   `C¹`, so either smooth the corners (`(x - c)² (x - c - 2ε)²`-type
   ramps) or widen `IsVariation` to piecewise `C¹`.
3. Lagrange multiplier: with `η₀` such that `δC (η₀) ≠ 0`, the map
   `(α, β) ↦ C (y + α η + β η₀)` is `C¹` on `R²`. The implicit function
   theorem in `R²` gives `β (α)` with the constraint kept, and then
   `α ↦ J (y + α η + β (α) η₀)` has a minimum at `0`. Its derivative
   gives `δJ (η) + λ δC (η) = 0` with `λ = - δJ (η₀) / δC (η₀)`. Only
   the finite-dimensional case of the implicit function row is needed.
4. The gradient: for `J` Fréchet differentiable on a Hilbert space, the
   derivative is a bounded functional (`Topology/LinearFunctional.IsBounded`
   from `bounded_const`), and `Topology/Riesz.riesz` gives the
   representative. `Measure/L2Hilbert.ishilbert_l2` makes `L² (μ)` such
   a space.

**Lemmas in build order.**

```coq
(* over `{ExcludedMiddle} (a b : R) (hab : a < b), a Lagrangian Lag with
   partials Ly, Lz, Lyy, Lyz, Lzz, integrability pr of every action, and
   y with derivative dy *)
Definition second_var_integrand (eta deta : R -> R) (x : R) : R
  := Lyy x (y x) (dy x) * (eta x * eta x) + 2 * (Lyz x (y x) (dy x) * (eta x * deta x))
     + Lzz x (y x) (dy x) * (deta x * deta x).
Theorem second_variation_nonneg
  (hmin : forall eta deta, IsVariation a b eta deta
          -> merely {d : R & prod (0 < d) (forall s, Rabs s < d
               -> action a b Lag y dy (pr y dy)
                  ≤ action a b Lag (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr _ _))})
  (eta deta : R -> R) (he : IsVariation a b eta deta)
  (p2 : Riemann_integrable (second_var_integrand eta deta) a b)
  : 0 ≤ RiemannInt (second_var_integrand eta deta) a b p2.
Theorem legendre
  (hmin : (* as above *) forall eta deta, IsVariation a b eta deta
          -> merely {d : R & prod (0 < d) (forall s, Rabs s < d
               -> action a b Lag y dy (pr y dy)
                  ≤ action a b Lag (fun x => y x + s * eta x) (fun x => dy x + s * deta x) (pr _ _))})
  : forall x, a ≤ x -> x ≤ b -> 0 ≤ Lzz x (y x) (dy x).
(* an integral constraint K with partials Ky, Kz, and integrability pK, pfv *)
Definition first_var (M N : R -> R -> R -> R) (eta deta : R -> R) : R
  := RiemannInt (fun x => M x (y x) (dy x) * eta x + N x (y x) (dy x) * deta x) a b
       (pfv M N eta deta).
Theorem lagrange_multiplier
  (hreg : {eta0 : R -> R & {deta0 : R -> R & prod (IsVariation a b eta0 deta0)
            (first_var Ky Kz eta0 deta0 <> 0)}})
  (hmin : forall u du, (forall x, derivable_pt_lim u x (du x)) -> u a = y a -> u b = y b
          -> action a b K u du (pK u du) = action a b K y dy (pK y dy)
          -> action a b Lag y dy (pr y dy) ≤ action a b Lag u du (pr u du))
  : {lam : R & forall eta deta, IsVariation a b eta deta
       -> first_var Ly Lz eta deta + lam * first_var Ky Kz eta deta = 0}.

(* over `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}, a Hilbert space V *)
Theorem gradient_riesz (J : V -> R) (y : V) (L : V -> R)
  (hJ : HasFDerivAt (inner_norm ip) Rabs J y L)
  : {g : V & forall h, L h = ip g h}.
```

**Already in Quince.**

- `Topology/Riesz.riesz` (under `ExcludedMiddle` and `HasTrChoice 0 nat`)
  and `ishprop_representing` (the representative is unique, so the
  gradient is a function of `y`).
- `Measure/L2Hilbert` (`isinnerproduct_l2`, `ishilbert_l2`, the latter
  under `HasTrChoice 0 nat`).
- `Analysis/ParamDerivative.param_derivative`, `Analysis/Taylor`.
- (a)'s `IsVariation`, `action` and Euler–Lagrange.

**Obstacles.**

- `gradient_riesz` takes `ExcludedMiddle` and `HasTrChoice 0 nat` from
  `Riesz`. `Differential/` may import `Measure/` for `L²`.
- The multiplier needs the implicit function theorem in two real
  variables only. If (b4) of the inverse function row has not landed,
  a one-variable implicit function argument through section 5's
  `MonotoneInverse` would do, since `β ↦ C (y + α η + β η₀)` is strictly
  monotone near `0`. This is a suggestion here, not from a text.
- Liberzon gives the test function of step 2 by a figure, not a
  formula, and points to Gelfand and Fomin for one. The batch must
  write a `C¹` formula and its derivative.

**Split.** (b1) the gradient as a Riesz representative, with `L² (μ)` as
the example, first, as it needs only the Fréchet row; (b2) the second
variation and Legendre's condition; (b3) the Lagrange multiplier for an
integral constraint. Three batches. (Until 2026-11-07 this paragraph
numbered the gradient (b3) and the second variation (b1).)

**Landed (b1)** 2026-11-07, in `Differential/Gradient` (`gradient_riesz`,
`gradient`, `gradient_spec`, `gradient_unique`, `gradient_rn`,
`gradient_rn_spec`, `gradient_rn_agrees`, `gradient_l2`). One addition to
the plan above: on `fvec n` the representative is
`j ↦ L (fbasis n j)`, by `LinearAlgebra/Dual.dual_hom_dot`, with only
`Funext`, and it equals the Riesz one by uniqueness. The `L²` case passes
`ishilbert_l2 mu` explicitly to `gradient_riesz`.

**Landed (b2)** 2026-11-07, in `Differential/SecondVariation`
(`second_var_integrand`, `first_variation_at`, `first_variation_deriv`,
`second_deriv_min`, `second_variation_nonneg`), `Differential/Plateau`
(`rise`, `var_plateau`, `isvariation_plateau`, `plateau_deriv_sq`) and
`Differential/Legendre` (`cross_term_bound`, `legendre_condition`). Changes to the plan above: the minimality hypothesis is
`euler_lagrange`'s, quantified over the integrability proofs; `L_y` has
the partials `(L_yy, L_yz)` and `L_z` has `(L_yz, L_zz)`, the mixed
partial given once. Step 1 needs no Taylor: the second-derivative test
is `MeanValue.MVT` applied once. Step 2's test function is
`η x = P x · P (c + d - x)`, with `P` the primitive of `Measure/Tent.tent`
on `[c, c + ε]`, so it is `C¹` with no corner argument; the cross term
`2 L_yz η η'` is bounded by `(2 B² / δ) η² + (δ / 2) η'²`, which avoids
Liberzon's integration by parts and so needs `y` only `C¹`.

**Landed (b3)** 2026-11-07, in `Differential/MultiplierPlane`
(`hasderiv2_origin`, `hasderiv2_opp`, `level_slope`, `level_point`,
`multiplier_plane`) and `Differential/LagrangeMultiplier` (`plane`,
`fderiv_plane`, `fderiv_plane_cont`, `fderiv_multiplier`,
`lagrange_multiplier`). Changes to step 3: no implicit function theorem.
In the plane `(α, β) ↦ y + α η + β η₀`, `Ψ = J` and `G = C` are
differentiable at `(0, 0)` only (`HasDeriv2`, from `action_fderiv`), and
`G` is continuous in `β`; the intermediate value theorem finds a point of
`G = G (0, 0)` with `|β| ≤ K |α|` over each small `α`, which is all the
argument needs. The statement is on Differential/C1Interval's
`C¹ [a, b]` with Liberzon's weak minimum (the `C¹` norm), rather than the
plan's global minimum over curves on `R`.

**Checked against.** Liberzon, preliminary copy, pp. 42–50 (text);
Gelfand and Fomin's chapter titles through a web summary; the
statements typechecked at `05b6a89`.

## The direct method

**Statements.**

- T. Schmidt, *Calculus of Variations*, lecture notes, Universität
  Hamburg, winter term 2019/20 (version of 2020-03-09), section 2.1,
  pp. 15–16: the abstract existence theorem. If the sublevel sets are
  (sequentially) relatively compact and the functional is (sequentially)
  lower semicontinuous, a minimiser exists. Section 2.3, p. 30
  ("sequential weak compactness"): every bounded sequence in a reflexive
  Banach space has a weakly convergent subsequence. It is stated without
  proof, with the remark that the proof takes a countable dense set and
  a diagonal sequence.
- G. Garguichevich, C. Gariboldi, P. Marangunic and D. Pallara, *Direct
  Methods in the Calculus of Variations*, MAT Serie A 13 (2006),
  Universidad Austral, section 1: Definition 1.3 (sequential lower
  semicontinuity) and Definition 1.5 (coercive), p. 6; Theorem 1.6
  (Weierstrass–Fréchet), p. 6; Theorem 1.7, p. 7: a convex functional is
  lower semicontinuous exactly when it is weakly so, by Hahn–Banach.

**Route.**

1. Weak limits in a Hilbert space: `u n ⇀ x` when `⟨z, u n⟩ → ⟨z, x⟩` for
   every `z`. They are unique (`inner_ext`), and the norm bound passes to
   the limit (test against `x` itself).
2. Diagonal extraction. For a dense sequence `e k` and a bounded `u`,
   section 5's `bolzano_weierstrass` returns a convergent subsequence as
   data, under `ExcludedMiddle`. Iterate it for `k = 0, 1, …` and take
   the diagonal. No choice is needed for this, because each step's
   subsequence is data.
3. The weak limit. On the `e k` the limits exist. By density and the
   bound they exist for every `z`. `z ↦ lim ⟨z, u (φ j)⟩` is linear and
   bounded by `M ‖z‖`, so `riesz` represents it by some `x`, and `x` is
   the weak limit.
4. The direct method. Coercivity bounds the sublevel sets. If `J` were
   unbounded below, the points with `J ≤ -n` would be bounded, and
   their weak limit would contradict lower semicontinuity. So
   `m = inf J` exists (`completeness`). A minimising sequence, chosen by
   `HasTrChoice 0 nat` from "merely a point with `J < m + 1/(n+1)`", is
   bounded. Its weakly convergent subsequence (step 2) has a limit `x`
   with `J x ≤ m`.
5. Convex and continuous implies weakly lower semicontinuous, in a
   Hilbert space without Hahn–Banach: the sublevel set `{J ≤ t}` is
   convex and closed, so section 12's nearest point exists. A point
   outside is separated by the hyperplane through its nearest point,
   which a weak limit cannot cross. This uses `Topology/NearestExists` and
   `NearestPoint` in place of Theorem 1.7's Hahn–Banach. It is this
   hint's suggestion.

**Lemmas in build order.**

```coq
(* over `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}, a Hilbert space V *)
Definition weak_lim (u : nat -> V) (x : V) : Type
  := forall z : V, Un_cv (fun n => ip z (u n)) (ip z x).
Definition IsDenseSeq (e : nat -> V) : Type
  := forall (x : V) (eps : R), 0 < eps -> merely {k : nat & inner_norm ip (x - e k) < eps}.
Lemma weak_lim_unique (u : nat -> V) (x y : V) (hx : weak_lim u x) (hy : weak_lim u y) : x = y.
Lemma weak_lim_norm_le (u : nat -> V) (x : V) (M : R) (hx : weak_lim u x)
  (hb : forall n, inner_norm ip (u n) ≤ M) : inner_norm ip x ≤ M.
Lemma diagonal_subsequence (e : nat -> V) (u : nat -> V) (M : R)
  (hb : forall n, inner_norm ip (u n) ≤ M)
  : {phi : nat -> nat & prod (increasing_index phi)
      (forall k : nat, {l : R & Un_cv (fun j => ip (e k) (u (phi j))) l})}.
Theorem weak_compact (e : nat -> V) (he : IsDenseSeq e) (u : nat -> V) (M : R)
  (hb : forall n, inner_norm ip (u n) ≤ M)
  : {phi : nat -> nat & prod (increasing_index phi) {x : V & weak_lim (fun j => u (phi j)) x}}.
Definition IsWeaklyLSC (J : V -> R) : Type
  := forall (u : nat -> V) (x : V), weak_lim u x
     -> forall eps : R, 0 < eps
     -> merely {N : nat & forall n, (N <= n)%nat -> J x - eps ≤ J (u n)}.
Definition IsCoerciveFunctional (J : V -> R) : Type
  := forall M : R, merely {r : R & forall x, J x ≤ M -> inner_norm ip x ≤ r}.
Lemma coercive_bounded_below (e : nat -> V) (he : IsDenseSeq e) (J : V -> R)
  (hl : IsWeaklyLSC J) (hc : IsCoerciveFunctional J) : merely {m : R & forall x, m ≤ J x}.
Theorem direct_method (e : nat -> V) (he : IsDenseSeq e) (J : V -> R)
  (hl : IsWeaklyLSC J) (hc : IsCoerciveFunctional J) (x0 : V)
  : merely {x : V & forall z, J x ≤ J z}.
Theorem convex_continuous_weakly_lsc (J : V -> R)
  (hconv : forall (t : R) (x y : V), 0 ≤ t -> t ≤ 1
     -> J (scalar t x + scalar (1 - t) y) ≤ t * J x + (1 - t) * J y)
  (hcont : forall x eps, 0 < eps -> merely {d : R & prod (0 < d)
     (forall y, inner_norm ip (y - x) < d -> Rabs (J y - J x) < eps)})
  : IsWeaklyLSC J.
```

**Already in Quince.**

- `Analysis/BolzanoWeierstrass.bolzano_weierstrass` (a subsequence and
  its limit as data, under `ExcludedMiddle`) and
  `Analysis/MonotoneSubsequence.increasing_index`.
- `Topology/Riesz.riesz`, `Topology/LinearFunctional` (`IsBounded`,
  `inner_ext`), `Topology/InnerNorm.inner_abs_le_norm`.
- `Topology/NearestExists.nearest_point` and `Topology/NearestPoint`
  for step 5; `Algebra/Convex.IsConvex`.
- `Reals/Completeness.completeness` for the infimum (of `-J`).

**Obstacles.**

- Choice: the diagonal extraction needs none (step 2). Countable choice
  (`HasTrChoice 0 nat`) enters through `riesz` and the minimising
  sequence, so the row's "countable choice as a hypothesis" is right,
  and the result is `merely`.
- Separability is a dense sequence given as data (`IsDenseSeq`). For
  `R`ⁿ, rational vectors through `Numbers/` would supply it, but
  `Differential/` may not import `Numbers/`
  (`imports-and-layers.md`). Take the sequence as a hypothesis or
  build it in a layer that may.
- The row cites both notes for the method, but neither proves the
  Hilbert-space compactness. Schmidt states the reflexive case without
  proof. Steps 2–3 are this hint's, following Schmidt's one-line remark.

**Split.** (e1) weak limits, the diagonal extraction and weak
compactness; (e2) the direct method, with convex continuous functionals
weakly lower semicontinuous. Two batches.

**Checked against.** Schmidt, version of 2020-03-09, pp. 15–16 and 30
(text); Garguichevich et al. (2006), pp. 6–7 (text, and p. 6 rendered);
on 2026-11-07, Schmidt pp. 15 and 30 and Garguichevich p. 7 rendered:
both take functionals into the extended reals, and Schmidt's footnote
11 says sequential weak compactness needs no separability. Schmidt's
notes are at
<https://www.math.uni-hamburg.de/home/schmidt/lectures/CalcVar.pdf>
(printed page + 2 = PDF page); Garguichevich et al. at
<https://www.austral.edu.ar/wp-content/uploads/2023/06/Garguichevich-Gariboldi-Marangunic-Pallara-MAT-SerieA-132006.pdf>
(printed page + 2 = PDF page);
steps 2, 3 and 5 are this hint's; the statements typechecked at
`05b6a89`.

**Landed (e1)** 2026-11-04: `Differential/WeakLimit` (`weak_lim`,
`weak_lim_const`, `weak_lim_unique`, `weak_lim_subseq`,
`weak_lim_norm_le`, and `IsDenseSeq`, since moved to `Topology/Dense`
at `inner_dist ip`) and `Differential/WeakCompact`
(`weak_cauchy`, `weak_value`, `isbounded_weak_value`, `weak_compact`).
Steps 1–3 held. Step 2 needed no new diagonal: `Analysis/DiagonalSubsequence`
(from Helly's selection theorem) takes one bound for all sequences, so
`WeakCompact` feeds it `⟨e k, u n⟩ / (‖e k‖ + 1)`, bounded by `M`.
`weak_compact` returns the subsequence and the limit as data under
`ExcludedMiddle` and `HasTrChoice 0 nat`; `weak_lim_norm_le` bounds the
limit's norm, which (e2) needs for minimising sequences.

**Landed (e2)** 2026-11-04: `Differential/DirectMethod` (`IsWeaklyLSC`,
`IsCoerciveFunctional`, `sublevel_cluster`, `coercive_bounded_below`,
`direct_method`) and `Differential/ConvexWeakLSC` (`convex_sublevel`,
`convex_continuous_weakly_lsc`, `convex_direct_method`). Steps 4 and 5
held. The infimum is `Topology/DistSet.fun_inf`, the argument of
`dist_set_inf` for any real function bounded below. The lower bound
takes excluded middle twice (bounded below or not; for each `n`, a
point below `-n` or a bound) and then countable choice. Step 5 needs no
contradiction: `⟨x - y, u n⟩ → ⟨x - y, x⟩ > ⟨x - y, y⟩` puts `u n`
outside the sublevel set from some `N` on. Continuity is taken as
`continuous_real_at (inner_dist ip) J` at every point, which
`closed_sublevel` uses through `continuous_real_iff`.

## The direct method (e1a)

Continues "The direct method"; (e1) landed `weak_compact` for a
separable Hilbert space. Pages of Schmidt and of Garguichevich et al. are
printed pages, PDF page − 2.

**Statements.**

- (F1) Schmidt, version of 2020-03-09, section 2.3, p. 30, "Theorem
  (sequential weak compactness)", weak version: every bounded sequence
  in a reflexive Banach space has a weakly convergent subsequence. It is
  stated without proof; the paragraph after it says the sequential
  statements can be based on a countable dense subset and a diagonal
  sequence. Footnote 11, p. 30, says that sequential weak compactness
  does "not require any separability assumption".
- Form to prove (this hint's): a Hilbert space, the reflexive case that
  Quince's `weak_lim` covers, with no dense sequence:
  `weak_compact_hilbert`.

**Route.**

1. (R1) Run (e1)'s diagonal with the sequence itself as the dense
   sequence: `weak_index ip u u M hb`. `weak_index` does not take `he`
   (checked with `About`), so `weak_index_cv` gives a limit of
   `⟨u k, u (φ j)⟩` for every `k`.
2. (R2) For a finite combination `y = Σ_{i<n} c i · u i` (`sum_range`),
   `⟨y, u (φ j)⟩` converges, by `CV_plus` and `CV_scal` and induction on
   `n`.
3. (R3) Let `M` be the closed linear span, `span_closure`: the points
   approximated by such combinations. It is a submodule (pad the shorter
   coefficient sequence with zeros) and closed (`closed_of_lim`). For
   `z ∈ M`, `⟨z, u (φ j)⟩` is Cauchy by L4, which is `weak_cauchy`'s
   three-term estimate with any approximants along which the inner
   products are Cauchy.
4. (R4) For any `z`, `z − ortho_proj z` is orthogonal to `M`, which
   holds every `u n`, so `⟨z, u n⟩ = ⟨ortho_proj z, u n⟩` (L6); hence
   every `⟨z, u (φ j)⟩` is Cauchy.
5. (R5) The limit functional is linear and bounded by `M ‖z‖`; `riesz`
   represents it. Generalize `WeakCompact`'s sections 3–4 to take the
   index `φ` and a proof that every `⟨z, u (φ j)⟩` is Cauchy, so that
   `weak_compact` and `weak_compact_hilbert` share them.

Tested by hand: for `u n = v` constant, `M` is the line through `v`,
`⟨z, v⟩ = ⟨ortho_proj z, v⟩`, and the limit is `v`; for an orthonormal
`u n`, `M` is their closed span and the limit is `0`.

**Lemmas in build order.**

(L1) the closed span, (L2) it holds every term, is a submodule and is
closed:

```coq
(* over `{Funext}, an inner product space V, u : nat -> V *)
Definition span_closure (z : V) : HProp
  := Build_HProp (forall eps : R, 0 < eps
       -> merely {n : nat & {c : nat -> R &
            inner_norm ip (z - sum_range (fun i => scalar (c i) (u i)) n) < eps}}).
Lemma span_closure_term (k : nat) : span_closure (u k).
Global Instance issubmodule_span_closure : IsSubmodule (R := R) span_closure.
#[local] Instance open_V : Open V := open_metric (inner_dist ip).
Lemma closed_span_closure : closed span_closure.
```

(L3) Cauchy from Cauchy approximants; (L4) Cauchy on the closed span;
(L5) the inner products with the terms see only the projection; (L6)
F1:

```coq
(* over `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}, a Hilbert space V,
   u : nat -> V, M : R, hb : forall n, inner_norm ip (u n) ≤ M *)
Lemma weak_cauchy_approx (φ : nat -> nat) (z : V)
  (happ : forall eps, 0 < eps -> merely {y : V & prod (inner_norm ip (z - y) < eps)
            (Cauchy_crit (fun j => ip y (u (φ j))))})
  : Cauchy_crit (fun j => ip z (u (φ j))).
Lemma weak_cauchy_span (z : V) (hz : span_closure ip u z)
  : Cauchy_crit (fun j => ip z (u (weak_index ip u u M hb j))).
Lemma inner_ortho_proj_seq (z : V) (n : nat)
  : ip z (u n) = ip (ortho_proj ip (span_closure ip u) (closed_span_closure ip u) z) (u n).
Theorem weak_compact_hilbert
  : {φ : nat -> nat & prod (increasing_index φ) {x : V & weak_lim ip (fun j => u (φ j)) x}}.
```

**Already in Quince.**

- `Differential/WeakLimit.v`: `weak_lim`, `weak_lim_subseq`,
  `weak_lim_norm_le`; `Differential/WeakCompact.v`: `weak_index`,
  `weak_index_cv`, `weak_cauchy`, `weak_value`, `isbounded_weak_value`,
  `weak_compact`.
- `Topology/OrthoProjection.v`: `orthogonal_complement`, `ortho_proj`,
  `ortho_proj_mem`, `ortho_proj_perp`.
- `Topology/ClosedLimit.v`: `closed_of_lim`; `Topology/Riesz.v`:
  `riesz`; `Hierarchy/RangeSum.v`: `sum_range`;
  `Analysis/CauchyComplete.v`: `Cauchy_crit`, `R_complete`.

Quince lacks the closed span and the non-separable statement.

**Obstacles.**

- `ExcludedMiddle` and `HasTrChoice 0 nat`, as in (e1): through
  `riesz`, `ortho_proj` (`nearest_point`) and `closed_of_lim`. The
  result is data, as `weak_compact`'s is.
- Do not name the closedness lemma `closed_span`:
  `DeepLearning/ExpSystemExists.v` declares a `Lemma closed_span`, and a
  name is declared in one file only (`standards/naming.md`).
- Real coefficients suffice; no rational span is needed, so the
  `Numbers/` layer problem of (e1)'s hint does not arise.

**Split.** One sub-node, (e1a x1): L1–L6 and the generalization of
`WeakCompact`'s sections 3–4. Locators: Schmidt, section 2.3, p. 30, and
footnote 11. Once it lands, `direct_method` and `convex_direct_method`
could drop their dense sequence; that change touches (e2)'s files and is
optional.

**Faults in the source.** None found.

**Checked against.** Schmidt, *Calculus of Variations*, p. 30 (rendered
pages). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The direct method (e2a)

Continues "The direct method". A short hint: the sources' proofs are
complete and (e2)'s `Differential/DirectMethod` already follows them for
real `J`, so this section gives the locators, the encoding of
`]−∞, +∞]`, a gap in one proof and the typechecked statements.

**Statements.**

- (F1) Schmidt, section 2.1, p. 15, the abstract existence theorem for
  `F : A → R̄` on a nonempty Hausdorff space `A`; statement (II),
  p. 16, sequential; its proof, p. 17, by a minimising sequence. The
  proof of (I) just before it treats `F ≡ ∞` first (every competitor is
  then a minimiser), and the proof of (II) assumes the same.
- (F2) Garguichevich et al., Definition 1.3 (sequential l.s.c.) and
  Definition 1.5 (coercive), p. 6, for `F : X → R̄`; Theorem 1.6
  (Weierstrass–Fréchet), p. 6: `F : X → ]−∞, +∞]` sequentially l.s.c.
  and sequentially coercive attains `inf_X F`. Proof on p. 6.
- Form to prove: in a Hilbert space with the weak topology, as (e2);
  `]−∞, +∞]` encoded as `xreal := maybe R` (`Combinatorics/Maybe`), with
  `nothing` for `+∞`. `Measure/ExtendedReal`'s `ennreal` is `[0, ∞]`
  only, so it does not serve.

**Route notes.** Decide by `ExcludedMiddle` whether some `F z` is
finite (Schmidt's `F ≡ ∞` case). If so, run `DirectMethod`'s proof on
the finite part: the infimum by `fun_inf` on `{x : V & F x finite}`, the
minimising sequence by countable choice, the limit by `weak_compact` (or
`weak_compact_hilbert` after (e1a)). `real_lt_xreal t a` is decidable by
cases and `Rle_lt_dec`, so the lower semicontinuity can be applied
without excluded middle. L1 ties the definitions to (e2)'s.

**Typechecked statements.**

```coq
Definition xreal : Type := maybe R.
Definition xreal_le_real (a : xreal) (t : R) : HProp
  := match a with inl x => Build_HProp (x ≤ t) | inr _ => Build_HProp Empty end.
Definition real_lt_xreal (t : R) (a : xreal) : Type
  := match a with inl x => t < x | inr _ => Unit end.
Definition xreal_le (a b : xreal) : Type
  := match a, b with
     | _, inr _ => Unit
     | inl x, inl y => x ≤ y
     | inr _, inl _ => Empty
     end.
Example xreal_le_infty (a : xreal) : xreal_le a nothing := match a with inl _ => tt | inr _ => tt end.
Example real_lt_infty (t : R) : real_lt_xreal t nothing := tt.
Example xreal_le_real_just (x t : R) : xreal_le_real (just x) t = Build_HProp (x ≤ t) := idpath.

(* over an inner product space V, F : V -> xreal *)
Definition IsWeaklyLSCX : Type
  := forall (u : nat -> V) (x : V), weak_lim ip u x
     -> forall t : R, real_lt_xreal t (F x)
     -> merely {N : nat & forall n, (N <= n)%nat -> real_lt_xreal t (F (u n))}.
Definition IsCoerciveX : Type
  := forall M : R, merely {r : R & forall x, xreal_le_real (F x) M -> inner_norm ip x ≤ r}.
(* L1 *)
Lemma isweaklylscx_just (J : V -> R)
  : iff (IsWeaklyLSCX ip (fun x => just (J x))) (IsWeaklyLSC ip J).
Lemma iscoercivex_just (J : V -> R)
  : iff (IsCoerciveX ip (fun x => just (J x))) (IsCoerciveFunctional ip J).
(* L2, F2, over `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}, a Hilbert space V,
   e, he : IsDenseSeq (inner_dist ip) e, hl : IsWeaklyLSCX ip F, hc : IsCoerciveX ip F *)
Theorem direct_method_x (x0 : V) : merely {x : V & forall z, xreal_le (F x) (F z)}.
```

**Already in Quince.** `Differential/DirectMethod.v`: `IsWeaklyLSC`,
`IsCoerciveFunctional`, `sublevel_cluster`, `coercive_bounded_below`,
`direct_method`; `Topology/DistSet.v`: `fun_inf`;
`Combinatorics/Maybe.v`: `maybe`.

**Gap in the source.** Garguichevich, proof of Theorem 1.6, p. 6
(rendered): it bounds a minimising sequence in a sublevel set, which
fails when `F ≡ +∞` (no `t` bounds `F (x_n)`); that case is trivial
(every point attains `inf_X F = +∞`), and Schmidt's proof of (I) on p. 17
treats it first. Also on p. 6, `lim inf_{k→∞} F (x_k)` should read
`F (x_{n_k})`, the subsequence. Both checked on the rendered page.

**Split.** One sub-node, (e2a x1): the definitions, L1 and
`direct_method_x`. Locators as above.

**Checked against.** Schmidt, *Calculus of Variations*, p. 15 (rendered
pages), pp. 16–17 (page text); Garguichevich et al., p. 6 (rendered pages).
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The direct method (e2b)

Continues "The direct method"; uses (e2a)'s `xreal` definitions.

**Statements.**

- (F1) Garguichevich et al., Theorem 1.7 (i), p. 7: for a Banach space
  `X` and a convex `F : X → ]−∞, +∞]`, `F` is l.s.c. exactly when it is
  w-l.s.c. Their l.s.c. is Definition 1.1, p. 5 (closed sublevel sets
  `{F ≤ t}`); the prefix `w` refers to the weak topology (p. 7). Their
  proof: sublevel sets of a convex `F` are convex, and by Hahn–Banach a
  convex set is closed exactly when it is weakly closed.
- Forms to prove (this hint's departures): a Hilbert space, so that a
  nearest point replaces Hahn–Banach (section 27's Hahn–Banach rows are
  absent); weak lower semicontinuity in the sequential sense
  (`IsWeaklyLSCX`), where theirs is topological; convexity through the
  epigraph (`IsConvexX`), to avoid arithmetic with `+∞`. (F2)
  `weakly_lscx_lscx`, without convexity; (F3) `convex_lscx_weakly_lscx`;
  (F4) `convex_lscx_iff`.

**Route.**

1. (R1) F2: norm convergence gives weak convergence
   (`inner_abs_le_norm`). For `u n → y` in norm inside `{F ≤ t}`, if
   `t < F y` the hypothesis puts `t < F (u n)` eventually, against
   `F (u n) ≤ t`; so `F y ≤ t` (cases on `F y` and `Rle_lt_dec`). The
   sublevel set holds its limits, so `closed_of_lim` closes it.
2. (R2) F3: `convex_continuous_weakly_lsc`'s proof, with `{F ≤ t}` for
   `{J ≤ J x − ε}` and the hypothesis in place of `closed_sublevel`. For
   `u n ⇀ x` and `t < F x`, `x` lies outside the convex closed set `C`;
   if `C` is empty there is nothing to show; otherwise `nearest_point`
   gives `y`, and `⟨x − y, u n⟩ → ⟨x − y, x⟩ > ⟨x − y, y⟩` puts `u n`
   outside `C` from some `N` on, that is `t < F (u n)`. `C` is convex by
   `IsConvexX` with `a = b = t`.
3. (R3) F4 from F2 and F3.

Tested by hand on `V = R`: the indicator of `[0, 1]` (`0` on it, `+∞`
off it) satisfies `IsConvexX` and both semicontinuities; the indicator
of `(0, 1]` fails both, at `u n = 1/(n+1) → 0`, where `F 0 = +∞` and
`F (u n) = 0`.

**Lemmas in build order.**

```coq
(* over an inner product space V, F : V -> xreal *)
Definition IsConvexX : Type
  := forall (x y : V) (a b t : R), xreal_le_real (F x) a -> xreal_le_real (F y) b
     -> 0 ≤ t -> t ≤ 1
     -> xreal_le_real (F (scalar t x + scalar (1 - t) y)) (t * a + (1 - t) * b).
(* over `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat}, a Hilbert space V, F : V -> xreal,
   #[local] Instance open_V : Open V := open_metric (inner_dist ip) *)
Definition IsLSCX : Type := forall t : R, closed (fun x => xreal_le_real (F x) t).
Theorem weakly_lscx_lscx (hw : IsWeaklyLSCX ip F) : IsLSCX.
Theorem convex_lscx_weakly_lscx (hconv : IsConvexX F) (hl : IsLSCX) : IsWeaklyLSCX ip F.
Theorem convex_lscx_iff (hconv : IsConvexX F) : iff IsLSCX (IsWeaklyLSCX ip F).
```

**Already in Quince.** `Differential/ConvexWeakLSC.v`:
`convex_continuous_weakly_lsc`, `convex_sublevel`;
`Topology/NearestExists.v`: `nearest_point`; `Topology/NearestPoint.v`:
`inner_of_nearest`; `Topology/ClosedLimit.v`: `closed_of_lim`,
`closed_lim`; `Topology/MetricClosed.v`: `closed_sublevel` (the step R2
replaces); `Algebra/Convex.v`: `IsConvex`.

**Obstacles.** `ExcludedMiddle` and `HasTrChoice 0 nat`, through
`nearest_point` and `closed_of_lim`, as in (e2). The emptiness of `C` is
decided by `LEM`, as `convex_continuous_weakly_lsc` does.

**Split.** One sub-node, (e2b x1), after (e2a x1): `IsConvexX`,
`IsLSCX`, F2–F4. Locators: Garguichevich, Definition 1.1, p. 5, and
Theorem 1.7 (i), p. 7.

**Faults in the source.** None in the statement. The proof's step
"by the Hahn–Banach theorem, a convex set is closed if and only if is
w-closed" is cited, not proved; R2 replaces it in a Hilbert space.

**Checked against.** Garguichevich et al., pp. 5, 7 (rendered pages). The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Operators

**Statements.** Wang (2012), read in the PDF:

- Exercise 3, p. 2: in a Banach algebra with unit, `1 + a` is invertible
  for `|a| < 1`, and the invertible elements form an open set.
- 2.1.3, p. 5 (rendered): inversion `I (x) = x⁻¹` is differentiable on
  the invertible elements with `I' (x) h = - x⁻¹ h x⁻¹`, by expanding
  `(1 + x⁻¹ h)⁻¹` as a geometric (Neumann) series.

Lebl, *Basic Analysis II*, version 6.3, Proposition 8.2.6, pp. 23–24,
proves openness and the continuity of inversion for finite-dimensional
spaces. His proof gets surjectivity from finite dimension, so it does not
carry over. Lang, *Real and Functional Analysis*, is closed and not read;
its chapter IV is cited from memory.

**Route.**

1. The Neumann series as a fixed point (this hint's suggestion; it
   avoids an operator norm on `L(E)`). For `A` with `‖A v‖ ≤ k ‖v‖` and
   `k < 1`, `x ↦ y + A x` is a `k`-contraction of `E`. Its fixed point
   solves `x - A x = y`, and its iterates from `0` are the partial sums
   `Σ_{i<n} Aⁱ y`. So `banach_iter_lim` is the Neumann series, and
   `neumann_inv` inverts `I - A` with `(1 - k) ‖(I - A)⁻¹ y‖ ≤ ‖y‖`.
2. Open invertibles: if `A` has inverse `B` bounded by `K_B` and
   `‖(C - A) v‖ ≤ c ‖v‖` with `c K_B < 1`, then `C = A (I - B (A - C))`
   and step 1 inverts the second factor. The inverse of `C` is bounded by
   `K_B / (1 - c K_B)`.
3. Continuity of inversion: `C⁻¹ - A⁻¹ = A⁻¹ (A - C) C⁻¹`, bounded by
   `K_B · c · 2 K_B` when `c K_B < 1/2`.
4. Derivative of inversion:
   `C⁻¹ - A⁻¹ + A⁻¹ (C - A) A⁻¹ = A⁻¹ (C - A) A⁻¹ (C - A) C⁻¹`, which is
   at most a constant times `c²`. This is the derivative
   `H ↦ - A⁻¹ H A⁻¹` stated with bound constants. Once section 27 (a)
   gives `L(E, F)` a norm, restate it as a `HasFDerivAt` on the open set
   of invertibles.

**Lemmas in build order.**

```coq
(* over `{Funext}, Banach E, A bounded linear with ‖A v‖ ≤ k ‖v‖, 0 ≤ k < 1;
   #[local] Instance open_E : Open E := open_metric (norm_dist nE) *)
Definition neumann_step (y x : E) : E := y + A x.
Global Instance iscontraction_neumann (y : E) : IsContraction (norm_dist nE) k (neumann_step y).
Definition neumann_partial (y : E) (n : nat) : E := nat_iter n (neumann_step y) 0.
Lemma neumann_partial_succ (y : E) (n : nat)
  : neumann_partial y (S n) = y + A (neumann_partial y n).
Definition neumann_inv (y : E) : E
  := (banach_fixed_point (norm_dist nE) k (neumann_step y) (tr 0)).1.
Theorem neumann_series (y : E) : is_lim (neumann_partial y) eventually (neumann_inv y).
Theorem neumann_inv_left (y : E) : neumann_inv y - A (neumann_inv y) = y.
Theorem neumann_inv_right (x : E) : neumann_inv (x - A x) = x.
Theorem neumann_inv_bound (y : E) : (1 - k) * nE (neumann_inv y) ≤ nE y.
Global Instance isboundedlinear_neumann_inv : IsBoundedLinear nE nE neumann_inv.

Definition IsInverseOp {E F : Type} `{Plus E, Scalar R E} `{Plus F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) (B : F -> E) : Type
  := prod (prod (IsBoundedLinear nE nF A) (IsBoundedLinear nF nE B))
          (prod (forall v, B (A v) = v) (forall w, A (B w) = w)).
(* over `{Funext}, Banach E and F, IsInverseOp nE nF A B, ‖B w‖ ≤ KB ‖w‖ *)
Theorem invertible_open (C : E -> F) `{!IsBoundedLinear nE nF C} (c : R) (hc0 : 0 ≤ c)
  (hc : forall v, nF (C v - A v) ≤ c * nE v) (hcK : c * KB < 1)
  : {B' : F -> E & prod (IsInverseOp nE nF C B')
       (forall w, (1 - c * KB) * nE (B' w) ≤ KB * nF w)}.
Theorem inverse_continuous (C : E -> F) (B' : F -> E) (hC : IsInverseOp nE nF C B')
  (c : R) (hc0 : 0 ≤ c) (hc : forall v, nF (C v - A v) ≤ c * nE v) (hcK : c * KB < 1 / 2)
  (w : F) : nE (B' w - B w) ≤ 2 * KB * KB * c * nF w.
Theorem inverse_deriv
  : forall eps : R, 0 < eps -> merely {d : R & prod (0 < d)
      (forall (C : E -> F) (B' : F -> E) (c : R), IsInverseOp nE nF C B' -> 0 ≤ c -> c < d
         -> (forall v, nF (C v - A v) ≤ c * nE v)
         -> forall w, nE (B' w - B w + B (C (B w) - A (B w))) ≤ eps * c * nF w)}.
```

**Already in Quince.**

- `Topology/Contraction`: `banach_fixed_point`, `banach_iter_lim`,
  `fixed_point_unique`, `iter_tail_le`.
- `Topology/FilterLimit.is_lim`, `Topology/Metric.open_metric`.
- `Analysis/GeometricSeries.GP_infinite` for the scalar bound
  `Σ kⁱ = 1 / (1 - k)`, if a batch prefers the series route to the
  fixed-point route.

**Obstacles.**

- `banach_fixed_point` ends in `Qed`, so `neumann_inv` does not compute.
  Its properties come from `.2` and uniqueness, which suffices.
- `IsBanach` must expose `IsComplete (norm_dist nE)` for instance
  search (it does in the proposed shape: `banach_complete ::`).
- No `ExcludedMiddle`.
- Order: the inverse function row needs `invertible_open` for the
  derivative of the inverse at points other than the centre. The map
  lists this row after it; build this row first (the inverse function
  row's Sources now name it).

**Split.** One batch: the fixed-point Neumann inverse, openness,
continuity and the derivative of inversion. If section 27 (a) has landed
with an operator norm, add the `HasFDerivAt` restatement in the same
batch.

**Landed** 2026-11-07, as the hint's route, in `Functional/Neumann`,
`Differential/OperatorInverse` (`inverse_bound`, `invertible_open`, with
the inverse `perturb_inv`) and `Differential/InverseDeriv`
(`inverse_continuous`, `inverse_deriv`, `inverse_deriv_norm`).
`inverse_bound` needs no completeness and serves every inverse of `C`,
not only the Neumann one. The operator-norm form takes `c = ‖C - A‖` in
`L(E, F)` through `BoundedLinearComplete.bl_diff_le`; it is not a
`HasFDerivAt`, since inversion is defined only on the invertibles. A
`HasFDerivAt` statement needs inversion as a map on an open subset, which
`Differential/FDeriv` does not have.

**Checked against.** Wang, pp. 2 and 5 (text, and p. 5 rendered); Lebl,
version 6.3, pp. 23–24 (text); Lang from memory, not read; step 1 is
this hint's; the statements typechecked at `05b6a89`.

## Operators (b)

Continues "Operators". Blocked: Quince has no Banach algebra class.
Section 27's Banach algebras row (absent) proposes `IsBanachAlgebra` in
its hint, and that hint's split (1), step 2, also proves F1 and F2
below. The two rows overlap; whichever lands first should hold the class
and F1–F2, and the other should cite them (`standards/naming.md`, one
name, one statement).

**Statements.**

- Wang, p. 2: a Banach algebra is a Banach space that is an algebra with
  `|ab| ≤ |a| |b|`; Wang does not require `|1| = 1`. Section 27's
  proposed class adds `balg_norm_one`; F1–F3 do not use it.
- (F1) Wang, Exercise 3, p. 2: in a Banach algebra `B` with identity,
  `1 + a` is invertible for `|a| < 1`.
- (F2) Same exercise: the invertible elements `B^×` form an open set.
- (F3) Wang 2.1.3, p. 5: `I (x) = x⁻¹` is differentiable at every
  `x ∈ B^×` with `I' (x) h = − x⁻¹ h x⁻¹`.
- Forms to prove (this hint's): over `R`, since `HasFDerivAt` is a real
  derivative; a complex algebra would need its real restriction. F3 for
  a total map `inv` that inverts every `z` near `x`, since the
  derivative on an open subset needs row (a4).

**Route.**

1. (R1) Left and right multiplication by `a` are bounded module maps
   (`algebra_scalar_mult_l`, `_r`, `balg_submult`).
2. (R2) F1 from `Functional/Neumann`: `neumann_inv` for `A = mult_left (− a)`
   and `k = ‖a‖` at `y = 1` gives `b` with `(1 + a) b = 1`
   (`neumann_inv_left`); for `mult_right (− a)`, `b'` with
   `b' (1 + a) = 1`; then `b' = b' (1 + a) b = b`. No `ExcludedMiddle`.
3. (R3) F2: `z = x (1 + x⁻¹ (z − x))`, and
   `‖x⁻¹ (z − x)‖ ≤ ‖x⁻¹‖ ‖z − x‖ < 1` for `‖z − x‖ < 1 / (‖x⁻¹‖ + 1)`.
4. (R4) F3: `z⁻¹ − x⁻¹ + x⁻¹ h x⁻¹ = x⁻¹ h x⁻¹ h z⁻¹` for `z = x + h`, and
   `‖z⁻¹‖ ≤ 2 ‖x⁻¹‖` for `‖h‖ ≤ 1 / (2 ‖x⁻¹‖ + 1)` by
   `one_plus_inverse_bound`; the remainder is at most
   `2 ‖x⁻¹‖³ ‖h‖²`. This is Wang's series expansion of p. 5 with the
   series summed by R2.

Tested on `B = R` with `Rabs`: `(1 + a)⁻¹ = 1 / (1 + a)` for `|a| < 1`,
and the derivative of `1/z` at `x` is `h ↦ − h / x²`.

**Lemmas in build order.**

```coq
(* section 27's proposed shape, unchanged *)
Class IsBanachAlgebra {K : Type} (A : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
  `{Plus A, Mult A, Zero A, One A, Neg A, Scalar K A} (abs : K -> R) `{!IsRing K}
  `{!IsAbsValue abs} (nrm : A -> R) := {
  balg_algebra :: IsAlgebra K A ;
  balg_banach :: IsBanachModule A abs nrm ;
  balg_submult : forall a b : A, nrm (a * b) ≤ nrm a * nrm b ;
  balg_norm_one : nrm 1 = 1 }.
Definition balg_invertible {A : Type} `{Mult A, One A} (a : A) : Type
  := {b : A & prod (a * b = 1) (b * a = 1)}.
(* over `{Funext}, IsBanachAlgebra (K := R) A Rabs nrm *)
Definition mult_left (a : A) (v : A) : A := a * v.
Definition mult_right (a : A) (v : A) : A := v * a.
Global Instance ismodulehom_mult_left (a : A) : IsModuleHom (R := R) (mult_left a).
Global Instance ismodulehom_mult_right (a : A) : IsModuleHom (R := R) (mult_right a).
Theorem one_plus_invertible (a : A) (ha : nrm a < 1) : balg_invertible (1 + a).
Lemma one_plus_inverse_bound (a : A) (ha : nrm a < 1)
  : (1 - nrm a) * nrm (one_plus_invertible a ha).1 ≤ nrm 1.
Theorem balg_units_open (x : A) (hx : balg_invertible x)
  : merely {r : R & prod (0 < r) (forall z, nrm (z - x) < r -> balg_invertible z)}.
Theorem balg_inv_fderiv (x : A) (inv : A -> A) (r : R) (pr : 0 < r)
  (hinv : forall z, nrm (z - x) < r -> prod (z * inv z = 1) (inv z * z = 1))
  : HasFDerivAt nrm nrm inv x (fun h => - (inv x * h * inv x)).
Example balg_invertible_R (a : R) (b : R) (e : (1 + a) * b = 1) (e' : b * (1 + a) = 1)
  : balg_invertible (1 + a) := (b; (e, e')).
```

The name `invertible_open` is taken by `Differential/OperatorInverse`;
hence `balg_units_open`.

**Already in Quince.** `Functional/Neumann.v`: `neumann_inv`,
`neumann_inv_left`, `neumann_inv_right`, `neumann_inv_bound`;
`Algebra/AlgebraOver.v`: `IsAlgebra`; `Functional/Normed.v`:
`IsBanachModule`, `IsAbsValue`; `Differential/FDeriv.v`: `HasFDerivAt`.

**Obstacles.** No `ExcludedMiddle`, no choice. `balg_invertible` is a
proposition (inverses are unique), as section 27's hint says; the
inverse is data from `neumann_inv`. Section 27's class is over any `K`
with an absolute value; F3 needs `K = R`.

**Split.**

- (b x1), after the Banach algebra class exists: R1–R3, `mult_left`,
  `mult_right`, F1, `one_plus_inverse_bound`, F2. Wang, Exercise 3, p. 2.
- (b x2): F3. Wang 2.1.3, p. 5.

**Faults in the source.** None found in Exercise 3 or 2.1.3 (rendered
pp. 2 and 5).

**Checked against.** Wang, *Banach Calculus*, pp. 2, 5 (rendered pages). The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Picard–Lindelöf in `C [a, b]`

**Statements.**

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
  AMS, the author's preliminary version: Theorem 2.1 (the contraction
  principle on a closed subset of a Banach space, with the a priori bound
  `‖Kⁿ x - x̄‖ ≤ θⁿ / (1 - θ) ‖K x - x‖`), p. 35; Theorem 2.2
  (Picard–Lindelöf), p. 38 (rendered): for `f` continuous and locally
  Lipschitz in `x` uniformly in `t`, a unique local solution exists on
  `[t₀, t₀ + T₀]` with `T₀ = min {T, δ / M}`, where `M` bounds `|f|` on
  `[t₀, t₀ + T] × B̄_δ (x₀)`. Theorem 2.9, p. 44: Lipschitz dependence on
  the initial value, with the bound `|x₀ - y₀| e^{L |t - t₀|}`.
  Theorem 2.10, p. 46: `Cᵏ` dependence. Section 6.2, p. 188, and
  Theorem 6.1, p. 189: the flow of an autonomous equation and its group
  law.
- Wang (2012), section 4, pp. 12–16: the same in a Banach space. The
  solution is the fixed point of `α ↦ x + ∫₀ᵗ f (u, α u) du` on
  `C (I_b, B̄_{2r} (z))` (4.2, pp. 12–13). Smooth dependence (4.4,
  pp. 14–16) applies the implicit function theorem to
  `T (x, σ) = x + ∫₀^· f (σ u) du - σ`, following Pugh–Robbin and Lang.

Dieudonné's chapter X is "Existence theorems" (title checked as for the
Fréchet row); its sections are not checked.

**Route.**

1. Work in `R`ⁿ (section 9's `fvec n`), where section 5's integral
   applies coordinatewise; the Banach-valued case waits for the integral
   the higher-derivative row reports missing.
2. The space `C ([a, b], R`ⁿ`)`: continuous maps constant outside
   `[a, b]` (the same device as `C1ab`), with the sup distance. That
   distance is the least upper bound of `‖x t - y t‖` over `[a, b]` from
   `completeness`, bounded by `continuity_ab_bound`. Completeness: a
   uniformly Cauchy sequence converges pointwise (`R`ⁿ complete,
   `Topology/Hilbert`), uniformly, and the limit is continuous
   (`Analysis/UniformConvergence.cvu_continuity`, coordinatewise).
3. The integral equation is equivalent to the initial value problem
   (`Analysis/Primitive`, `FTC_Riemann`, coordinatewise).
4. Picard–Lindelöf: the Picard map is a contraction on the closed
   ball of radius `δ` in `C ([t₀, t₀ + T₀])` when `L T₀ < 1` (Teschl's
   first proof, before he removes `T₀ < 1/L` in section 2.3). Apply
   `banach_fixed_point` on the closed ball. The ball's completeness is
   the inverse function row's `iscomplete_cball` argument for a metric
   space.
5. Uniqueness: two solutions in the ball are fixed points of the same
   contraction (`fixed_point_unique`).
6. Lipschitz dependence: a Gronwall estimate, or, as in Wang 4.2, the a
   priori bound of the contraction with the initial value moved. The
   latter gives `‖φ x₀ - φ y₀‖ ≤ ‖x₀ - y₀‖ / (1 - L T₀)` with no
   exponential. State whichever the batch proves; the hint states
   Teschl's exponential form.
7. Differentiable dependence: Teschl's route through the variational
   equation `Y' = D_x f (t, φ) Y`, `Y (t₀) = v` and a Gronwall estimate on
   the remainder, or Wang's route through the implicit function theorem
   on `C (I_b)`. The latter needs the Banach implicit function theorem on
   `C (I_b, R`ⁿ`)` and so the operators and inverse function rows.
8. Flows: for autonomous Lipschitz `g`, `φ (s + t) x = φ t (φ s x)` by
   uniqueness (both sides solve the equation from `φ s x`).

**Lemmas in build order.**

```coq
(* over `{Funext} `{ExcludedMiddle} {n : nat}, V := fvec (R := R) n,
   nrm := inner_norm dot *)
Definition solves_ivp (f : R -> V -> V) (t0 T : R) (x0 : V) (x : R -> V) : Type
  := prod (x t0 = x0)
       (forall (t : R) (i : Fin n), t0 ≤ t -> t ≤ t0 + T
          -> derivable_pt_lim (fun s => x s i) t (f t (x t) i)).
Definition solves_integral_eq (f : R -> V -> V) (t0 T : R) (x0 : V) (x : R -> V) : Type
  := forall (t : R) (i : Fin n), t0 ≤ t -> t ≤ t0 + T
     -> is_integral (fun s => f s (x s) i) t0 t (x t i - x0 i).
(* proposed carrier of C ([a, b], R^n) *)
Definition Cab (a b : R) : Type
  := {x : R -> V & prod (forall (i : Fin n) (t : R), continuity_pt (fun s => x s i) t)
                        (prod (forall t, t ≤ a -> x t = x a) (forall t, b ≤ t -> x t = x b))}.
Definition cab_dist (a b : R) (x y : Cab a b) : R.   (* proposed; body: a least upper bound *)
Global Instance ismetric_cab (a b : R) : IsMetric (cab_dist a b).
Global Instance iscomplete_cab (a b : R) (hab : a ≤ b) : IsComplete (cab_dist a b).
(* with f continuous in t, continuous in x, bounded by Mf and Lf-Lipschitz
   on [t0, t0 + T] × B̄ (x0, delta), 0 < T, 0 < delta *)
Lemma ivp_iff_integral_eq (x : R -> V) (T0 : R) (hT0 : T0 ≤ T)
  (cx : forall (i : Fin n) t, continuity_pt (fun s => x s i) t)
  : iff (solves_ivp f t0 T0 x0 x) (solves_integral_eq f t0 T0 x0 x).
Theorem picard_lindelof
  : merely {T0 : R & {x : R -> V & prod (0 < T0) (solves_ivp f t0 T0 x0 x)}}.
Theorem ivp_unique (T0 : R) (hT0 : T0 ≤ T) (x y : R -> V)
  (hx : solves_ivp f t0 T0 x0 x) (hy : solves_ivp f t0 T0 x0 y)
  (bx : forall t, t0 ≤ t -> t ≤ t0 + T0 -> nrm (x t - x0) ≤ delta)
  (by' : forall t, t0 ≤ t -> t ≤ t0 + T0 -> nrm (y t - x0) ≤ delta)
  : forall t, t0 ≤ t -> t ≤ t0 + T0 -> x t = y t.
(* with phi y0 a solution from y0 for every y0 and f globally Lf-Lipschitz *)
Theorem lipschitz_dependence (x0 y0 : V) (t : R) (h0 : t0 ≤ t) (h1 : t ≤ t0 + T)
  : nrm (phi x0 t - phi y0 t) ≤ nrm (x0 - y0) * exp (Lf * (t - t0)).
Theorem differentiable_dependence (Df : R -> V -> V -> V)
  (hDf : forall t x, HasDerivativeAt (f t) x (Df t x))
  (x0 : V) (Y : R -> V -> V)
  (hY : forall v, solves_ivp (fun t w => Df t (phi x0 t) w) t0 T v (fun t => Y t v))
  (t : R) (h0 : t0 ≤ t) (h1 : t ≤ t0 + T)
  : HasDerivativeAt (fun y0 => phi y0 t) x0 (Y t).
(* autonomous g, Lg-Lipschitz, with phi t x solving from x for |t| ≤ T *)
Theorem flow_add (s t : R) (x : V) (hs : Rabs s ≤ T) (ht : Rabs t ≤ T) (hst : Rabs (s + t) ≤ T)
  : phi (s + t) x = phi t (phi s x).
```

**Already in Quince.**

- `Topology/Contraction` (`banach_fixed_point`, `fixed_point_unique`),
  `Topology/SupMetric` (the complete sup metric over a finite type: the
  model for `cab_dist`, not usable directly, since `[a, b]` is not
  finite).
- `Analysis/UniformConvergence.cvu_continuity`, `Analysis/Primitive`,
  `Analysis/FTC.FTC_Riemann`, `Analysis/Integral.is_integral`,
  `Analysis/ExtremeValue.continuity_ab_bound`.
- `Analysis/FrechetDerivative.HasDerivativeAt` for the dependence on
  initial data; `Analysis/Exp` for the exponential bound.

**Obstacles.**

- `C [a, b]` is a missing prerequisite: section 27's normed spaces (a)
  lists section 12's Hilbert spaces, `R`ⁿ and `C` as instances, but not
  `C [a, b]`, and section 12's sup metric is over finite types only. Since
  2026-10-22 the space is section 27's `C(K, F)` row at `K = [a, b]`,
  which this row now needs; this hint's `Cab` and sub-node (g1) are a
  proposal for that row, better built there than as a sub-node here.
- The row's prerequisite "the inverse function row" is needed only for
  Wang's route to differentiable dependence (step 7). Teschl's route
  needs the mean value inequality of the same row and a Gronwall lemma
  (absent; one-variable, for `Analysis/`).
- The row's statement is in `R`ⁿ in effect. Picard–Lindelöf in a Banach
  space, as Wang states it, needs the Banach-valued integral (see the
  higher-derivative row).
- `ExcludedMiddle` enters through section 5's integral and extreme value
  theorem. `cab_dist`'s body is a least upper bound (no choice), and the
  fixed point is data, but the time `T₀` comes from `merely` bounds, so
  `picard_lindelof` is `merely`.
- `by` is a keyword-like name in some tactic notations; the hypothesis is
  named `by'` above.

**Split.** (g1) `Cab`, its sup distance and completeness; (g2) the
integral equation, Picard–Lindelöf and uniqueness; (g3) Lipschitz and
differentiable dependence (with a Gronwall lemma); (g4) flows of
autonomous fields and their group law. Four batches.

**Re-split 2026-11-07.** Section 27's `C(K, F)` row landed first
(`Functional/ContinuousMaps`, `ContinuousMapsComplete`), so the space is
`CMap (sub_dist Rdist (closed_interval a b)) (inner_norm dot)`, Banach by
`isbanachmodule_cmap` with `compact_c_interval`, and the proposed `Cab`
is not built. The map's rows are now (g1) the Picard map and its
estimates, (g2) existence and uniqueness, (g3) dependence, (g4) flows.

**Landed (g1), 2026-11-07.** `Differential/PicardMap`: `IsContinuousField`
(joint continuity in epsilon-delta form), `clamp_pt` and `ext` (a point
extended to `R` by `MinMax.clamp`), `integrand`, `picard_int` (coordinatewise
`Primitive.primitive` from `a`), `picard`. `Differential/PicardBounds`:
`InBall`, `picard_bound`, `picard_lipschitz`, `picard_maps_ball`
(`n M (b - a) ≤ δ`), `picard_sup_lipschitz` (constant `n L (b - a)`),
`solves_ivp`, `picard_sol`, `picard_fixed_solves`. The estimates carry a
factor `n`, from `Hilbert.norm_le_sum_coord`; Teschl's have none.
For (g2): take `b = t₀ + T₀` with `n M T₀ ≤ δ` and `n L T₀ < 1`; the ball
`InBall` is a closed subset of the Banach space, complete as a metric
subspace (compare `Functional/NormBall.cball` and
`Topology/CompactSubspace.sub_dist`); `Topology/Contraction`'s
`banach_fixed_point` gives the fixed point and `picard_fixed_solves` the
solution. Uniqueness needs the converse of `picard_fixed_solves`: a
solution staying in the ball is a fixed point, by `Analysis/FTC` on each
coordinate.

**Landed (g2), 2026-11-07.** `Differential/PicardLindelof`: `picard_center`
(the constant map), `inball_cball` (`InBall` is `cball` around it),
`picard_ball`, `picard_fixed_point`, `picard_lindelof_ball`, and Teschl's
form `picard_lindelof` on `[t₀, t₀ + picard_time]`, with
`picard_time = min {T, δ / (n M + 1), 1 / (n L + 1)}`.
`Differential/PicardUnique`: `coords_continuous` (coordinatewise
continuity gives norm continuity, by `finite_choice` and
`fin_common_radius`), `sol_cmap`, `sol_fixed` (a solution is a fixed
point, by `FTC_Riemann`), `picard_unique`, `ivp_unique`,
`picard_lindelof_unique`. For (g3): `sol_cmap` and `sol_fixed` move a
solution into `C([a, b], R`ⁿ`)`, so Lipschitz dependence can compare two
fixed points with the contraction's a priori bound (Wang's route) before
any Gronwall lemma.

**Landed (g3a), 2026-11-07.** `Analysis/Gronwall.gronwall`: `φ t ≤ α + β
∫ₐᵗ φ` (section 5's `primitive`, `φ` continuous on `R`, `β ≥ 0`) gives
`φ t ≤ α e^{β (t - a)}` on `[a, b]`, through the weight `exp_decay β t`.
`Differential/PicardDependence`: `ext_dist` (the distance of two points of
`C` through `ext`), `picard_int_diff_le`, `sol_dist_le`,
`lipschitz_dependence` (`‖X t - Y t‖ ≤ ‖x₀ - y₀‖ e^{n L (t - a)}`, for `f`
Lipschitz on `[a, b] × R`ⁿ) and `ivp_unique_lipschitz`. Not done: the
local form of Teschl's Theorem 2.9 (joint continuity in `(t, t₀, x₀)`) and
Theorem 2.8's perturbation term `M / L (e^{L t} - 1)`. For (g3b), the
variational equation `Y' = D_x f (t, φ) Y` is linear, so (g2) or
`lipschitz_dependence` gives its solution; the remainder estimate is a
second use of `gronwall` with `α` small.

**Landed (g3b1), 2026-11-07.** (g3b) split into (g3b1) and (g3b2).
`Differential/VariationalEquation`: for linear `A t` bounded by `K` with
`IsContinuousField A`, `linfield_lipschitz`, `variational_hom` (by
`ivp_unique_lipschitz`, so `v ↦ Ψ v t` is a module map) and
`variational_bound`. `Differential/DependenceRemainder`: `linearizes_along f A X
a b e r` (within `r` of `X t`, `‖f t u - f t (X t) - A t (u - X t)‖ ≤ e ‖u - X t‖`),
`uniformly_linearized`, and `dep_remainder_le`, Teschl's Gronwall step with
`θ = φ (x₀ + h) - φ x₀ - Ψ h` as `ext_dist (xY - xX) xP`.
`Differential/DifferentiableDependence`: `dependence_remainder` and
`differentiable_dependence`, through `FDerivEuclid.fderiv_iff_deriv`.
Existence of `Ψ` is a hypothesis: global existence for linear equations is not
in the library (Picard–Lindelöf here is local). For (g3b2): prove
`uniformly_linearized f (fun t => D_x f (t, X t)) X a b` from `D_x f` jointly
continuous on `[a, b] × Rⁿ`, by `Differential/MeanValueIneq.lipschitz_near`
applied to `f t - D_x f (t, X t)` on a ball, with a radius uniform in `t` from
compactness of `[a, b]` (Teschl's "uniform continuity of the partial
derivatives", p. 47).

**Landed (g3b2a), 2026-11-07.** (g3b2) split into (g3b2a) and (g3b2b).
`Differential/LinearizeAlong`: `uniform_deriv_along D X a b` (for every `k > 0`
a `ρ > 0` with `‖D t z v - D t (X t) v‖ ≤ k ‖v‖` when `‖z - X t‖ < ρ`),
`linearized_of_deriv` (by `lipschitz_near` on the ball of radius `ρ`, with
`r = ρ / 2`), and `differentiable_dependence_deriv`, which still takes `cA`
(`IsContinuousField (fun t => D t (φ x₀ t))`) and the bound `K` as hypotheses.
For (g3b2b): from `D` jointly continuous in operator norm (the epsilon-delta form
of `IsContinuousField`, with `‖D s w v - D t z v‖ ≤ ε ‖v‖`) and `X` continuous,
cover `[a, b]` by the intervals where both stay close, take a finite subcover
from `compact_c_interval`, and the least radius by `PicardUnique.fin_common_radius`
(or `CompactMetric.lebesgue_number`); the same cover gives `K` and `cA`.

**Checked against.** Teschl, author's version, pp. 35, 38, 44, 46–47 (pp. 46 and 47 rendered) and
188–189 (text, and p. 38 rendered); Wang, pp. 12–16 (text); Dieudonné's
chapter title from Wikipedia's contents list; the statements typechecked
at `05b6a89`.

## Infinite-dimensional geometry

**Statements.** A far target; statements only, no lemma chain.

- A. Kriegl and P. W. Michor, *The Convenient Setting of Global
  Analysis*, AMS Mathematical Surveys and Monographs 53 (1997), the
  author-hosted PDF: 3.12, p. 30, cartesian closedness: `f : U₁ × U₂ → F`
  is smooth exactly when `f^∨ : U₁ → C^∞ (U₂, F)` exists and is smooth
  (the exponential law); 27.1, p. 264, manifolds by charts into
  convenient vector spaces; 42.1, p. 439, `C^∞ (M, N)` for finite-dimensional
  `M`, `N` is a smooth manifold modelled on spaces of sections with
  compact support; 51.17, p. 562, the Nash–Moser inverse function
  theorem: a tame smooth map between tame Fréchet spaces whose
  derivative has a tame smooth family of inverses is locally bijective
  with tame smooth inverse. Their section 51 follows Hamilton's approach.
- Hamilton, "The inverse function theorem of Nash and Moser", Bull. AMS
  7 (1982): not read. The AMS and Project Euclid copies were behind a
  bot check on 2026-10-21. The statement above is taken from Kriegl and
  Michor instead.
- Lang, *Fundamentals of Differential Geometry*: closed, not read;
  Banach manifolds there are cited from memory.

**Route.**

1. Banach manifolds are section 24's smooth manifolds with a Banach
   model space. The atlas's transition maps are smooth in the sense of
   the higher-derivative row's towers. Section 24 should state its atlas
   over a normed model space, so that `R`ⁿ is one case and there is one
   definition of a manifold (`hierarchy.md`).
2. Fréchet spaces: a sequence of seminorms, increasing and separating,
   with a metric whose convergence is convergence in every seminorm, and
   complete. The metric `Σ 2⁻ᵏ min (1, p_k)` needs only section 5's
   series.
3. Convenient calculus (Kriegl–Michor chapter I) defines smoothness by
   smooth curves. It is a different notion from the Fréchet derivative,
   and their agreement on Banach spaces is a theorem there, not a
   definition. It is far from the rest of this section.
4. Nash–Moser: tame estimates, smoothing operators, and a Newton
   iteration. Far.

**Lemmas in build order.**

```coq
(* proposed shapes only, over `{Funext} and Banach E *)
Definition IsSmoothOn (U : E -> HProp) (f : E -> E) : Type
  := {D : forall k : nat, E -> (Fin k -> E) -> E &
        forall (n k : nat) (x : E), U x -> (k < n)%nat -> HasFDerivML nE nE (D k) x (D (S k) x)}.
Record IsBanachAtlas (M : Type) (I : Type) (dom : I -> M -> HProp) (chart : I -> M -> E) := {
  atlas_cover : forall m : M, merely {i : I & dom i m} ;
  atlas_inj : forall (i : I) (m m' : M), dom i m -> dom i m' -> chart i m = chart i m' -> m = m' ;
  atlas_open : forall (i : I) (m : M), dom i m -> merely {r : R & prod (0 < r)
      (forall x, nE (x - chart i m) < r -> merely {m' : M & prod (dom i m') (chart i m' = x)})} ;
  atlas_transition : forall i j : I, {tau : E -> E & prod
      (IsSmoothOn (fun x => merely {m : M & prod (prod (dom i m) (dom j m)) (chart i m = x)}) tau)
      (forall m, dom i m -> dom j m -> tau (chart i m) = chart j m)} }.
Class IsSeminormSeq (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (p : nat -> V -> R) := {
  seminorm_module :: IsLeftModule R V ;
  seminorm_nonneg : forall k v, 0 ≤ p k v ;
  seminorm_scalar : forall k c v, p k (scalar c v) = Rabs c * p k v ;
  seminorm_triangle : forall k u v, p k (u + v) ≤ p k u + p k v ;
  seminorm_mono : forall k v, p k v ≤ p (S k) v ;
  seminorm_separates : forall v, (forall k, p k v = 0) -> v = 0 }.
Definition IsFrechetSpace (V : Type) `{Plus V, Zero V, Neg V, Scalar R V} (p : nat -> V -> R)
  (d : V -> V -> R) : Type
  := prod (IsSeminormSeq V p)
       (prod (IsMetric d)
          (prod (IsComplete d)
             (forall (u : nat -> V) (x : V),
                iff (forall e, 0 < e -> merely {N : nat & forall m, (N <= m)%nat -> d (u m) x < e})
                    (forall k e, 0 < e -> merely {N : nat & forall m, (N <= m)%nat -> p k (u m - x) < e})))).
```

**Already in Quince.**

- Nothing specific. `Topology/Metric`, `CompleteMetric`, and the rows
  above.

**Obstacles.**

- `IsSeminormSeq` and `IsNormed` share three fields. Under
  `hierarchy.md` a seminorm class should come first, with `IsNormed`
  refining it by `normed_zero`. Raise this with section 27 before
  either lands.
- Scope: the row bundles four subjects, three of which are research-level
  (convenient calculus, mapping spaces, Nash–Moser). Banach manifolds
  overlap section 24's smooth manifolds row and should share its
  definition rather than add a second one.
- The atlas above asks transition maps to be smooth on the overlap's
  image. It needs that image to be open, which `atlas_open` gives only
  for each chart's own image. A batch should check the overlap.

**Split.** (h1) Banach manifolds as section 24's atlases over a Banach
model; (h2) Fréchet spaces by seminorms, with `C^∞ ([a, b])` as an
example; (h3) convenient calculus and the exponential law; (h4) mapping
spaces `C^∞ (M, N)`; (h5) Nash–Moser. Each is at least one batch; (h3)
to (h5) are far targets.

**Checked against.** Kriegl and Michor (1997), author's PDF, contents
and 3.12, 27.1, 42.1, 51.17 (text); Hamilton not read; Lang from memory;
the shapes typechecked at `05b6a89`.
