# Hints: 27. Functional analysis and operator theory

Hints for the absent original nodes of section 27 of the concept map,
[27-functional-analysis.md](../concept-map/27-functional-analysis.md);
[README.md](README.md) says what a hint holds. The statements below
typecheck, with their proofs `Admitted`, against `05b6a89`. Declarations
marked "proposed shape" do not exist yet; each is stated once, in the
first hint that needs it, and later hints reuse it. The section says each
node is split before work starts; each hint ends with a proposed split.

Works read for these hints: Axler, *Measure, Integration & Real
Analysis*, Springer GTM 282 (2020), author's PDF dated 2026-06-12, cited
by printed page; Lebl, *Basic Analysis II*, version 6.3 (2026-05-15);
C.-L. Wang, *Banach Calculus*, lecture notes (National Taiwan
University, 2011–12); Shapiro, *Functional Analysis, Princeton
University MAT520, Lecture Notes*, typeset 2025-12-10; Schnaubelt,
*Spectral Theory*, lecture notes of summer semester 2025 (KIT, dated
2025-07-30), cited by printed page; Sørensen's lecture log for
*Functional Analysis II* (LMU, winter 2011/12, last updated
2012-02-07); MIT OCW 18.102 (spring 2021, C. Rodriguez), lecture 22
(2021-05-11), read in its LaTeX source; and the nLab page "Hahn-Banach
theorem" (source read 2026-10-21). Dieudonné, *Foundations of Modern
Analysis*, Bishop and Bridges, *Constructive Analysis*, Luxemburg (1962)
and Pincus (1974) were not available; what a hint says of them is from
memory and is marked so. The row's Schnaubelt citation is the 2023
notes; the author's page now serves the 2025 notes, which were read.

## Normed spaces (a)

(a1), steps 1–3, landed 2026-11-06 in `Functional/Normed` and
`NormedInstances`, with these departures from the block below.
`absval_neg_one` is false over the trivial ring, which `IsRing` allows and
where `abs 1 = 0`, so the file has `absval_neg_one_scale`
(`abs (- 1) * n = n` when `abs 1 * n = n`) and `absval_neg`. `isbanach_C`
needs no `Funext`. Added: `normed_minus_split`, `isbanach_Rabs`,
`isleftmodule_R_C`, `iscomplete_Cmod`, `isbanachmodule_C_self`.

(a2), steps 4–6, landed 2026-11-06 in `Functional/BoundedLinear` and
`OperatorNorm`, with these departures from the block below, which every
later hint here should read through; (a3) starts at step 7.

- The block's `op_norm_le` and `bounded_linear_of_continuous` are false over
  a general `K`, and so is step 5's norm as a norm. The two files' headers
  have counterexamples over the field with two elements. So `op_norm` is the
  supremum of `0` and the ratios `nF (A v) / nE v` at `nE v > 0`, which is
  the least bound over any scalars. The block's unit-ball set is now
  `op_unit_set`, and `op_norm_lub` proves Axler's 6.43 under a new class,
  `IsAbsSurjective abs` (`Functional/Normed`; `R` and `C` are instances).
  `bounded_linear_of_continuous` takes the same class.
- `op_norm` takes no `abs`: write `op_norm nE nF A`, where a later hint has
  `op_norm abs nE nF A`.
- `op_norm_least` also takes `0 ≤ c`, since it is false for `c < 0` when `E`
  is trivial.
- `isboundedlinear_neg` is an instance. Added: `isboundedlinear_idmap`,
  `op_norm_is_lub`, `op_norm_unit`, `bound_of_scaled`.

(a3), step 7, landed 2026-11-06 in `Functional/BoundedLinearSpace` and
`BoundedLinearComplete`, with these departures. `L(E, F)` is normed and complete over every commutative ring with
an absolute value, and `IsAbsSurjective` is not needed. `BoundedLinear` takes
its scalars explicitly: `BoundedLinear K nE nF`, normed by `bl_norm nE nF`.
Added: `isbanachmodule_bl`, `bl_limit`, and `dist_le_of_lim`, now in
`Topology/ClosedLimit`. Section 23's hints
still state their shape against their own proposed block; read
`Functional/Normed`, `BoundedLinear`, `OperatorNorm` and this note first.

**Statements.** Axler, chapter 6:

- 6.33, p. 163: a norm on a vector space over `F` (`R` or `C`) is a map
  `‖·‖ : V → [0, ∞)` that is positive definite, homogeneous
  (`‖αf‖ = |α| ‖f‖`) and satisfies the triangle inequality; 6.36, p. 164:
  `d(f, g) = ‖f − g‖` is a metric.
- 6.37, p. 165: a Banach space is a complete normed space.
- 6.43, p. 167: the norm of a linear map is `sup {‖Tf‖ : ‖f‖ ≤ 1}`; the
  map is bounded when that is finite; `B(V, W)` is the set of bounded
  linear maps. 6.46, p. 168: the operator norm is a norm on `B(V, W)`.
- 6.47, p. 168: `B(V, W)` is a Banach space when `W` is.
- 6.48, p. 169: a linear map between normed spaces is continuous exactly
  when it is bounded.

**Route.**

1. The shape. Axler's norms are over `R` or `C`, and the Banach algebra
   and Gelfand rows below need complex scalars, since a real Banach
   algebra can have elements with empty spectrum. So the norm class is
   stated once over any scalars `K` carrying an absolute value
   `abs : K → R` (`IsAbsValue`), and the real normed spaces are the
   case `abs = Rabs`, through the notation `IsNormed V nrm`. A complex
   normed space is the case `abs = Cmod`. The norm is an explicit
   argument, as the distance of a metric and the inner product are,
   because one space carries many norms (row (b) compares two).
2. The metric `norm_dist nrm u v = nrm (u − v)` (Axler 6.36), and the
   small lemmas: `nrm 0 = 0`, `nrm (−v) = nrm v` (from
   `abs (−1) = 1`), the reverse triangle inequality.
3. Instances: `R` with `Rabs`; every inner product space with
   `inner_norm`, so section 12's Hilbert spaces, `R`ⁿ with `dot` and
   `L²` are normed, and `IsHilbert` gives `IsBanach`; `C` as a real
   normed space with `Cmod` and as a complex one over itself.
   `norm_dist (inner_norm ip)` is `inner_dist ip` by `idpath`.
4. Bounded linear maps: a linear map with a constant `c ≥ 0` such that
   `nF (A v) ≤ c · nE v` (`IsBoundedLinear`), and its agreement with
   `Topology/LinearFunctional`'s `IsBounded` for functionals on inner
   product spaces, as `hierarchy.md` asks for two shapes of one notion.
5. The operator norm is a supremum, so data with no choice:
   `Reals/Completeness`'s `completeness` applied to
   `{nF (A v) : nE v ≤ 1}`, bounded by `bounded_const` and inhabited at
   `v = 0`. Then `op_norm_le` and `op_norm_least` (Axler 6.43).
6. Continuity is boundedness (Axler 6.48), by the same steps as
   `LinearFunctional.continuous_of_bounded` and `bounded_of_continuous`
   with `nF` in place of `Rabs`.
7. `L(E, F)`: a record `BoundedLinear` of a map and its boundedness,
   with pointwise operations and `op_norm` as its norm (Axler 6.46),
   and its completeness when `F` is complete (Axler 6.47). The pointwise
   limits come from `CompleteMetric.lim_complete`, which returns the
   limit as data because limits are unique, so no choice enters.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Class IsAbsValue {K : Type} `{Plus K, Mult K, Zero K} (abs : K -> R) := {
  absval_nonneg : forall x : K, 0 ≤ abs x ;
  absval_zero : abs 0 = 0 ;
  absval_eq_zero : forall x : K, abs x = 0 -> x = 0 ;
  absval_mult : forall x y : K, abs (x * y) = abs x * abs y ;
  absval_triangle : forall x y : K, abs (x + y) ≤ abs x + abs y }.
Class IsNormedModule {K : Type} (V : Type) `{Plus K, Mult K, One K}
  `{Plus V, Zero V, Neg V, Scalar K V} (abs : K -> R) (nrm : V -> R) := {
  normed_module :: IsLeftModule K V ;
  normed_nonneg : forall v : V, 0 ≤ nrm v ;
  normed_zero : forall v : V, nrm v = 0 -> v = 0 ;
  normed_scalar : forall (c : K) (v : V), nrm (scalar c v) = abs c * nrm v ;
  normed_triangle : forall u v : V, nrm (u + v) ≤ nrm u + nrm v }.
Notation IsNormed V nrm := (IsNormedModule V Rabs nrm).
Definition norm_dist {V : Type} `{Plus V, Neg V} (nrm : V -> R) (u v : V) : R := nrm (u - v).

(* in a section over K, IsRing K, abs with IsAbsValue abs, and V with IsNormedModule V abs nrm *)
Lemma absval_neg_one : abs (- (1 : K)) = 1.
Lemma normed_norm_zero : nrm 0 = 0.
Lemma normed_neg (v : V) : nrm (- v) = nrm v.
Lemma normed_minus_sym (u v : V) : nrm (u - v) = nrm (v - u).
Lemma normed_triangle_inv (u v : V) : Rabs (nrm u - nrm v) ≤ nrm (u - v).
Global Instance ismetric_norm_dist : IsMetric (norm_dist nrm).

(* proposed shapes *)
Class IsBanachModule {K : Type} (V : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
  `{Plus V, Zero V, Neg V, Scalar K V} (abs : K -> R) `{!IsRing K} `{!IsAbsValue abs}
  (nrm : V -> R) := {
  banach_normed :: IsNormedModule V abs nrm ;
  banach_complete :: IsComplete (norm_dist nrm) }.
Notation IsBanach V nrm := (IsBanachModule V Rabs nrm).
Class IsBoundedLinear {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) (A : E -> F) := {
  bounded_hom :: IsModuleHom (R := K) A ;
  bounded_const : merely {c : R & prod (0 ≤ c) (forall v, nF (A v) ≤ c * nE v)} }.

Global Instance isabsvalue_Rabs : IsAbsValue Rabs.
Global Instance isabsvalue_Cmod : IsAbsValue Cmod.
Global Instance isnormed_Rabs : IsNormed R Rabs.
(* in a section over IsInnerProduct V ip *)
Global Instance isnormed_inner : IsNormed V (inner_norm ip).
Example norm_dist_inner (u v : V) : norm_dist (inner_norm ip) u v = inner_dist ip u v := idpath.
Global Instance isbanach_hilbert `{!IsHilbert V ip} : IsBanach V (inner_norm ip).
Lemma isbounded_iff (f : V -> R) `{!IsModuleHom (R := R) f}
  : IsBounded ip f <-> IsBoundedLinear (K := R) (inner_norm ip) Rabs f.
(* C, real and complex *)
Global Instance scalar_R_C : Scalar R C := fun r z => C_of_R r * z.
Global Instance isnormed_C : IsNormed C Cmod.
Global Instance isnormedmodule_C_self : IsNormedModule (K := C) C Cmod Cmod.
Global Instance isbanach_C `{Funext} : IsBanach C Cmod.

(* in a section over K, IsCommutativeRing K, IsAbsValue abs,
   IsNormedModule E abs nE, IsNormedModule F abs nF *)
Definition op_set (A : E -> F) : R -> HProp
  := fun r => Build_HProp (merely {v : E & prod (nE v ≤ 1) (r = nF (A v))}).
Lemma op_set_bound (A : E -> F) `{!IsBoundedLinear nE nF A} : bound (op_set A).
Lemma op_set_inhabited (A : E -> F) : merely {r : R & op_set A r}.
Definition op_norm (A : E -> F) `{!IsBoundedLinear nE nF A} : R
  := (completeness (op_set A) (op_set_bound A) (op_set_inhabited A)).1.
Lemma op_norm_nonneg (A : E -> F) `{!IsBoundedLinear nE nF A} : 0 ≤ op_norm A.
Lemma op_norm_le (A : E -> F) `{!IsBoundedLinear nE nF A} (v : E)
  : nF (A v) ≤ op_norm A * nE v.
Lemma op_norm_least (A : E -> F) `{!IsBoundedLinear nE nF A} (c : R)
  (h : forall v, nF (A v) ≤ c * nE v) : op_norm A ≤ c.
Global Instance isboundedlinear_plus (A B : E -> F) `{!IsBoundedLinear nE nF A}
  `{!IsBoundedLinear nE nF B} : IsBoundedLinear nE nF (fun v => A v + B v).
Global Instance isboundedlinear_zero : IsBoundedLinear (K := K) nE nF (fun _ => 0).
Global Instance isboundedlinear_scalar (c : K) (A : E -> F) `{!IsBoundedLinear nE nF A}
  : IsBoundedLinear nE nF (fun v => scalar c (A v)).
Global Instance isboundedlinear_compose {G : Type} `{Plus G, Zero G, Neg G, Scalar K G}
  (nG : G -> R) (A : E -> F) (B : F -> G) `{!IsBoundedLinear nE nF A}
  `{!IsBoundedLinear nF nG B} : IsBoundedLinear nE nG (fun v => B (A v)).
Lemma isboundedlinear_neg (A : E -> F) `{!IsBoundedLinear nE nF A}
  : IsBoundedLinear nE nF (fun v => - A v).
(* with Funext; local Open E := open_metric (norm_dist nE), the same for F *)
Theorem continuous_of_bounded_linear (A : E -> F) `{!IsBoundedLinear nE nF A}
  : IsContinuous A.
Theorem bounded_linear_of_continuous (A : E -> F) `{!IsModuleHom (R := K) A}
  (cA : IsContinuous A) : IsBoundedLinear nE nF A.
(* proposed shape *)
Record BoundedLinear := {
  bl_map :> E -> F ;
  bl_bounded :: IsBoundedLinear nE nF bl_map }.
Lemma path_bounded_linear (A B : BoundedLinear) (h : forall v, A v = B v) : A = B.
Global Instance plus_bl : Plus BoundedLinear
  := fun A B => Build_BoundedLinear (fun v => A v + B v) _.
Global Instance zero_bl : Zero BoundedLinear := Build_BoundedLinear (fun _ => 0) _.
Global Instance scalar_bl : Scalar K BoundedLinear
  := fun c A => Build_BoundedLinear (fun v => scalar c (A v)) _.
Global Instance neg_bl : Neg BoundedLinear
  := fun A => Build_BoundedLinear (fun v => - A v) (isboundedlinear_neg A).
Definition bl_norm (A : BoundedLinear) : R := op_norm A.
Global Instance isnormedmodule_bl : IsNormedModule BoundedLinear abs bl_norm.
Lemma bl_pointwise_cauchy (u : nat -> BoundedLinear) (c : IsCauchy (norm_dist bl_norm) u)
  (v : E) : IsCauchy (norm_dist nF) (fun n => u n v).
Theorem iscomplete_bl `{!IsComplete (norm_dist nF)} : IsComplete (norm_dist bl_norm).

(* after the section *)
Lemma op_norm_compose {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}
  {E F G : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
  `{Plus G, Zero G, Neg G, Scalar K G} (nE : E -> R) (nF : F -> R) (nG : G -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsNormedModule G abs nG}
  (A : E -> F) (B : F -> G) `{!IsBoundedLinear nE nF A} `{!IsBoundedLinear nF nG B}
  : op_norm abs nE nG (fun v => B (A v)) ≤ op_norm abs nF nG B * op_norm abs nE nF A.
```

**Already in Quince.**

- `Algebra/Module.IsLeftModule`, `Scalar`, `scalar_self` (`Scalar R R`
  as `mult`); `Algebra/ModuleHom.IsModuleHom`, `modulehom_zero`.
- `Topology/Metric.IsMetric`; `Topology/CompleteMetric.IsCauchy`,
  `IsComplete`, `lim_complete`, `iscomplete_R`.
- `Topology/InnerNorm`: `inner_norm`, `inner_norm_nonneg`,
  `inner_norm_zero_eq`, `inner_norm_scalar`, `inner_norm_triangle`,
  `inner_dist`; these are `isnormed_inner`'s fields. `Topology/Hilbert`:
  `IsHilbert`, `iscomplete_dot`, `ishilbert_dot`; `Measure/L2Hilbert`:
  `ishilbert_l2` (under `HasTrChoice 0 nat`).
- `Topology/LinearFunctional.IsBounded`, `continuous_of_bounded`,
  `bounded_of_continuous`, the model for step 6.
- `Analysis/ComplexModulus`: `Cmod_nonneg`, `Cmod_zero_eq`, `Cmod_mult`,
  `Cmod_triangle`, `Cmod_C_of_R`; `Reals/Abs` and `AbsTriangle`:
  `Rabs_pos`, `Rabs_R0`, `Rabs_eq_0`, `Rabs_mult`, `Rabs_triang`. These
  are the two `IsAbsValue` instances.
- `Reals/Completeness.completeness`, `is_lub`, `bound`.
- `Functional/Normed` and `NormedInstances` hold everything of (a1), and
  `Functional/BoundedLinear` and `OperatorNorm` everything of (a2), and
  `Functional/BoundedLinearSpace` and `BoundedLinearComplete` everything of
  (a3).

**Obstacles.**

- This is the definitive shape that section 23's hint asked for. It
  agrees with the shape section 23 proposed, which is its real case; the
  differences are these. (1) `IsNormed V nrm` is a notation for
  `IsNormedModule V Rabs nrm`, the class over any scalars with an
  absolute value, with the same field names. (2) `IsBanach V nrm` is a
  notation for `IsBanachModule V Rabs nrm` in the same way. (3)
  `IsBoundedLinear`, and row (b)'s `IsBoundedMultilinear`, take the
  scalars as an implicit `K`, inferred from the `Scalar` instances. The
  reason is that the Banach algebra and Gelfand rows need complex
  scalars, and a separate complex class later would be a second
  definition of a normed space, which `hierarchy.md` forbids. Section
  23's eight scratch files were compiled with their shape block replaced
  by this hint's declarations, unchanged otherwise, and all eight
  typecheck at `05b6a89`: in a context with only `Scalar R V`, instance
  search fills `K := R`.
- `normed_nonneg` follows from the other fields
  (`0 = nrm (v − v) ≤ 2 nrm v`); it stays a field because section 23's
  statements name it and Axler's norms take values in `[0, ∞)`.
- The names avoid `norm_zero`, which `LinearAlgebra/EuclideanNorm`
  declares for `R`ⁿ (as section 23 noted for `norm_nonneg` and
  `norm_triangle`).
- A context with both `Scalar R V` and `Scalar C V` (a complex space
  seen as a real one) makes `K` ambiguous in `IsBoundedLinear`; give
  `(K := C)` there.
- `Admitted` statements in a section take every section variable, so
  an instance stated after a section's `Context `{Funext}` cannot fire
  in a lemma without `Funext`. The scratch file met this with
  `isboundedlinear_compose`; state such instances before the `Funext`
  context, or prove them, so that the proof decides what they take.
- `Scalar R C` makes `C` a real vector space; `scalar_self` already
  gives `Scalar C C`. A file holding both must not let instance search
  choose the wrong one for a real statement.
- The layer: normed spaces live in `Functional/`, which imports
  `Topology/`, so `isnormed_inner` and `isbanach_hilbert` live there
  too, beside the classes. `C`'s instances also live in `Functional/`,
  as `imports-and-layers.md` says (`C` is a normed field there).

**Split.** (a1) the classes, steps 1–3, `ismetric_norm_dist` and the
instances; (a2) bounded linear maps, the operator norm, continuity and
`isbounded_iff`, steps 4–6; (a3) `BoundedLinear`, its norm and its
completeness, step 7. Each is one batch.

**Checked against.** Axler, pp. 163–169 (text); the statements
typechecked at `05b6a89`, and section 23's eight scratch files over them.

## Normed spaces (a1b)

**Statements.** Axler, *Measure, Integration & Real Analysis* (2020).
`ℓ¹` is defined in the last bullet of 6.32, p. 161. A Banach space is
6.37, p. 165. Axler gives no proofs here: 6.34's bullets end "as you
should verify", and a margin note on p. 165 leaves the verifications of
6.38 and 6.39 to the reader, so the route below is written here.

- F1. 6.34, first bullet, p. 163: for `n ∈ Z⁺`, `‖a‖₁ = |a₁| + ⋯ + |aₙ|`
  and `‖a‖∞ = max{|a₁|, …, |aₙ|}` are norms on `Fⁿ`. *Departures:* scalars
  are any `K` with an absolute value (`IsAbsValue`), and `n = 0` is
  allowed, where `fmax` of the empty family is 0.
- F2. 6.34, third bullet, p. 163: for a nonempty set `X`,
  `‖f‖ = sup{|f(x)| : x ∈ X}` is a norm on the bounded functions
  `b(X) ⊆ F^X`. *Departures:* the values lie in any normed `K`-module, and
  `X` may be empty. The supremum is taken over `{0}` together with the
  values (`cmap_sup_set`), which is Axler's supremum when `X` is nonempty.
- F3. 6.34, second bullet, p. 163: `‖a‖₁ = Σ_(k=1)^∞ |a_k|` is a norm on
  `ℓ¹`. *Departures:* any `K` with an absolute value, indices from 0.
- F4. 6.38, second bullet, p. 165: `ℓ¹` with `‖·‖₁` is a Banach space.
  *Departure:* over any `K` whose absolute value is complete; `R` is the
  test instance.
- F5. 6.34, fourth bullet, p. 163: `‖f‖ = ∫₀¹ |f|` is a norm on `C([0, 1])`.
  *Departure:* real-valued `f` only. `C([0, 1])` is Quince's `CMap` on the
  subspace `[0, 1]` of `R`.
- F6. 6.39, first bullet, p. 165: `C([0, 1])` with `∫₀¹ |f|` is not a
  Banach space. Real-valued, as in F5.
- F7. 6.39, second bullet, p. 165: `ℓ¹` with
  `‖a‖∞ = sup_(k∈Z⁺) |a_k|` is not a Banach space. Real scalars.
- 6.38's first bullet, `C([0, 1])` with the sup norm, is already
  `isbanach_c_interval`.

**Route.**

1. (x1) For `‖·‖₁`, sum the absolute value's triangle inequality and
   homogeneity over `sum_fin`. A zero sum of non-negative terms has every
   term zero. For `‖·‖∞` use `fmax_ge`, `fmax_le` and `fmax_eq_0`. L5 is
   `fmax_le` with `|aᵢ| ≤ ‖a‖₁`.
2. (x2) The bounded maps form a submodule: bounds add, and scale by
   `abs c`. The norm is the least upper bound from the axiom
   `completeness`, over `cmap_sup_set`, built as `ContinuousMaps` builds
   `sup_norm`. Its norm laws follow `sup_norm_triangle` and its
   neighbours. L14 and L15 show that both sups are the least upper bound
   of the same set, so they are equal. This agreement lemma is what
   `docs/standards/hierarchy.md` asks for when a second structure covers
   an existing one.
3. (x3) `ℓ¹` is closed under addition by `sum_cv_compare` against
   `Σ|a_k| + Σ|b_k|` (`infinite_sum_plus`). The norm is taken out of the
   truncation by L19 (`infinite_sum_unique`), and its laws hold in the
   limit of partial sums (`sum_range_le_lim` for the bounds).
4. (x3) Completeness without `growing_cv`, which needs `ExcludedMiddle`.
   A Cauchy sequence `uₘ` in `ℓ¹` is Cauchy in each coordinate, so it has
   a coordinate limit `a` in `K`. On any finite range,
   `Σ_(N ≤ k < N′) |a_k| ≤ Σ |a_k − u_(m,k)| + Σ_(k ≥ N) |u_(m,k)|`. The
   first sum is at most `ε` for large `m`, being a limit of the
   `‖u_(m′) − uₘ‖₁` bounds over a finite range. The second is a tail
   (`infinite_sum_tail`). So the partial sums of `|a_k|` are Cauchy, and
   `R_complete` sums them. The same estimate gives `‖a − uₘ‖₁ → 0`.
5. (x3) Each `|a_k| ≤ ‖a‖₁` (`sum_range_le_lim`), so `ℓ¹ ⊆ b(ℕ)` (L25).
   This needs `K` normed over itself (`IsNormedModule K abs abs`), as `R`
   and `C` are.
6. (x4) F7: let `a⁽ᵐ⁾_k = 1/(k+1)` for `k < m` and 0 otherwise. For
   `m ≤ m′`, `‖a⁽ᵐ⁾ − a⁽ᵐ′⁾‖∞ ≤ 1/(m+1)`, so the sequence is Cauchy. A
   sup-norm limit `a` would have `a_k = 1/(k+1)` for every `k`, because
   `|a_k − a⁽ᵐ⁾_k| ≤ ‖a − a⁽ᵐ⁾‖∞`. Then `a ∈ ℓ¹` contradicts
   `harmonic_series`. The goal is a negation, so the limit can be taken
   out of the truncation.
7. (x5) `c01_extend` composes `f` with `clamp 0 1` (`clamp_dist`), so it is
   continuous on `R`. `continuity_implies_RiemannInt` then gives L31.
   F5's laws follow from `RiemannInt_le`, `RiemannInt_plus`,
   `RiemannInt_scal` and `RiemannInt_P_indep`. Definiteness follows from
   `RiemannInt_nonneg_zero`.
8. (x5) F6: let `u_k(x) = clamp 0 1 ((k+1)(x − 1/2))`. For `j ≤ k`,
   `|u_k − u_j| ≤ 1` and it vanishes off `[1/2, 1/2 + 1/(j+1)]`, so
   `‖u_k − u_j‖ ≤ 1/(j+1)`. Suppose a continuous `f` had
   `‖u_k − f‖ → 0`. On `[0, 1/2]` every `u_k` is 0, so
   `∫₀^(1/2) |f| = 0`, and `f = 0` there (`RiemannInt_Chasles`,
   `RiemannInt_nonneg_zero`). On `[1/2 + δ, 1]`, `u_k = 1` once
   `k + 1 ≥ 1/δ`, so `f = 1` there. That contradicts continuity at `1/2`.

Tested by hand: for `a = (3, −4)` over `R`, `‖a‖₁ = 7`, `‖a‖∞ = 4 ≤ 7`.
In (x4), `a⁽¹⁾ = (1, 0, 0, …)` and `a⁽³⁾ = (1, 1/2, 1/3, 0, …)` are at
sup distance `1/2 = 1/(1+1)`. In (x5), for `1 ≤ j ≤ k`,
`∫₀¹ (u_k − u_j) = (1/2)(1/(j+1) − 1/(k+1))`, within the bound `1/(j+1)`.
The formula fails at `j = 0`, where `u₀ ≤ 1/2`. The bound still holds
there.

**Lemmas in build order.**

(x1), with a test that the empty sum is 0:

```coq
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Monoid Group Ring.
From Quince.Combinatorics Require Import ListSum FiniteTypes.
From Quince.Reals Require Import Axioms Derived Order Abs Dist MinMax Completeness Sum.
From Quince.Analysis Require Import Sequences Series FiniteMax Integral.
From Quince.Algebra Require Import Module ModuleHom Submodule FreeModule.
From Quince.Topology Require Import Space Metric CompleteMetric RealMetric Compact ContinuousMap
  CompactInterval CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps.

Local Open Scope hierarchy_scope.

Section FinNorms.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs} (n : nat).
```

L1. `‖a‖₁ = |a₁| + ⋯ + |aₙ|`.

```coq
Definition fvec_sum_norm (a : fvec (R := K) n) : R := sum_fin n (fun i => abs (a i)).
```

L2. `‖a‖∞ = max |aᵢ|`, 0 when `n = 0`.

```coq
Definition fvec_max_norm (a : fvec (R := K) n) : R := fmax (fun i : Fin n => abs (a i)).
```

L3, L4 (F1). Both are norms.

```coq
Global Instance isnormedmodule_fvec_sum : IsNormedModule (fvec (R := K) n) abs fvec_sum_norm.
Admitted.

Global Instance isnormedmodule_fvec_max : IsNormedModule (fvec (R := K) n) abs fvec_max_norm.
Admitted.
```

L5. `‖a‖∞ ≤ ‖a‖₁`.

```coq
Lemma fvec_max_le_sum (a : fvec (R := K) n) : fvec_max_norm a ≤ fvec_sum_norm a.
Admitted.
```

The empty sum, outside the section:

```coq
Example fvec_sum_norm_zero {K : Type} `{Plus K, Mult K, Zero K} (abs : K -> R)
  (a : fvec (R := K) 0) : fvec_sum_norm abs 0 a = 0 := idpath.
```

(x2):

```coq
Section BoundedMaps.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    (X : Type) {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R)
    `{!IsNormedModule F abs nF}.
```

L6–L8. Bounded maps, a submodule `b(X)` of `X → F`.

```coq
Definition is_bounded_map (f : X -> F) : Type := merely {c : R & forall x, nF (f x) ≤ c}.

Global Instance issubmodule_bounded_map : IsSubmodule (R := K) is_bounded_map.
Admitted.

Definition bounded_maps : Type := submodule_carrier is_bounded_map.
```

L9, L10. `‖f‖ = sup({0} ∪ {‖f x‖ : x ∈ X})`.

```coq
Lemma bounded_sup_set_bound (f : bounded_maps) : bound (cmap_sup_set nF f.1).
Admitted.

Definition bounded_sup_norm (f : bounded_maps) : R
  := (completeness (cmap_sup_set nF f.1) (bounded_sup_set_bound f)
        (tr (0; tr (inl idpath)))).1.
```

L11, L12. `‖f x‖ ≤ ‖f‖`, and `‖f‖` is the least non-negative bound.

```coq
Lemma bounded_sup_norm_ge (f : bounded_maps) (x : X) : nF (f.1 x) ≤ bounded_sup_norm f.
Admitted.

Lemma bounded_sup_norm_least (f : bounded_maps) (c : R) (hc : 0 ≤ c)
  (h : forall x, nF (f.1 x) ≤ c) : bounded_sup_norm f ≤ c.
Admitted.
```

L13 (F2). The sup norm is a norm on `b(X)`.

```coq
Global Instance isnormedmodule_bounded_maps
  : IsNormedModule bounded_maps abs bounded_sup_norm.
Admitted.
```

L14, L15. A continuous map on a compact metric space is bounded, and the
two sup norms agree.

```coq
Section SupAgree.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}.

  #[local] Instance open_X : Open X := open_metric dX.

  Context (cX : IsCompact (⊤ : X -> HProp)).

Lemma is_bounded_cmap (f : CMap dX nF) : is_bounded_map X nF f.
Admitted.

Theorem sup_norm_bounded (f : CMap dX nF)
  : sup_norm abs dX nF cX f = bounded_sup_norm abs X nF (f : X -> F; is_bounded_cmap f).
Admitted.
```

(x3):

```coq
Section Ell1.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.
```

L16–L18. `ℓ¹`, a submodule of the sequences.

```coq
Definition is_ell1 (a : nat -> K) : Type
  := merely {l : R & infinite_sum (fun k => abs (a k)) l}.

Global Instance issubmodule_ell1 : IsSubmodule (R := K) is_ell1.
Admitted.

Definition ell1 : Type := submodule_carrier is_ell1.
```

L19–L21. The sum is unique, so the norm is data. `‖a‖₁ = Σ |a_k|`.

```coq
Global Instance ishprop_abs_sum (a : nat -> K)
  : IsHProp {l : R & infinite_sum (fun k => abs (a k)) l}.
Admitted.

Definition ell1_norm (a : ell1) : R
  := (Trunc_rec (n := -1) idmap a.2 : {l : R & infinite_sum (fun k => abs (a.1 k)) l}).1.

Lemma ell1_norm_sum (a : ell1) : infinite_sum (fun k => abs (a.1 k)) (ell1_norm a).
Admitted.
```

L22 (F3). A norm.

```coq
Global Instance isnormedmodule_ell1 : IsNormedModule ell1 abs ell1_norm.
Admitted.
```

L23, L24 (F4). Complete when the scalars are.

```coq
Global Instance iscomplete_ell1 `{!IsComplete (norm_dist abs)}
  : IsComplete (norm_dist ell1_norm).
Admitted.

Global Instance isbanachmodule_ell1 `{!IsComplete (norm_dist abs)}
  : IsBanachModule ell1 abs ell1_norm.
Admitted.
```

L25–L27. `ℓ¹ ⊆ b(ℕ)`, and the sup norm on `ℓ¹`.

```coq
Context `{!IsNormedModule K abs abs}.

Lemma is_bounded_ell1 (a : ell1) : is_bounded_map nat abs a.1.
Admitted.

Definition ell1_sup_norm (a : ell1) : R
  := bounded_sup_norm abs nat abs (a.1; is_bounded_ell1 a).

Global Instance isnormedmodule_ell1_sup : IsNormedModule ell1 abs ell1_sup_norm.
Admitted.
```

The real instance, found by instance search, outside the section:

```coq
Example isbanach_ell1_R `{Funext} : IsBanach (ell1 Rabs) (ell1_norm Rabs) := _.
```

(x4) F7. `ℓ¹` with the sup norm is not complete.

```coq
Theorem not_complete_ell1_sup `{Funext} : ~ IsComplete (norm_dist (ell1_sup_norm Rabs)).
Admitted.
```

(x5):

```coq
Section IntNorm.

  Context `{Funext}.
```

L28–L30. `C([0, 1])`, and `f` extended to `R` as a constant off `[0, 1]`.
The name `clamp_unit` is taken (`Numbers/ApproxIVTUnit`), hence L29's
name.

```coq
Definition c01 : Type := CMap (sub_dist Rdist (closed_interval 0 1)) Rabs.

Lemma clamp_unit_interval (x : R) : closed_interval 0 1 (clamp 0 1 x).
Admitted.

Definition c01_extend (f : c01) (x : R) : R := f (clamp 0 1 x; clamp_unit_interval x).
```

L31, L32. `|f|` is integrable on `[0, 1]`, and `‖f‖ = ∫₀¹ |f|`.

```coq
Lemma integrable_c01 (f : c01) : Riemann_integrable (fun x => Rabs (c01_extend f x)) 0 1.
Admitted.

Definition int_norm (f : c01) : R
  := RiemannInt (fun x => Rabs (c01_extend f x)) 0 1 (integrable_c01 f).
```

L33 (F5). A norm.

```coq
Global Instance isnormed_int_norm : IsNormed c01 int_norm.
Admitted.
```

F6. Not complete.

```coq
Theorem not_complete_int_norm : ~ IsComplete (norm_dist int_norm).
Admitted.
```

**Already in Quince.**

- `Functional/Normed`: `IsAbsValue`, `IsNormedModule`, `IsNormed`
  (`IsNormedModule V Rabs nrm`), `norm_dist`, `ismetric_norm_dist`,
  `normed_minus_split`, `IsBanachModule`, `IsBanach`.
  `Functional/NormedInstances`: `isnormed_Rabs`, `isbanach_Rabs`,
  `isnormedmodule_C_self`, `isbanachmodule_C_self`.
- `Functional/ContinuousMaps`: `CMap dX nF`, `cmap_sup_set` (any
  `f : X → F`; the set contains 0), `cmap_sup_set_le`, `sup_norm abs dX nF cX`,
  `sup_norm_ge`, `sup_norm_least`. `Functional/ContinuousMapsComplete`:
  `isbanachmodule_cmap`, `compact_c_interval`, `isbanach_c_interval`
  (both under `ExcludedMiddle`), `cmap_pointwise_cauchy`.
- `Topology/CompleteMetric`: `IsCauchy`, `IsComplete` (merely a limit),
  `lim_complete`, `lim_unique`, `cauchy_of_lim`, `ishprop_lim`.
- `Analysis/Series`: `infinite_sum`, `infinite_sum_unique`,
  `infinite_sum_plus`. `Analysis/AbsoluteSeries`: `sum_cv_compare`,
  `sum_cv_abs`, `sum_range_le_lim`, `infinite_sum_tail`, `cv_cauchy`,
  `partial_sums_dist_le`. `Analysis/CauchyComplete`: `R_complete`.
  `Analysis/HarmonicSeries`: `harmonic_series` (`cv_infty` of the partial
  sums of `1/(k+1)`).
- `Analysis/FiniteMax`: `fmax`, `fmax_ge`, `fmax_le`, `fmax_eq_0`.
  `Combinatorics/ListSum`: `sum_fin`. `Reals/Completeness`: the axiom
  `completeness`.
- `Analysis/Integral`: `RiemannInt`, `Riemann_integrable`,
  `RiemannInt_P_indep`. `Analysis/IntegralContinuous`:
  `continuity_implies_RiemannInt` (`ExcludedMiddle`).
  `Analysis/IntegralPositive`: `RiemannInt_nonneg_zero`.
  `Analysis/IntegralLinear`: `RiemannInt_plus`, `RiemannInt_scal`,
  `RiemannInt_le`. `Analysis/IntegralAdditive`: `RiemannInt_Chasles`.
- `Reals/MinMax`: `clamp`, `clamp_lo`, `clamp_hi`, `clamp_dist`.
  `Topology/CompactInterval`: `closed_interval`.
  `Topology/CompactSubspace`: `sub_dist`. `Algebra/Module`:
  `plus_pointwise`, `isleftmodule_pointwise`.
- To avoid: `Analysis/MonotoneConvergence`'s `growing_cv`, which needs
  `ExcludedMiddle`.

Quince lacks all of the row except 6.38's first bullet.

**Obstacles.** (x5) is under `ExcludedMiddle`, through
`continuity_implies_RiemannInt`. (x1)–(x4) need no classical axiom; (x3)'s
completeness goes through `R_complete`, as step 4 says. Pitfalls:

- "Instance search: missing or wrong instances". The scratch files needed
  `Topology` `Compact` for `IsCompact`, `Reals` `Dist` for `Rdist`,
  `FilterConstructions` for `eventually`, and HoTT's `Spaces.Nat.Core`
  for `≤` on `nat`. `Algebra/Module`'s pointwise scalar did not take
  `(R := K)`, so the sections write the scalar instance by hand as
  `fun c f x => scalar c (f x)`.
- "Notations", section "Names that clash", for L29's name.

**Split.**

- (x1) `Fⁿ`: L1–L5, F1; 6.34, first bullet, p. 163.
- (x2) `b(X)`: L6–L15, F2; 6.34, third bullet, p. 163. Row (a2b) reuses it.
- (x3) `ℓ¹`: L16–L27, F3, F4; 6.32, p. 161, 6.34, second bullet, p. 163,
  and 6.38, second bullet, p. 165. L25–L27 need (x2).
- (x4) F7; 6.39, second bullet, p. 165. Needs (x2) and (x3).
- (x5) `C([0, 1])`: L28–L33, F5, F6; 6.34, fourth bullet, p. 163, and 6.39,
  first bullet, p. 165. Independent of the others.

**Faults in the source.** None found. Axler gives no proofs to check;
the statements were read on the rendered pages.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
pp. 161, 165 (page text), pp. 163, 165 (rendered pages). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Normed spaces (a1c)

Short hint. Axler, *Measure, Integration & Real Analysis* (2020), gives a
complete proof of 6.41 on p. 166. A session can follow it. 6.40, on the
same page, defines `Σ g_k` as the limit of the partial sums.

**Statement.** 6.41, p. 166: a normed vector space `V` is a Banach space
if and only if `Σ_(k=1)^∞ g_k` converges for every sequence `g_k` in `V`
with `Σ_(k=1)^∞ ‖g_k‖ < ∞`. *Departures:* scalars are any `K` with an
absolute value, indices start at 0, and `sum_range g n` is
`g 0 + ⋯ + g (n − 1)`.

**Gaps in the book's proof.**

- The reverse direction passes to a subsequence whose consecutive
  differences have summable norms. To get one, pick for each `j` an index
  past which the distances are below `2^(−j)`. `IsCauchy` gives each such
  index merely, so picking the whole sequence of indices needs
  `HasTrChoice 0 nat`. F2 assumes it. Make the indices increasing by
  taking running maxima plus `j`. Then `sum_cv_compare` gives the
  summable norms.
- The proof cites Exercise 14 of section 6A, p. 154: a Cauchy sequence
  with a convergent subsequence converges. Quince has no metric-space
  form of it. `Analysis/SubsequenceLimit`'s `Un_cv_of_subseq` is a
  different statement, on `R` and under `ExcludedMiddle`. L1 supplies the
  missing form, and needs only `m ≤ φ m`.
- The forward direction needs no choice. `lim_complete` turns
  `IsComplete`'s mere limit into one.
- Checked: in the forward direction, for `k > j ≥ n`, the book bounds
  `‖g_(j+1) + ⋯ + g_k‖` by the tail `Σ_(m=n)^∞ ‖g_m‖`. This holds because
  `j + 1 > n`. No fault.

**Starting declarations.** `Topology/CompleteMetric` (`IsCauchy`,
`IsComplete`, `lim_complete`, `cauchy_of_lim`, `lim_unique`),
`Topology/MetricLimit` (`is_lim_sequence_metric_iff`),
`Functional/Normed` (`norm_dist`, `normed_minus_split`),
`Hierarchy/RangeSum` (`sum_range`), `Analysis/Series` (`infinite_sum`),
`Analysis/AbsoluteSeries` (`sum_cv_compare`, `partial_sums_dist_le`).

**Typechecked statements.**

```coq
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets Monoid Group Ring RangeSum
  Projective.
From Quince.Reals Require Import Axioms Derived Order Abs Dist Completeness Sum.
From Quince.Analysis Require Import Sequences Series.
From Quince.Algebra Require Import Module ModuleHom Submodule.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit CompleteMetric.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear ContinuousMaps.

Local Open Scope hierarchy_scope.
```

L1. A Cauchy sequence with a convergent subsequence converges (Exercise
6A.14).

```coq
Lemma lim_of_cauchy_subseq {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (u : nat -> X) (c : IsCauchy d u) (phi : nat -> nat) (hphi : forall m, (m <= phi m)%nat)
  (x : X) (l : @is_lim _ _ (open_metric d) (fun m => u (phi m)) eventually x)
  : @is_lim _ _ (open_metric d) u eventually x.
Admitted.
```

```coq
Section AbsSeries.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar K V} (nrm : V -> R)
    `{!IsNormedModule V abs nrm}.

  #[local] Instance open_V : Open V := open_metric (norm_dist nrm).
```

L2. `‖g₀ + ⋯ + g_(n−1)‖ ≤ ‖g₀‖ + ⋯ + ‖g_(n−1)‖`.

```coq
Lemma normed_sum_range_le (g : nat -> V) (n : nat)
  : nrm (sum_range g n) ≤ sum_range (fun k => nrm (g k)) n.
Admitted.
```

F1, F2, F3. 6.41: the forward direction, the reverse direction, and the
equivalence.

```coq
Theorem abs_series_lim `{!IsComplete (norm_dist nrm)} (g : nat -> V) (l : R)
  (h : infinite_sum (fun k => nrm (g k)) l)
  : {s : V & is_lim (sum_range g) eventually s}.
Admitted.

Theorem complete_of_abs_series `{HasTrChoice 0 nat}
  (h : forall (g : nat -> V) (l : R), infinite_sum (fun k => nrm (g k)) l
       -> merely {s : V & is_lim (sum_range g) eventually s})
  : IsComplete (norm_dist nrm).
Admitted.

Corollary complete_iff_abs_series `{HasTrChoice 0 nat}
  : IsComplete (norm_dist nrm)
    <-> (forall (g : nat -> V) (l : R), infinite_sum (fun k => nrm (g k)) l
         -> merely {s : V & is_lim (sum_range g) eventually s}).
Admitted.
```

**Split.** One session: L1, L2, F1–F3; 6.40–6.41, p. 166, and Exercise
6A.14, p. 154.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
p. 166 (rendered pages), p. 154 (page text). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Normed spaces (a2b)

**Statements.** Axler, *Measure, Integration & Real Analysis* (2020),
Example 6.45, p. 168. Bounded linear maps are 6.43, p. 167. Let `V` be the
sequences `(a₁, a₂, …)` in `F` with `a_k = 0` for all but finitely many
`k`, normed by `‖a‖∞ = max_k |a_k|`. Define
`T(a₁, a₂, a₃, …) = (a₁, 2a₂, 3a₃, …)`.

- F1. `T` is linear.
- F2. `T` is not bounded.

*Departures:* real scalars (`Rabs`). Indices start at 0, so
`(T a)_k = (k+1) a_k`. `V` is a submodule of (a1b)'s `b(ℕ)`, normed by
its sup norm, which equals Axler's max on finitely supported sequences.
That equality is not stated and is not needed. Axler gives no proof
("as you should verify"), so the route below is written here.

**Route.**

1. `V` is the finitely supported members of `b(ℕ)` (L1–L5). Build it after
   (a1b)'s (x2), which supplies `bounded_maps` and `bounded_sup_norm`. If
   this row lands first, it defines them and (x2) reuses them.
2. `T` is well defined: if `a_k = 0` for `k ≥ N`, then
   `|(k+1) a_k| ≤ N ‖a‖`, and `T a` vanishes from `N` on (L6, L7). `T` is
   linear pointwise (L9).
3. The unit sequence `e_j` has norm 1, by `bounded_sup_norm_ge` at `j` and
   `bounded_sup_norm_least` at 1. `T e_j = (j+1) e_j`, and the paths in
   the truncated components are trivial (L10–L13).
4. F2: `IsBoundedLinear` gives merely `c ≥ 0` with `‖T v‖ ≤ c ‖v‖`. Take
   `j` with `c < INR j` from `archimedes`. Then
   `‖T e_j‖ = (j+1) ‖e_j‖ = j + 1 > c`, a contradiction. The goal is a
   negation, so the truncation can be eliminated.

Tested by hand: `e₂ = (0, 0, 1, 0, …)` has `T e₂ = (0, 0, 3, 0, …)`, so the
ratio `‖T e₂‖ / ‖e₂‖ = 3`, and it grows without bound in `j`. The
computation rule `c00_weight_at` is checked by `idpath` below.

**Lemmas in build order.** The (x2) block of (a1b) is restated in the
scratch file. Here it is used through `bounded_maps nat Rabs`:

```coq
Section Weight.

  Context `{Funext}.

  Local Notation bseq := (bounded_maps nat Rabs).
```

L1–L3. Finitely supported, a submodule, and `V` as a carrier.

```coq
Definition finitely_supported (f : bseq) : Type
  := merely {N : nat & forall k, (N <= k)%nat -> f.1 k = 0}.

Global Instance issubmodule_finitely_supported : IsSubmodule (R := R) finitely_supported.
Admitted.

Definition c00 : Type := submodule_carrier finitely_supported.
```

L4, L5. The sup norm of `b(ℕ)` on `V`.

```coq
Definition c00_norm (a : c00) : R := bounded_sup_norm Rabs nat Rabs a.1.

Global Instance isnormed_c00 : IsNormed c00 c00_norm.
Admitted.
```

L6–L8. `k ↦ (k+1) a_k` is bounded and finitely supported, and `T`, with
its computation rule.

```coq
Lemma weight_bounded (a : c00) : is_bounded_map nat Rabs (fun k => INR (S k) * a.1.1 k).
Admitted.

Lemma weight_supported (a : c00)
  : finitely_supported ((fun k => INR (S k) * a.1.1 k); weight_bounded a).
Admitted.

Definition c00_weight (a : c00) : c00
  := (((fun k => INR (S k) * a.1.1 k); weight_bounded a); weight_supported a).

Example c00_weight_at (a : c00) (k : nat) : (c00_weight a).1.1 k = INR (S k) * a.1.1 k
  := idpath.
```

L9 (F1). `T` is linear.

```coq
Global Instance ismodulehom_c00_weight : IsModuleHom (R := R) c00_weight.
Admitted.
```

L10–L13. `e_j`, its entries, `‖e_j‖ = 1`, and `T e_j = (j+1) e_j`.

```coq
Definition c00_unit (j : nat) : c00.
Admitted.

Lemma c00_unit_at (j k : nat) : (c00_unit j).1.1 k = if dec_paths j k then 1 else 0.
Admitted.

Lemma c00_norm_unit (j : nat) : c00_norm (c00_unit j) = 1.
Admitted.

Lemma c00_weight_unit (j : nat) : c00_weight (c00_unit j) = scalar (INR (S j)) (c00_unit j).
Admitted.
```

F2. `T` is not bounded.

```coq
Theorem c00_weight_unbounded : ~ IsBoundedLinear c00_norm c00_norm c00_weight.
Admitted.
```

**Already in Quince.** `Functional/BoundedLinear`: `IsBoundedLinear nE nF A`
(fields `bounded_hom` and `bounded_const`, the latter
`merely {c & prod (0 ≤ c) (forall v, nF (A v) ≤ c * nE v)}`).
`Functional/Normed`: `IsNormed`. `Reals/Axioms`: `INR`, `archimedes`. The
rest comes from (a1b)'s (x2), which is proposed. Quince lacks any
unbounded linear map.

**Obstacles.** Nothing classical. `c00_unit` decides `j = k` on `nat`.
Row (a2) is present.

**Split.** One session, after (a1b)'s (x2): L1–L13, F1, F2; 6.45,
p. 168, with 6.43, p. 167.

**Faults in the source.** None found.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
p. 168 (rendered pages), p. 167 (page text). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Normed spaces (b)

**Statements.**

- Wang, 1.2, pp. 2–3: a `k`-linear map `f` is continuous exactly when
  `|f(x₁, …, x_k)| ≤ C |x₁| ⋯ |x_k|` for some `C`; its norm is defined
  as for linear maps; `φ ↦ f_φ`, `f_φ(x₁, …, x_k) = φ(x₁)(x₂, …, x_k)`,
  is a bijective linear map `L(E₁, L(E₂, …, E_k; G)) → L(E₁, …, E_k; G)`,
  and its Exercise 4 says it preserves the norm. Wang's 1.1, p. 2,
  Exercise 1: `L(E, F)` is Banach when `F` is.
- Lebl, 8.2, p. 32, Exercise 8.2.12: for a finite-dimensional normed
  space with basis `x₁, …, x_n`, `c ↦ ‖Σ cⱼ xⱼ‖` is continuous on `R`ⁿ,
  and bounded above and below by positive numbers on the Euclidean unit
  sphere; part (d), with Proposition 8.2.4, p. 22: every linear map out
  of a finite-dimensional normed space is bounded.
- Lebl, p. 33, Exercise 8.2.13: `m ‖c‖ ≤ ‖Σ cⱼ xⱼ‖ ≤ M ‖c‖` with
  `m, M > 0`; any two norms on a finite-dimensional space are
  equivalent, and give the same open sets.
- The row's Dieudonné, chapter V ("Normed spaces"; the title from the
  table of contents only), was not read.

**Route.**

1. Bounded multilinear maps refine `Tensor/Multilinear.IsMultilinear`
   with a constant, as section 23's hint proposed, now over any `K`.
   Their norm is a supremum by `completeness`, as for `op_norm`, and
   `BoundedMultilinear k` is a normed space, complete when `F` is.
2. Currying takes the last argument, because `Tensor/MultilinearExpand`'s
   `fin_snoc vs x` puts `x` last and section 23's derivative towers use it:
   `ml_curry Q x vs = Q (fin_snoc vs x)`. Wang curries the first argument;
   the two differ by a permutation of the arguments, and the last is
   cheaper here.
3. The curried map is bounded linear into `BoundedMultilinear k` with
   the same norm (Wang's Exercise 4): `≤` from `ml_norm_le`, `≥` by
   taking the supremum in two stages. `ml_uncurry` inverts it.
4. A positive continuous function on a compact set has a positive lower
   bound, with no choice and no attained minimum: the open sets
   `{x | f x > 1/(n+1)}` cover the set, a finite subcover has a largest
   index, and its reciprocal is the bound. This replaces Lebl's
   extreme-value step, since Quince has no attained minimum on a compact
   set of `R`ⁿ.
5. All norms on `R`ⁿ are equivalent to the Euclidean norm: the upper
   bound `nrm v ≤ (Σ nrm eⱼ) · ‖v‖` by the triangle inequality and
   `|vⱼ| ≤ ‖v‖` (`Hilbert.coord_le_norm`); so `nrm` is continuous for the
   Euclidean metric; the unit sphere is compact by
   `EuclideanCompact.heine_borel_euclid`; step 4 gives the lower bound.
   Any two norms are then equivalent, and every norm on `R`ⁿ is complete
   because the Euclidean one is (`iscomplete_dot`).
6. A space with a basis `vs` (independent and spanning,
   `LinearAlgebra/VectorSpace`) is isomorphic to `R`ⁿ by
   `Algebra/FreeModuleRec.fvec_rec`;
   transporting the norm gives completeness and the boundedness of every
   linear map out of it (Lebl's Proposition 8.2.4 in general).

**Lemmas in build order.**

```coq
(* proposed shape; section 23's, over any K *)
Class IsBoundedMultilinear {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) {k : nat} (Q : (Fin k -> E) -> F) := {
  bml_multilinear :: IsMultilinear (R := K) (M := fun _ => E) Q ;
  bml_const : merely {c : R & prod (0 ≤ c)
    (forall vs, nF (Q vs) ≤ c * prod_fin k (fun i => nE (vs i)))} }.

(* in a section over K, IsCommutativeRing K, IsAbsValue abs,
   IsNormedModule E abs nE, IsNormedModule F abs nF *)
Definition ml_set {k : nat} (Q : (Fin k -> E) -> F) : R -> HProp
  := fun r => Build_HProp (merely {vs : Fin k -> E &
       prod (forall i, nE (vs i) ≤ 1) (r = nF (Q vs))}).
Lemma ml_set_bound {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q}
  : bound (ml_set Q).
Lemma ml_set_inhabited {k : nat} (Q : (Fin k -> E) -> F) : merely {r : R & ml_set Q r}.
Definition ml_norm {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q} : R
  := (completeness (ml_set Q) (ml_set_bound Q) (ml_set_inhabited Q)).1.
Lemma ml_norm_le {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q}
  (vs : Fin k -> E) : nF (Q vs) ≤ ml_norm Q * prod_fin k (fun i => nE (vs i)).
(* proposed shape *)
Record BoundedMultilinear (k : nat) := {
  bml_map :> (Fin k -> E) -> F ;
  bml_bounded :: IsBoundedMultilinear nE nF bml_map }.
Definition bml_norm {k : nat} (Q : BoundedMultilinear k) : R := ml_norm Q.
Global Instance isboundedmultilinear_plus {k : nat} (Q P : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} `{!IsBoundedMultilinear nE nF P}
  : IsBoundedMultilinear nE nF (fun vs => Q vs + P vs).
Global Instance isboundedmultilinear_scalar {k : nat} (c : K) (Q : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} : IsBoundedMultilinear nE nF (fun vs => scalar c (Q vs)).
Global Instance isboundedmultilinear_zero {k : nat}
  : IsBoundedMultilinear (K := K) (k := k) nE nF (fun _ => 0).
Lemma isboundedmultilinear_neg {k : nat} (Q : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} : IsBoundedMultilinear nE nF (fun vs => - Q vs).
(* plus_bml, zero_bml, neg_bml, scalar_bml as for BoundedLinear *)
Global Instance isnormedmodule_bml `{Funext} {k : nat}
  : IsNormedModule (BoundedMultilinear k) abs bml_norm.
Theorem iscomplete_bml `{Funext} {k : nat} `{!IsComplete (norm_dist nF)}
  : IsComplete (norm_dist (bml_norm (k := k))).

Definition ml_curry {k : nat} (Q : (Fin (S k) -> E) -> F) (x : E) : (Fin k -> E) -> F
  := fun vs => Q (fin_snoc vs x).
Global Instance isboundedmultilinear_curry {k : nat} (Q : (Fin (S k) -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} (x : E) : IsBoundedMultilinear nE nF (ml_curry Q x).
Definition bml_curry {k : nat} (Q : BoundedMultilinear (S k)) (x : E) : BoundedMultilinear k
  := Build_BoundedMultilinear k (ml_curry Q x) _.
Global Instance isboundedlinear_bml_curry {k : nat} (Q : BoundedMultilinear (S k))
  : IsBoundedLinear nE bml_norm (bml_curry Q).
Theorem op_norm_bml_curry {k : nat} (Q : BoundedMultilinear (S k))
  : op_norm abs nE bml_norm (bml_curry Q) = bml_norm Q.
Definition ml_uncurry {k : nat} (L : E -> BoundedMultilinear k) : (Fin (S k) -> E) -> F
  := fun vs => L (vs (inr tt)) (fun i => vs (inl i)).
Global Instance isboundedmultilinear_uncurry {k : nat}
  (L : E -> BoundedMultilinear k) `{!IsBoundedLinear nE bml_norm L}
  : IsBoundedMultilinear nE nF (ml_uncurry L).
Lemma ml_uncurry_curry {k : nat} (Q : BoundedMultilinear (S k)) (vs : Fin (S k) -> E)
  : ml_uncurry (bml_curry Q) vs = Q vs.
Lemma ml_curry_uncurry {k : nat} (L : E -> BoundedMultilinear k) `{!IsBoundedLinear nE bml_norm L}
  (x : E) (vs : Fin k -> E) : ml_curry (ml_uncurry L) x vs = L x vs.

(* finite-dimensional spaces, over R *)
Lemma compact_pos_lower `{Funext} {X : Type} `{Open X} (C : X -> HProp) (cC : IsCompact C)
  (f : X -> R) (cf : @IsContinuous X R _ open_R f) (hp : forall x, C x -> 0 < f x)
  : merely {m : R & prod (0 < m) (forall x, C x -> m ≤ f x)}.
(* in a section over Funext and n; local Open (fvec n) := open_metric (inner_dist dot) *)
Definition unit_sphere : fvec (R := R) n -> HProp
  := fun v => Build_HProp (inner_norm dot v = 1).
Lemma compact_unit_sphere `{ExcludedMiddle} : IsCompact unit_sphere.
(* and a norm nrm with IsNormed (fvec n) nrm *)
Lemma norm_le_euclid : merely {M : R & prod (0 ≤ M) (forall v, nrm v ≤ M * inner_norm dot v)}.
Lemma continuous_norm_euclid : @IsContinuous _ R _ open_R nrm.
Theorem norm_equiv_euclid `{ExcludedMiddle}
  : merely {m : R & {M : R & prod (prod (0 < m) (0 < M))
      (forall v, prod (m * inner_norm dot v ≤ nrm v) (nrm v ≤ M * inner_norm dot v))}}.
Theorem norm_equiv `{ExcludedMiddle} (nrm' : fvec (R := R) n -> R)
  `{!IsNormed (fvec (R := R) n) nrm'}
  : merely {m : R & {M : R & prod (prod (0 < m) (0 < M))
      (forall v, prod (m * nrm v ≤ nrm' v) (nrm' v ≤ M * nrm v))}}.
Theorem iscomplete_fvec_norm `{ExcludedMiddle} : IsComplete (norm_dist nrm).
(* in a section over Funext, ExcludedMiddle, IsNormed V nV, IsNormed W nW, and a basis
   vs : Fin n -> V with li : lin_indep (R := R) vs, sp : forall v, span (R := R) vs v *)
Theorem iscomplete_finite_dim : IsComplete (norm_dist nV).
Theorem isboundedlinear_finite_dim (A : V -> W) `{!IsModuleHom (R := R) A}
  : IsBoundedLinear nV nW A.
```

**Already in Quince.**

- `Tensor/Multilinear`: `IsMultilinear`, `multilinear_zero`, over `Hierarchy/Update`'s `update`;
  `Hierarchy/FinSnoc`: `fin_snoc`, `fin_snoc_eta`;
  `LinearAlgebra/PermSum.prod_fin`.
- `Topology/EuclideanCompact.heine_borel_euclid` (under `Funext` and
  `ExcludedMiddle`) and `inner_dist_le_sup`; `Topology/Compact.IsCompact`;
  `Topology/RealContinuous.open_lt` and `continuous_real_*`, for step 4.
- `Topology/Hilbert.coord_le_norm`, `iscomplete_dot`, `ishilbert_dot`.
- `LinearAlgebra/VectorSpace`: `span`, `lin_indep`, `span_fbasis`,
  `lin_indep_fbasis`; `Algebra/FreeModuleRec.fvec_rec`.
- `Analysis/FrechetDerivative` and `VectorBounds` hold the `R`ⁿ bound
  `|L h|² ≤ K |h|²` for matrices; `isboundedlinear_finite_dim` is its
  general form.

**Obstacles.**

- The row names section 12's compact metric spaces row (absent) as a
  prerequisite. The route uses only Heine–Borel for `R`ⁿ, which is
  present (`Topology/EuclideanCompact`), and the lower bound of step 4,
  which is a lemma of this node; the compact metric spaces row is not
  needed, and the corrected row says so.
- `heine_borel_euclid` takes `ExcludedMiddle`, so norm equivalence does
  too; Bishop's school proves it constructively, but that route is not
  read here.
- `fin_snoc` (Hierarchy/FinSnoc) takes no `Funext`; its eta law
  `fin_snoc_eta` does.
- The dependency on section 16 is `IsMultilinear` over a constant family
  of modules `M := fun _ => E`; Wang's spaces may differ (`E₁, …, E_k`),
  which section 23 does not need. State the general family only if a
  later row needs it.

**Split.** (b1) bounded multilinear maps, their norm and completeness;
(b2) currying and its isometry; (b3) step 4, norm equivalence on `R`ⁿ and
completeness; (b4) spaces with a basis. (b1) and (b2) are section 23's
prerequisite for its higher derivatives; (b3) and (b4) are one batch.

**Checked against.** Wang, pp. 2–3 (text); Lebl, version 6.3, pp. 22
and 32–33 (text, and p. 33 rendered); step 4 is this hint's suggestion;
Dieudonné not read; the statements typechecked at `05b6a89`.

**Landed (b1), 2026-11-20.** `Functional/BoundedMultilinear`,
`BoundedMultilinearSpace`, `BoundedMultilinearComplete`. Departures from
the proposal above:

- `ml_set` is not the unit ball: it is `0` and the ratios
  `nF (Q vs) / ml_prod nE vs` at a positive product, as `op_set` is, since
  the unit-ball supremum is not the least bound over any `K` (OperatorNorm's
  header). `ml_prod nE vs` is `prod_fin k (fun i => nE (vs i))`.
- `ml_norm_le` at a product `0` uses the defining bound `c * 0`, so no
  argument is shown to be `0` and no zero-product lemma is needed.
- Multilinearity of a sum: the goal is a β-redex
  `(fun vs => Q vs + P vs) (update vs i _)`, where `rewrite
  multilinear_plus` finds no subterm (pitfalls, `tactics-rewriting.md`);
  `ap011 plus` of the two laws works. For limits, `rewrite` with the law
  fully applied and its type ascribed works.
- Argument orders: `bml_le abs nE nF k Q vs`, but
  `bml_norm_nonneg nE nF k Q` and `bml_norm_least nE nF k Q` (no `abs`);
  `BoundedLinearComplete.norm_dist_zero abs nF x`.
- On `Fin 1`, `isboundedmultilinear_fin_one` reads a bounded linear map
  as a bounded multilinear one; `ml_prod nE vs` is `1 * nE (vs (inr tt))`
  by `change`.

**Landed (b2), 2026-11-20.** `Functional/BoundedMultilinearCurry`, as
proposed above, with the multilinearity from `Tensor/MultilinearExpand`
(`ismultilinear_fin_snoc_init`, `ismodulehom_fin_snoc_last`,
`ismultilinear_of_fin_snoc`); `ml_prod nE (fin_snoc vs x)` is
`ml_prod nE vs * nE x` by `change`. Bundled: `bml_curry_bl` into
`BoundedLinear K nE (bml_norm nE nF)`, `equiv_bml_curry`,
`ismodulehom_bml_curry_bl`, `bl_norm_bml_curry`. In
`path_bounded_linear abs nE nF A B h`, give `A` and `B`: with `_` the
coercion `bl_map ?A x` does not unify.

**Landed (b3a), 2026-11-20.** `Functional/NormEquivRn`. Departures from
the route above: step 4 is not needed, since
`Topology/CompactMin.compact_attains_min` gives an attained minimum on a
compact set of a metric space (under `ExcludedMiddle`); the unit sphere
`euclid_sphere` is compact by `heine_borel_euclid`, its closedness by
`open_metric_iff` and the reverse triangle inequality. An empty sphere
(`n = 0`) is handled by `LEM` on its inhabitation, not by cases on `n`.
The upper constant is `Σⱼ nrm eⱼ + 1`, so that it is positive. The map
row was split: (b3b), step 6 (spaces with a basis), is left.
Pitfall: `cbn in hk |- *` on a goal `preimage u (ball (norm_dist nrm) x e) k`
ran until the build was killed; `change` to the unfolded inequality works.

**Landed (b3b), 2026-11-20.** `Functional/NormFinBasis`. Departures from
step 6: the basis is not turned into an equivalence with `R`ⁿ. The norm
is pulled back along `fvec_rec` (`basis_norm`, a norm by independence),
and the coordinates `basis_coord` are taken out of `span`'s mere
existence, since independence makes them unique and `E` is a set. The
proofs pass the instance `isnormed_basis_norm hi` by name: it takes the
independence hypothesis, so instance search cannot find it. Writing
`normed_nonneg _` for the pulled-back norm made unification run until
the build was killed; give `(nrm := nE)` and the vector.

## Hahn–Banach (a)

**Statements.**

- Axler, 6.63 (Extension Lemma), p. 178: on a real normed space, a
  bounded functional `ψ` on a subspace `U` extends to `U + Rh`, for
  `h ∉ U`, with the same norm. The value `c` at `h` must lie between
  `sup_f (−‖ψ‖ ‖f + h‖ − ψ f)` and `inf_f (‖ψ‖ ‖f + h‖ − ψ f)`, which
  6.66 shows to be ordered.
- Axler, 6.69 (Hahn–Banach), p. 179: a bounded functional on a subspace
  of a normed space extends to the whole space with the same norm. The
  proof uses Zorn's lemma for `F = R`, and the real part for `F = C`.
- nLab, "Hahn-Banach theorem", foundational issues: for separable
  spaces, with a continuous bound, the theorem holds constructively from
  dependent choice; the full theorem follows from the ultrafilter
  theorem.
- Bishop and Bridges, chapter 7, the row's constructive source, was not
  read.

**Route.** Under `ExcludedMiddle` the separable case needs no choice at
all; this route is this hint's, assembled from Axler's lemma.

1. Represent a functional on a subspace `U` as a total map that is
   linear on `U` and dominated there by `c · nrm` (`linear_on`,
   `dominated_on`), so extensions compare as maps on `V`.
2. One step (Axler 6.63): take the value at `h` to be the supremum of
   Axler's lower bounds, which `completeness` returns as data. Decide
   whether `h ∈ U` by `ExcludedMiddle`; if not, the decomposition
   `u + a h` is unique, so `a` is data too.
3. Along a dense sequence `s` (the separability witness, untruncated
   because the goal is a proposition): extend from `U` to
   `U + span(s₀, …, s_{n−1})` by recursion on `n`. Each step is
   determined, so the sequence of extensions is a definition, not a
   choice; later extensions agree with earlier ones.
4. The union `W` of these subspaces is dense, and the extension is
   `c`-Lipschitz on it. Extend to `V` by the McShane formula
   `Φ v = sup_{w ∈ W} (φ w − c ‖w − v‖)`, again a supremum, so no
   approximating sequence is chosen. `Φ` agrees with `φ` on `W`, is
   `c`-Lipschitz, and is linear because it is linear on a dense set
   and continuous.
5. The theorem: `Φ` extends `ψ` and `|Φ v| ≤ c ‖v‖`.

**Lemmas in build order.**

```coq
(* proposed shape *)
Definition IsSeparable {X : Type} (d : X -> X -> R) : Type
  := merely {s : nat -> X & forall (x : X) (e : R), 0 < e -> merely {n : nat & d x (s n) < e}}.

(* in a section over Funext, IsNormed V nrm, c with 0 ≤ c *)
Definition linear_on (U : V -> HProp) (phi : V -> R) : Type
  := forall (a b : R) (u v : V), U u -> U v
     -> phi (scalar a u + scalar b v) = a * phi u + b * phi v.
Definition dominated_on (U : V -> HProp) (phi : V -> R) : Type
  := forall u, U u -> Rabs (phi u) ≤ c * nrm u.
Definition add_line (U : V -> HProp) (h : V) : V -> HProp
  := fun v => Build_HProp (merely {u : V & {a : R & prod (U u) (v = u + scalar a h)}}).
Lemma issubmodule_add_line (U : V -> HProp) `{!IsSubmodule (R := R) U} (h : V)
  : IsSubmodule (R := R) (add_line U h).
Lemma add_line_incl (U : V -> HProp) (h u : V) (hu : U u) : add_line U h u.
Lemma extension_constant (U : V -> HProp) `{!IsSubmodule (R := R) U} (phi : V -> R)
  (lp : linear_on U phi) (dp : dominated_on U phi) (h : V)
  : {a : R & forall u, U u -> Rabs (phi u + a) ≤ c * nrm (u + h)}.
Definition extend_line `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (h : V)
  : {phi' : V -> R & prod (prod (linear_on (add_line U h) phi') (dominated_on (add_line U h) phi'))
      (forall u, U u -> phi' u = phi u)}.
Fixpoint span_seq (U : V -> HProp) (s : nat -> V) (n : nat) : V -> HProp
  := match n with
     | O => U
     | S m => add_line (span_seq U s m) (s m)
     end.
Global Instance issubmodule_span_seq (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (s : nat -> V) (n : nat) : IsSubmodule (R := R) (span_seq U s n).
Definition extend_seq `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (s : nat -> V) (n : nat)
  : {phi' : V -> R & prod (prod (linear_on (span_seq U s n) phi')
      (dominated_on (span_seq U s n) phi')) (forall u, U u -> phi' u = phi u)}.
Lemma extend_seq_agree `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (s : nat -> V)
  (m n : nat) (hmn : (m <= n)%nat) (v : V) (hv : span_seq U s m v)
  : (extend_seq U phi lp dp s n).1 v = (extend_seq U phi lp dp s m).1 v.
Definition mcshane_set (W : V -> HProp) (phi : V -> R) (v : V) : R -> HProp
  := fun r => Build_HProp (merely {u : V & prod (W u) (r = phi u - c * nrm (u - v))}).
Lemma mcshane_bound (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v : V) : bound (mcshane_set W phi v).
Lemma mcshane_inhabited (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R) (v : V)
  : merely {r : R & mcshane_set W phi v r}.
Definition mcshane (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v : V) : R
  := (completeness (mcshane_set W phi v) (mcshane_bound W phi lp dp v)
        (mcshane_inhabited W phi v)).1.
Lemma mcshane_on (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (w : V) (hw : W w)
  : mcshane W phi lp dp w = phi w.
Lemma mcshane_lipschitz (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v w : V)
  : Rabs (mcshane W phi lp dp v - mcshane W phi lp dp w) ≤ c * nrm (v - w).
Theorem mcshane_linear (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi)
  (dW : forall (v : V) (e : R), 0 < e -> merely {w : V & prod (W w) (nrm (v - w) < e)})
  : IsModuleHom (R := R) (mcshane W phi lp dp).
Theorem hahn_banach_separable `{ExcludedMiddle} (sep : IsSeparable (norm_dist nrm))
  (U : V -> HProp) `{!IsSubmodule (R := R) U} (psi : submodule_carrier U -> R)
  `{!IsModuleHom (R := R) psi} (hb : forall u : submodule_carrier U, Rabs (psi u) ≤ c * nrm u.1)
  : merely {phi : V -> R & prod (prod (IsModuleHom (R := R) phi)
      (forall u : submodule_carrier U, phi u.1 = psi u)) (forall v, Rabs (phi v) ≤ c * nrm v)}.
```

**Already in Quince.**

- `Algebra/Submodule`: `IsSubmodule`, `submodule_carrier` with its module
  instances, `issubmodule_criterion`, `issubmodule_sum`.
- `Reals/Completeness.completeness`, for steps 2 and 4.
- `Topology/LinearFunctional.kernel_hprop` and `closed_kernel`;
  `Topology/Riesz.riesz` is the Hilbert-space case of the theorem, with
  `ExcludedMiddle` and `HasTrChoice 0 nat`.
- No separability notion exists (`grep` for `separable`).

**Obstacles.**

- The row says "with dependent choice". The route above takes
  `ExcludedMiddle` and no choice principle: every step picks a supremum
  or recurses deterministically. Dependent choice is what Bishop and
  Bridges need without excluded middle (from memory; the nLab page says
  the constructive proof uses dependent choice). The node's scope needs
  no change, but its hypothesis can be weaker than the row says; the
  planning session should state the theorem without `HasDependentChoice`
  if the route holds, and reword the node's name to match; the
  corrected row leaves the name alone.
- The bound is `c · nrm`, not the norm of `ψ`: stating it for any `c`
  avoids the operator norm on a subspace, and `op_norm_least` turns it
  into norm preservation.
- Step 2 builds a map defined by cases on `ExcludedMiddle`; such a map
  does not compute, so state its properties by lemmas, never by
  `idpath`.

**Split.** (a1) steps 1–2, one-step extension; (a2) steps 3–5. One
batch each.

**Landed (a1), 2026-11-20.** `Functional/HahnBanachStep`. Departures
from the proposed shapes:

- Subspaces are `U : V -> Type` with `IsSubmodule`, which already makes
  each `U v` a proposition, not `V -> HProp`.
- Every declaration of the step takes `0 ≤ c` (`hc`): without it, at
  `U = 0` no value at `h` exists.
- `extend_line` is the map `V -> R` (the value off `U + Rh` is `0`);
  `extend_line_linear`, `extend_line_dominated` and `extend_line_on`
  are its properties, and `extension_lemma` packages the three in the
  hint's sigma shape. Each takes the arguments
  `nrm c hc U phi lp dp h` in that order.
- The coordinates of `u + a h` come from `add_line_coord`, through
  `add_line_unique` (the coefficient of `h` is unique when `h ∉ U`).
- `Rabs`, and so `dominated_on`, need `ExcludedMiddle` and
  `Univalence`; the instance `IsAbsValue Rabs` is in
  `Functional/NormedInstances`.

For (a2), `extend_seq` recurses with `extend_line`, whose
`extend_line_on` gives `extend_seq_agree`.

**Landed (a2), 2026-11-20.** `Functional/McShane` (step 4) and
`Functional/HahnBanachSeparable` (steps 3 and 5). Departures from the
proposed shapes:

- No `IsSeparable`: the theorem takes `merely {s : nat -> V &
  IsDenseSeq (norm_dist nrm) s}`, with `Topology/Dense.IsDenseSeq`.
- `extend_seq_data` is the recursion, carrying linearity and the bound
  that the next `extend_line` consumes; `extend_seq` is its map.
  `extend_seq_agree` is stated as `extend_seq (k + m) v = extend_seq m
  v` for `v` in `span_seq U s m`, and `extend_seq_agree2` compares any
  two indices.
- The union `span_union U s` gets its own functional `extend_union`:
  the common value is a proposition (`ishprop_union_value`), so it is
  read off the mere index, and `LEM` gives `0` off the union.
- `mcshane` takes `0 ≤ c`; `mcshane_le` and `mcshane_ge` are the
  supremum's two properties, `mcshane_linear` takes the density
  hypothesis and proves `Φ (a v + b v') = a Φ v + b Φ v'` by
  `eq_zero_of_abs_le_mult`, and `mcshane_modulehom` is `IsModuleHom`.
- `hahn_banach_map s` is the extension along a given dense sequence,
  `hahn_banach_seq` its three properties, untruncated, and
  `hahn_banach_separable` the truncated theorem. The functional on `U`
  stays a total map linear and dominated on `U`, as in (a1); no form
  over `submodule_carrier U` was added.

**Checked against.** Axler, pp. 178–179 (text); nLab "Hahn-Banach
theorem" (source); the choice-free route is this hint's suggestion;
Bishop and Bridges not read; the statements typechecked at `05b6a89`.

## Hahn–Banach (b)

**Statements.** The extension theorem of Hahn–Banach (a), Axler 6.69,
for any real normed space, under section 12's prime filter class. The
row's Luxemburg (1962) and Pincus (1974) were not read; that the theorem
follows from the Boolean prime ideal theorem and is strictly weaker is
from the row and from memory.

**Route.** This route is from memory of the ultrafilter proof, adapted
so that the limit is a supremum.

1. For a finite list `l` of vectors, extend `ψ` to `U + span l` by
   finitely many steps of (a)'s `extend_line`; no choice.
2. Let `E_l` be the set of maps `V → R` that are linear and dominated on
   `U + span l` and extend `ψ`. Each is inhabited, and a finite meet
   `E_{l₁} ⊓ ⋯ ⊓ E_{l_k}` contains `E_{l₁ ++ ⋯ ++ l_k}`, so no finite
   meet is `⊥`.
3. Section 12's `HasPrimeFilters` on the subsets of `V → R` gives a
   lattice homomorphism `h` into `Bool` sending every `E_l` to `true`:
   an ultrafilter on the candidate maps.
4. The limit along `h` at `v` is `sup {t | h {φ | t ≤ φ v} = true}`,
   data by `completeness` (bounded by `c ‖v‖`, since `E_[v]` forces
   `|φ v| ≤ c ‖v‖`). For every `ε > 0`, the set of maps within `ε` of
   it is sent to `true`.
5. Linearity, the bound and the extension pass to the limit, because
   each is a condition at finitely many vectors that holds on some
   `E_l`, and `h` preserves finite meets.

**Lemmas in build order.**

```coq
(* section 12's proposed shapes (the Stone hint), reused unchanged *)
Class IsBoundedLatticeHom {A B : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} (f : A -> B) := {
  hom_meet : forall x y, f (x ⊓ y) = f x ⊓ f y ;
  hom_join : forall x y, f (x ⊔ y) = f x ⊔ f y ;
  hom_top : f ⊤ = ⊤ ;
  hom_bot : f ⊥ = ⊥ }.
Fixpoint list_meet {B I : Type} `{Meet B, Top B} (c : I -> B) (l : list I) : B
  := match l with
     | nil => ⊤
     | i :: l => c i ⊓ list_meet c l
     end.
Class HasPrimeFilters (B : Type) `{Meet B, Join B, Top B, Bot B} :=
  prime_filter_above : forall (I : Type) (c : I -> B), (forall l : list I, list_meet c l <> ⊥)
    -> merely {h : B -> Bool & (IsBoundedLatticeHom h * forall i, h (c i) = true)%type}.
Global Instance isbooleanalgebra_subset `{ExcludedMiddle} `{Univalence} (X : Type)
  : IsBooleanAlgebra (X -> HProp).

(* in a section over Univalence, ExcludedMiddle, IsNormed V nrm, c, U a submodule,
   psi : submodule_carrier U -> R linear with |psi u| ≤ c * nrm u.1 *)
Fixpoint span_list (l : list V) : V -> HProp
  := match l with
     | nil => U
     | h :: l => add_line (span_list l) h
     end.
Definition extension_set (l : list V) : (V -> R) -> HProp
  := fun phi => Build_HProp (merely (prod (prod (linear_on (span_list l) phi)
       (dominated_on nrm c (span_list l) phi)) (forall u : submodule_carrier U, phi u.1 = psi u))).
Lemma extension_set_inhabited (l : list V) : merely {phi : V -> R & extension_set l phi}.
Lemma extension_set_meet (ls : list (list V)) : list_meet extension_set ls <> ⊥.
(* with HasPrimeFilters ((V -> R) -> HProp) *)
Definition ultra_set (h : ((V -> R) -> HProp) -> Bool) (v : V) : R -> HProp
  := fun t => Build_HProp (h (fun phi => Build_HProp (t ≤ phi v)) = true).
Lemma ultra_set_bound (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : bound (ultra_set h v).
Lemma ultra_set_inhabited (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : merely {t : R & ultra_set h v t}.
Definition ultra_limit (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : R
  := (completeness (ultra_set h v) (ultra_set_bound h hE v) (ultra_set_inhabited h hE v)).1.
Lemma ultra_limit_near (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) (e : R) (he : 0 < e)
  : h (fun phi => Build_HProp (Rabs (phi v - ultra_limit h hE v) < e)) = true.
Theorem hahn_banach_prime
  : merely {phi : V -> R & prod (prod (IsModuleHom (R := R) phi)
      (forall u : submodule_carrier U, phi u.1 = psi u)) (forall v, Rabs (phi v) ≤ c * nrm v)}.
```

**Already in Quince.**

- `Hierarchy/Subsets`: `meet_subset`, `join_subset`, `top_subset`,
  `bot_subset`, the operations `HasPrimeFilters` needs on
  `(V → R) → HProp`; `Hierarchy/BooleanAlgebra` for `compl`.
- Everything of Hahn–Banach (a) except the separability steps.

**Obstacles.**

- `HasPrimeFilters` and `isbooleanalgebra_subset` are section 12's
  proposed shapes (Stone's representation theorem, parts (a) and (c));
  this node waits for that class, so the corrected row names it as a
  prerequisite. Section 12's hint already asks that the class be defined
  once where both rows can import it.
- The family is indexed by `list V`, an index type the class quantifies
  over; section 12's former hint (`git show
  298414b:docs/hints/12-topology.md`) asked to check such
  instantiations, and this is one.
- `Univalence` enters through `isbooleanalgebra_subset`; step 5 needs
  only `h`'s preservation of meets and complements.
- The complex case (Axler 6.69, second half) applies this to the real
  part `Re ψ` and sets `φ f = Re-ext f − i · Re-ext (i f)`. The Banach
  algebra row needs it, to separate points of a complex Banach space.

**Split.** (b1) steps 1–2; (b2) steps 3–5; (b3) the complex case. One
batch each, after section 12's prime filter class.

**Landed (b1), 2026-11-20.** `Functional/HahnBanachFinite`. Departures
from the proposed shapes:

- As in (a1) and (a2), the functional on `U` is `phi : V -> R` with
  `linear_on U phi` and `dominated_on nrm c U phi`, not `psi` on
  `submodule_carrier U`; `extension_set l` asks agreement on `U`
  (`forall u, U u -> phi' u = phi u`). `span_list` takes `U` and
  returns `V -> Type`, a submodule by `issubmodule_span_list`.
- `extend_list_data` recurses like (a2)'s `extend_seq_data`;
  `extension_set_inhabited` is untruncated, its witness `extend_list`.
- `extension_set_meet` puts `extend_list (fold_right app nil ls)` in
  the meet, through `list_meet_extension_set` and
  `extension_set_restrict`.

For (b2), `prime_filter_above` takes `extension_set` and
`extension_set_meet` as they stand. The `(V -> R) -> HProp`
operations are `Hierarchy/Subsets`' instances.

**Landed (b2), 2026-11-20.** `Functional/HahnBanachPrime`. The row
was split again: (b2) the real case, (b3) the complex case. Departures
from the proposed shapes:

- `ultra_set` and `ultra_limit` take `h` and `hE` as above, with no
  `psi` on `submodule_carrier U` (as in (b1)); the instance argument
  `IsBoundedLatticeHom h` is a section variable.
- Step 5 does not use complements of the Boolean algebra, so
  `isbooleanalgebra_subset` was not needed (it was not searched for).
  The large sets' laws are `ultra_mono`, `ultra_meet`, `ultra_prop` (a
  constant set `{_ | P}` large gives `P`) and `ultra_cases` (a set or
  its `complement` is large), from the homomorphism's laws and
  excluded middle.
- Linearity is `ultra_limit_linear`, through McShane's
  `eq_zero_of_abs_le_mult`, which carries a spurious `c` and `0 ≤ c`.
- `hc : 0 ≤ c` is kept out of the section of `ultra_limit`: `linarith`
  uses every hypothesis in context, so with `hc` there it entered
  `ultra_set_bound` and made `ultra_limit` depend on it.

For (b3): a complex normed space, `IsNormedModule (K := C) V Cmod nrm`
(`Functional/NormedInstances` has the instance for `C` itself), has to
be read as a real one (scalars through `R → C`) before
`hahn_banach_prime` applies to `Re ∘ ψ`; then `φ f = Φ f − i Φ (i f)`
is complex linear, and `|φ f| ≤ c ‖f‖` needs a unit `w` with
`w φ f = |φ f|`. The prime filter hypothesis is then on the subsets of
`V → R` for the real reading.

**Landed (b3), 2026-11-20.** `Functional/HahnBanachComplex`. The
complex space is read as a real one by `scalar_real` (a real `r` acts
as `C_of_R r`), with `isleftmodule_real`, `isnormed_real` and
`issubmodule_real`. `ψ` is a map `V → C`, additive and `C`-homogeneous
on `U` (two hypotheses, not a complex `linear_on`). The bound needs no
unit `w`: Axler's `|φ f|² = Φ (conj (φ f) f)` holds as stated, since
`Re ∘ φ = Φ` (`re_complexify`), and the division by `|φ f|` is a case
split by `Rle_lt_dec` and `Rmult_le_reg_l`; it takes `0 ≤ c`.

**Checked against.** Axler, pp. 178–180 (text); the route is from
memory; Luxemburg and Pincus not read; the statements typechecked at
`05b6a89`.

## The uniform boundedness principle

**Statements.** Axler, section 6E:

- 6.86 (Principle of Uniform Boundedness), p. 190: `V` Banach, `W`
  normed, `𝒜` a family of bounded linear maps with
  `sup {‖Tf‖ : T ∈ 𝒜} < ∞` for each `f`; then `sup {‖T‖ : T ∈ 𝒜} < ∞`.
  The proof covers `V` by the closed sets
  `V_n = {f : ‖Tf‖ ≤ n for all T}`, gets a ball `B(h, r) ⊆ V_n` from
  Baire, and bounds `‖T‖ ≤ 2n/r`.
- 6.81 (Open Mapping Theorem), p. 186: a bounded linear map of a Banach
  space onto a Banach space maps open sets to open sets.
- 6.83 (Bounded Inverse Theorem), p. 188; 6.85 (Closed Graph Theorem),
  p. 189: a linear map between Banach spaces is bounded exactly when its
  graph is closed.

**Route.**

1. Uniform boundedness, as Axler: the level sets are closed (each
   `‖T ·‖` is continuous), they cover `V`, so section 12's
   `baire_closed` gives one with nonempty interior, and the ball gives
   the bound. Getting from "not every level set has empty interior" to
   a ball needs `ExcludedMiddle`.
2. Open mapping, first half: Baire applied to `W = ∪ k · T(B)` gives a
   ball `B(0, r)` inside the closure of `T(B)`.
3. Second half: given `g` with `‖g‖ < r/2`, build partial sums `s_k`
   in `V` with `‖g − T s_k‖ < r 2^{−k}` and `‖s_{k+1} − s_k‖ ≤ 2^{−k}`;
   each step picks a point merely given by step 2, so the sequence comes
   from staged dependent choice at `nat * V`. The partial sums are
   Cauchy and their limit maps to `g`.
4. Bounded inverse: open mapping applied to `T`.
5. Closed graph, in sequential form: for a linear `T` whose graph is
   sequentially closed, the graph norm `‖v‖ + ‖Tv‖` is complete, the
   identity from it to `V`'s norm is a bounded bijection, and step 4
   bounds its inverse. This avoids the product space `V × W`, which
   needs a product module that Quince lacks (section 23's hint met the
   same gap).

**Lemmas in build order.**

```coq
(* section 12's proposed shapes (the Baire hint), reused unchanged *)
Class HasDependentChoice (A : Type) :=
  dependent_choice : forall (Rel : A -> A -> HProp), (forall a, merely {b : A & Rel a b})
    -> forall a0 : A, merely {u : nat -> A & ((u 0%nat = a0) * forall n, Rel (u n) (u (S n)))%type}.
Definition closed_ball (x : X) (r : R) : X -> HProp := fun y => Build_HProp (d x y ≤ r).
Definition empty_interior (F : X -> HProp) : Type
  := forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F.
Theorem baire_closed `{ExcludedMiddle} `{HasDependentChoice (nat * (X * R))%type} (h : merely X)
  (F : nat -> X -> HProp) (cF : forall n, closed (F n)) (iF : forall n, empty_interior (F n))
  : ~ (forall x, merely {n : nat & F n x}).

(* (a) landed as Functional/UniformBoundedness (see "Departures" below);
   (b) and (c) are over Funext, ExcludedMiddle, IsBanach V nV, IsNormed W nW,
   with local Open V and W from norm_dist *)
(* and IsBanach W nW *)
Lemma open_mapping_closure `{HasDependentChoice (nat * (W * R))%type} (T : V -> W)
  `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  : merely {r : R & prod (0 < r) (forall w, nW w ≤ r -> forall e, 0 < e
      -> merely {v : V & prod (nV v < 1) (nW (w - T v) < e)})}.
Lemma open_mapping_ball `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  : merely {r : R & prod (0 < r) (forall w, nW w < r -> merely {v : V & prod (nV v < 1) (T v = w)})}.
Theorem open_mapping `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  (G : V -> HProp) (oG : is_open G)
  : is_open (fun w => Build_HProp (merely {v : V & prod (G v) (T v = w)})).
Theorem bounded_inverse `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (S : W -> V)
  (hST : forall w, T (S w) = w) (hTS : forall v, S (T v) = v)
  : IsBoundedLinear nW nV S.
Definition graph_norm (T : V -> W) (v : V) : R := nV v + nW (T v).
Global Instance isnormed_graph_norm (T : V -> W) `{!IsModuleHom (R := R) T}
  : IsNormed V (graph_norm T).
Lemma iscomplete_graph_norm (T : V -> W) `{!IsModuleHom (R := R) T}
  (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
     -> is_lim (fun n => T (u n)) eventually g -> T f = g)
  : IsComplete (norm_dist (graph_norm T)).
Theorem closed_graph `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (V * R))%type}
  (T : V -> W) `{!IsModuleHom (R := R) T}
  (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
     -> is_lim (fun n => T (u n)) eventually g -> T f = g)
  : IsBoundedLinear nV nW T.
```

**Already in Quince.**

- `Topology/Baire.baire_closed`, `Topology/Dense.empty_interior`,
  `Hierarchy/DependentChoice` (`HasDependentChoice`,
  `dependent_choice_staged`), with the shapes above.
- `Topology/MetricClosed` (`closed_forall`, `closed_sublevel`);
  `Topology/ClosedLimit.lim_dist_le`; `Reals/Laws.archimedes` for the
  cover.
- `Functional/UniformBoundedness` (row (a)): `level_set`,
  `continuous_norm_image` (`v ↦ ‖A v‖` continuous for a bounded linear
  `A`), `closed_level_set`, `level_set_cover`, `ball_in_level_half`,
  `ball_in_level_bound`, `uniform_boundedness`,
  `uniform_boundedness_op_norm`.
- `CompleteMetric.lim_complete` for the limit of the partial sums.

**Departures in (a).** The section is over any ring `K` with an
absolute value, and the theorems take `IsAbsSurjective abs` (so `R` and
`C`), not the reals only. `V`'s completeness is `IsComplete (norm_dist
nV)` on the theorem, which `IsBanachModule` gives. `level_set` takes
`Univalence`, which `Build_HProp` over `≤` needs. The family's
boundedness is an instance binder `` `{bT : forall i, IsBoundedLinear
...} ``, so `op_norm nV nW (T i)` resolves. The ball step bounds the
vectors of norm `e / 2` by `2n` and rescales with
`BoundedLinear.bound_of_scaled`, so the constant is `4n / e`, twice
Axler's `2n / r`. Excluded middle decides whether the uniform bound
exists, rather than extracting a level set with interior.

**Departures in (b).** Landed as `Functional/SelfAdjoint`,
`Functional/SelfAdjointDefect` and `Functional/CompactEigen`, over a
real inner product space, not assumed complete. `op_norm_le_quadratic`
takes `0 ≤ c` and is proved by polarisation at `w = s T u` with
`s = 1 / c` (`selfadjoint_square_le`); the statement
`‖T‖ = sup |⟨Tv, v⟩|` is cited to van Neerven's Problem 9.7 (p. 336),
which poses it for normal operators. Step 4 does not follow MIT's
maximising sequence for `|⟨Tv, v⟩|`: `compact_selfadjoint_eigen` takes
unit `v_n` with `‖T‖ − ‖T v_n‖ < 1/(n+1)` (dependent choice at
`nat * V`, in place of `HasTrChoice 0 nat`), the estimate of Axler's
proof of 10.96 (`square_defect_le`), compactness for a unit `e` with
`T² e = ‖T‖² e`, and the factorisation of 10.99's proof, deciding by
excluded middle whether `‖T e + ‖T‖ e‖ = 0`. It takes `T` bounded as an
instance and a mere nonzero vector, which the shape above lacks, and
concludes `lam = ‖T‖` or `lam = −‖T‖`.

**Departures in (b).** Landed as `Functional/OpenMappingBaire` and
`Functional/OpenMapping`. Over a ring, a vector cannot be scaled down,
so the theorems take `scalar_right_inverses abs`, a right inverse for
each scalar of positive absolute value (`scalar_right_inverses_R` for
`R`); `rescale_down` writes `w = c (d w)` with `abs c = s`. The Baire
step `open_mapping_closure` needs `T` linear and onto only, and gives
`approx_on_ball T M e` (each `w` of norm `< e` approximated by `T v`
with `‖v‖ ≤ M`) in place of the shape with `‖v‖ < 1` above.
`open_mapping_ball` gives preimages of norm `≤ C` on `B(0, e)`, not of
norm `< 1`. The partial sums use `dependent_choice_staged` with
`approx_rel`, an implication from the invariant at step `n`, so that
the relation is total. `bounded_inverse` takes `S` with `T (S w) = w`
and `S (T v) = v`, and bounds `S` by `bound_of_scaled` from
`open_mapping_ball`, without `open_mapping`.

**Departures in (c).** Landed as `Functional/ClosedGraph`, by step 5.
`isnormed_graph_norm` is a lemma, not a global instance, since an
instance of `IsNormedModule` for `graph_norm T` would be an orphan;
`closed_graph` puts it in context. `closed_graph` applies
`bounded_inverse` to the identity from the graph norm, so it takes
`scalar_right_inverses` and dependent choice at `nat * V` and
`nat * (V * R)`. `closed_graph_of_bounded` is Axler's other direction,
in the same sequential form.

**Obstacles.**

- The theorems take `HasDependentChoice` at the carriers where choices
  happen: `nat * (V * R)` or `nat * (W * R)` for Baire's balls, and
  `nat * V` for the successive approximations of step 3. The closed
  graph theorem applies the bounded inverse theorem to two norms on `V`,
  so it takes both at `V`.
- Uniform boundedness for a separable `V` should need no choice
  (section 12's former hint remarked the same for Baire, from memory); not
  pursued.
- Step 1's "some level set has interior" comes from the negation
  `baire_closed` gives, through `ExcludedMiddle`.
- The open mapping theorem is stated with surjectivity as mere
  existence of preimages; the image of an open set is a subset under
  `merely`.

**Split** (map rows (a), (b), (c), 2026-11-20). (a) uniform
boundedness, present; (b) open mapping and bounded inverse; (c) the
graph norm and the closed graph theorem. One batch each.

**Checked against.** Axler, pp. 186–190 (text, and pp. 186, 189 and
190 rendered); step 5's graph-norm route is not Axler's, and (c) proves
it. The proposed shapes above typechecked at `05b6a89`; the landed
statements are in the files the departures name.

## Compact operators

**Statements.**

- Axler, 10.66, p. 312: an operator on a Hilbert space is compact when
  it maps every bounded sequence to one with a convergent subsequence;
  10.67–10.68, p. 312: bounded operators of finite-dimensional range are
  compact, and compact operators are bounded; 10.69, p. 313: the compact
  operators form a closed two-sided ideal of `B(V)`.
- Axler, 10.85 (Fredholm Alternative), p. 319: for compact `T` and
  `α ≠ 0`, `α ∈ sp(T)` exactly when `α` is an eigenvalue, exactly when
  `T − αI` is not surjective.
- Axler, 10.99, p. 326: a self-adjoint compact operator on a nonzero
  Hilbert space has `‖T‖` or `−‖T‖` as an eigenvalue; 10.102, p. 327:
  the orthogonal complement of an invariant subspace of a self-adjoint
  operator is invariant.
- Axler, 10.106 (Spectral Theorem for self-adjoint compact operators),
  p. 329: an orthonormal basis of eigenvectors, and
  `T f = Σ_k α_k ⟨f, e_k⟩ e_k` over a countable orthonormal family with
  nonzero real `α_k`.
- MIT 18.102, lecture 22: the Fredholm alternative for self-adjoint
  compact `A` and real `λ ≠ 0` (`Range(A − λ) = Null(A − λ)^⊥`); an
  eigenvalue `λ₁` with `|λ₁| = sup_{‖u‖=1} |⟨Au, u⟩|`; the maximum
  principle, eigenvalues ordered `|λ₁| ≥ |λ₂| ≥ ⋯` tending to `0`; and
  the spectral theorem on a separable space.

**Route.**

1. Compactness as Axler's sequential definition, over section 12's real
   Hilbert spaces, with the subsequence an `increasing_index`
   (`Analysis/MonotoneSubsequence`). Compact maps are bounded; finite
   rank maps are compact by `bolzano_weierstrass_fvec` on coordinates;
   sums and compositions with bounded maps are compact.
2. Closedness under operator-norm limits is a diagonal argument: one
   subsequence per approximant, each refining the last. That is staged
   dependent choice on index maps.
3. For self-adjoint `T`, `‖T‖ = sup |⟨Tv, v⟩|` over unit `v`: one
   inequality is Cauchy–Schwarz, the other the polarisation estimate.
4. The eigenvalue (Axler 10.99, MIT): a maximising sequence for
   `|⟨Tv, v⟩|` (countable choice, `HasTrChoice 0 nat`), a convergent
   subsequence of its images by compactness, and the identity
   `‖Tv − λv‖² ≤ λ² − 2λ⟨Tv, v⟩ + ‖Tv‖² → 0` show the limit is an
   eigenvector.
5. The Fredholm alternative. Injective implies surjective (Axler's
   (a)⇒(b)): otherwise the ranges of `(T − α)^n` decrease strictly, and
   unit vectors chosen in successive orthogonal differences have images
   at distance at least `|α|`, against compactness. Surjective implies
   injective uses the adjoint, built from `Topology/Riesz.riesz`. MIT's
   self-adjoint form follows with `orthogonal_decomposition`.
6. The spectral theorem (MIT's maximum principle): repeat step 4 on the
   orthogonal complement of the eigenvectors found, which is invariant
   (Axler 10.102). The eigenvalues fall in absolute value and tend to
   `0` by compactness; the remainder `T − Σ_{k<n}` has norm `|λ_n|`,
   so the partial sums converge to `T f`. A finite-rank `T` gives a
   finite list; pad it with `λ_k = 0`, `e_k = 0`, as `IsEigenSystem`
   allows.

**Lemmas in build order.**

```coq
(* in a section over Funext, ExcludedMiddle, IsHilbert V ip;
   local Open V := open_metric (inner_dist ip); nrm is inner_norm ip *)
(* proposed shapes *)
Definition IsCompactOperator (T : V -> V) : Type
  := forall u : nat -> V, merely {M : R & forall k, nrm (u k) ≤ M}
     -> merely {phi : nat -> nat & prod (increasing_index phi)
          (merely {l : V & is_lim (fun k => T (u (phi k))) eventually l})}.
Definition IsSelfAdjoint (T : V -> V) : Type := forall u v, ip (T u) v = ip u (T v).

Lemma isboundedlinear_compact (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) : IsBoundedLinear nrm nrm T.
Lemma compact_finite_rank (T : V -> V) `{!IsBoundedLinear nrm nrm T} {k : nat}
  (vs : Fin k -> V) (hr : forall v, span (R := R) vs (T v)) : IsCompactOperator T.
Lemma compact_plus (S T : V -> V) (cS : IsCompactOperator S) (cT : IsCompactOperator T)
  : IsCompactOperator (fun v => S v + T v).
Lemma compact_compose_l (S T : V -> V) `{!IsBoundedLinear nrm nrm S}
  (cT : IsCompactOperator T) : IsCompactOperator (fun v => S (T v)).
Lemma compact_compose_r (S T : V -> V) `{!IsBoundedLinear nrm nrm S}
  (cT : IsCompactOperator T) : IsCompactOperator (fun v => T (S v)).
Theorem compact_limit `{HasDependentChoice (nat * (nat -> nat))%type}
  (T : nat -> V -> V) (bT : forall k, IsBoundedLinear nrm nrm (T k))
  (cT : forall k, IsCompactOperator (T k)) (S : V -> V) `{!IsBoundedLinear nrm nrm S}
  (lim : forall e, 0 < e -> merely {N : nat & forall k, (N <= k)%nat
     -> forall v, nrm (S v - T k v) ≤ e * nrm v})
  : IsCompactOperator S.
Lemma quadratic_le_op_norm (T : V -> V) `{!IsBoundedLinear nrm nrm T} (v : V)
  : Rabs (ip (T v) v) ≤ op_norm Rabs nrm nrm T * (nrm v * nrm v).
Lemma op_norm_le_quadratic (T : V -> V) `{!IsBoundedLinear nrm nrm T} (sT : IsSelfAdjoint T)
  (c : R) (hc : forall v, Rabs (ip (T v) v) ≤ c * (nrm v * nrm v))
  : op_norm Rabs nrm nrm T ≤ c.
Theorem compact_selfadjoint_eigen `{HasTrChoice 0 nat} (T : V -> V)
  `{!IsModuleHom (R := R) T} (cT : IsCompactOperator T) (sT : IsSelfAdjoint T)
  : merely {e : V & {lam : R & prod (prod (nrm e = 1) (T e = scalar lam e))
      (Rabs lam = op_norm Rabs nrm nrm T (IsBoundedLinear0 := isboundedlinear_compact T cT))}}.
Lemma orthogonal_invariant (T : V -> V) (sT : IsSelfAdjoint T) (M : V -> HProp)
  (iM : forall v, M v -> M (T v)) (v : V) (hv : orthogonal_complement ip M v)
  : orthogonal_complement ip M (T v).
Theorem fredholm_surjective `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (a : R) (ha : a <> 0)
  (inj : forall v, T v = scalar a v -> v = 0)
  : forall w, merely {v : V & T v - scalar a v = w}.
Theorem fredholm_injective `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (a : R) (ha : a <> 0)
  (surj : forall w, merely {v : V & T v - scalar a v = w})
  : forall v, T v = scalar a v -> v = 0.
Theorem fredholm_selfadjoint `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (sT : IsSelfAdjoint T) (a : R) (ha : a <> 0) (w : V)
  (hw : forall v, T v = scalar a v -> ip w v = 0)
  : merely {v : V & T v - scalar a v = w}.
(* proposed shape *)
Definition IsEigenSystem (T : V -> V) (e : nat -> V) (lam : nat -> R) : Type
  := (forall k, T (e k) = scalar (lam k) (e k))
     * (forall j k, j <> k -> ip (e j) (e k) = 0)
     * (forall k, lam k <> 0 -> nrm (e k) = 1)
     * (forall k, lam k = 0 -> e k = 0)
     * (forall k, Rabs (lam (S k)) ≤ Rabs (lam k)).
Theorem spectral_compact_selfadjoint `{HasTrChoice 0 nat}
  `{HasDependentChoice (nat * (V * R))%type} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (sT : IsSelfAdjoint T)
  : merely {e : nat -> V & {lam : nat -> R & prod (IsEigenSystem T e lam)
      (forall f, is_lim (fun k => sum_range (fun j => scalar (lam j * ip f (e j)) (e j)) k)
                   eventually (T f))}}.
```

**Already in Quince.**

- `Topology/Hilbert.IsHilbert`; `Topology/InnerNorm`;
  `Topology/OrthoProjection`: `orthogonal_complement`, `ortho_proj`,
  `orthogonal_decomposition`, `ortho_proj_pythagoras` (under
  `ExcludedMiddle` and `HasTrChoice 0 nat`); `Topology/Riesz.riesz`, for
  the adjoint; `Topology/Parallelogram` for step 4's identity.
- `Analysis/BolzanoWeierstrass.bolzano_weierstrass_fvec`;
  `Analysis/MonotoneSubsequence.increasing_index`.
- `Hierarchy/RangeSum.sum_range` over any `Plus`, `Zero`.
- `LinearAlgebra/InnerProduct.inner_cauchy_schwarz`.

**Obstacles.**

- Choice enters three times: the maximising sequence of step 4
  (`HasTrChoice 0 nat`, which `ortho_proj` already takes), the diagonal
  subsequences of step 2, and the eigenvectors of step 6 (staged
  dependent choice; the carrier `nat * (V * R)` holds the next
  eigenpair). A sequence picked from a compactness statement is under
  `merely`, so each pick is a choice.
- The spectral theorem is stated with sums converging pointwise, not
  with an orthonormal basis of `V`: a basis of the null space needs Zorn
  or separability (MIT states it for separable spaces, Axler with an
  orthonormal basis in general). Axler's (b) form is the one stated.
- Section 12's Hilbert spaces are real, so `F = R` throughout. Axler's
  10.85 holds for both fields; the complex form waits for complex
  Hilbert spaces, which no row holds.
**Split** (map rows (a) to (d), 2026-11-20). (a) compact operators,
the ideal and closedness, steps 1–2, present; (b) self-adjoint compact
operators and the eigenvalue, steps 3–4, present; (c) the Fredholm alternative,
step 5; (d) the spectral theorem, step 6. One batch each.

**Departures in (a).** Landed as `Functional/CompactOperator`,
`Functional/CompactBounded`, `Functional/CompactFiniteRank` and
`Functional/CompactLimit`.
`IsCompactOperator nE nF T` is stated for any map between normed
modules over a ring with an absolute value, not for operators on one
Hilbert space; (b) to (d) take `nE = nF = inner_norm ip`, a normed
module by `NormedInstances.isnormed_inner`. `isboundedlinear_compact`
takes `HasDependentChoice (nat * E)` (the sequence Axler's 10.68 picks)
and `IsAbsSurjective abs`, which the shape above lacks.
`iscompact_finite_rank` is over the reals for `T v = Σ_j f_j(v) w_j`
with `|f_j(v)| ≤ c ‖v‖`; Axler's form, `iscompact_unit_expansion`,
takes the expansion `T v = Σ_j ⟨T v, e_j⟩ e_j` over unit vectors as its
hypothesis in place of a finite-dimensional range, since
`LinearAlgebra/GramSchmidt` needs decidable equality of scalars.
`iscompact_limit` needs neither the limit nor the approximants linear
or bounded: the hypothesis is the uniform bound
`‖A v − T_k v‖ ≤ e ‖v‖` for large `k`. Its diagonal takes the index
maps `ψ_{m+1} = ψ_m ∘ χ_m`, with images under `T_m` within `1/(m+1)`,
by `dependent_choice_staged` at `nat * (nat -> nat)`, and the diagonal
`k ↦ ψ_{k+1}(k)`.

**Departures in (c).** Landed as `Functional/FredholmSeparated`,
`FredholmLowerBound`, `FredholmClosedRange`, `FredholmSurjective`,
`FredholmInjective` and `FredholmSelfAdjoint`, under `HasTrChoice 0 nat`
with `T` bounded as an argument. Step 5 is followed for injective
implies surjective, except that `range (T − α)ⁿ` is closed because
`T − α`, injective, is bounded below on the whole space (10.78), so its
powers are too; no compact `S` with `(T − α)ⁿ = S + (−α)ⁿ I` is built.
Surjective implies injective does not use the adjoint or
`Topology/Riesz`: the null spaces of `(T − α)ⁿ` increase strictly when
`T − α` is surjective and not injective, and the same separated unit
vectors contradict compactness. The self-adjoint form is
`fredholm_selfadjoint`, `image (T − α) w <-> w ⊥ null(T − α)`, cited
to Axler's remark after 10.77 (p. 317); MIT's lecture was not re-read.

**Departures in (d).** Landed as `Functional/SpectralDeflation`,
`SpectralTopEigen`, `SpectralSequence` and `SpectralCompact`. Step 6 is
followed without forming the orthogonal complement: `deflate S e c` is
`f ↦ S f − c⟨f, e⟩e`, which agrees with `S` on `e^⊥` and kills `e`, so
10.99 applies to it on the whole space and no subspace is built.
`IsTopEigen S e c` records `S e = c e`, `e` a unit vector or `0` with
`c`, and `‖S f‖ ≤ |c| ‖f‖`; the last makes `|λ_n|` decrease and the
remainder `‖T f − Σ_{j<n}‖ ≤ |λ_n| ‖f‖` without `op_norm`. The space is
an inner product space, not assumed complete. The choice is
`HasDependentChoice (nat * V)` (for 10.99) and plain dependent choice at
the states `(V → V) × (V × R)`, not `nat * (V * R)`, since a state must
carry the current map. `IsEigenSystem` is the shape above; the theorem
adds `Un_cv lam 0` and states the sums with `eigen_partial`. The
statement and pages are Axler pp. 326–329, rendered; MIT's lecture was
not read and is not cited.

**Checked against.** Axler, pp. 312–329 (text, and p. 319 rendered);
MIT 18.102, lecture 22, its LaTeX source; the statements typechecked at
`05b6a89`.

## Bounded self-adjoint operators

**Statements.**

- Schnaubelt, Theorem 4.11, p. 95: for self-adjoint `T ∈ B(X)` on a
  Hilbert space there is exactly one map `C(σ(T)) → B(X)`, `f ↦ f(T)`,
  that is linear, isometric (`‖f(T)‖ = ‖f‖_∞`), sends `1` to `I` and the
  identity to `T`, is multiplicative and commutes with the adjoint; any
  continuous map with linearity, the unit and multiplicativity equals
  it. The proof sets `‖p(T)‖ = r(p(T)) = max |p| on σ(T)` through the
  spectral radius of a normal operator (Proposition 4.3) and the
  spectral mapping theorem for polynomials (Lemma 4.12, p. 96), then
  extends by Weierstrass' theorem.
- Sørensen's lecture log, 2011-11-22 to 11-29 (chapter 2): the
  continuous functional calculus for bounded self-adjoint `T`, its
  uniqueness from Weierstrass' theorem, the spectral mapping theorem for
  continuous functions; then, from 12-05 to 12-20, the measurable
  calculus through the Riesz representation of measures, spectral
  measures, and the spectral theorem as integration against one. The
  log names results; it holds no proofs.
- Axler, 10.40, p. 298: the spectral mapping theorem `sp p(T) = p(sp T)`
  on complex Banach spaces, proved by factoring `p − α` with the
  fundamental theorem of algebra; Axler says it fails on real spaces.

**Route.** The textbook route needs complex scalars, the spectral
radius and the fundamental theorem of algebra. This hint suggests a real
route that needs none of them and no choice, using Quince's explicit
Bernstein polynomials; it is not taken from a text.

1. Rescale so that `0 ≤ ⟨Tv, v⟩ ≤ ‖v‖²` (`T` and `I − T` positive).
2. Apply polynomial functions to `T` by recursion on their
   `IsPolyFun` derivation (`poly_op`): constants act by `scalar`, the
   identity by `T`, sums and products by sums and composition. The
   results are linear, self-adjoint and commute.
3. `‖Tv‖² ≤ ⟨Tv, v⟩`: Cauchy–Schwarz for the semi-inner product
   `⟨Tu, w⟩` and `T ≤ I`. Hence `T(I − T)` is positive, and every word
   `T^k (I − T)^j` is positive: write it as `C X C` with `C` self-adjoint
   and `X` one of `I`, `T`, `I − T`, `T(I − T)`.
4. Bernstein's approximant of `g ≥ 0` on `[0, 1]` is a positive
   combination of those words, so `B_n g (T)` is positive. With
   `|f| ≤ c` on `[0, 1]`, both `B_n (c − f)(T)` and `B_n (c + f)(T)` are
   positive, so `|⟨B_n f (T) v, v⟩| ≤ c ‖v‖²`, and compact operators'
   `op_norm_le_quadratic` (it needs only self-adjointness) gives
   `‖B_n f (T)‖ ≤ c`.
5. For a polynomial `p`, `B_n p (T) → p(T)`, since `B_n` keeps degree
   and its coefficients converge; so `‖p(T)‖ ≤ sup_{[0,1]} |p|`. Two
   derivations of one function therefore give one operator.
6. The calculus: `f(T) v` is the limit of `B_n f (T) v`, Cauchy by
   `Probability/Bernstein`'s `bernstein_error` and step 5; the limit is
   data by `lim_complete`. Linearity, multiplicativity, the bound and
   self-adjointness pass to the limit; uniqueness is Schnaubelt's step 3,
   by density of polynomials.
7. The spectral theorem in Sørensen's and Schnaubelt's sense (a
   projection-valued measure: Schnaubelt's Theorems 4.18 (the bounded
   measurable calculus) and 4.19 (the spectral measure)) needs the
   Riesz representation of measures on `[0, 1]`, which no row of the map
   holds. It is a separate far target, below.

**Lemmas in build order.**

```coq
(* in a section over Funext, ExcludedMiddle, IsHilbert V ip; nrm is inner_norm ip *)
Fixpoint poly_op {f : R -> R} (hf : IsPolyFun f) (T : V -> V) : V -> V
  := match hf with
     | polyfun_const c => fun v => scalar c v
     | polyfun_id => T
     | polyfun_plus _ _ hf hg => fun v => poly_op hf T v + poly_op hg T v
     | polyfun_mult _ _ hf hg => fun v => poly_op hf T (poly_op hg T v)
     end.
(* proposed shape *)
Definition IsPositiveOp (S : V -> V) : Type := forall v, 0 ≤ ip (S v) v.
Fixpoint op_pow (T : V -> V) (k : nat) : V -> V
  := match k with
     | O => idmap
     | S k => fun v => T (op_pow T k v)
     end.
(* with T bounded linear, sT : IsSelfAdjoint ip T, h0 : IsPositiveOp T,
   h1 : IsPositiveOp (fun v => v - T v) *)
Global Instance ismodulehom_poly_op {f : R -> R} (hf : IsPolyFun f)
  : IsModuleHom (R := R) (poly_op hf T).
Lemma poly_op_selfadjoint {f : R -> R} (hf : IsPolyFun f) : IsSelfAdjoint ip (poly_op hf T).
Lemma poly_op_commute {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g) (v : V)
  : poly_op hf T (poly_op hg T v) = poly_op hg T (poly_op hf T v).
Lemma square_le_form (v : V) : nrm (T v) * nrm (T v) ≤ ip (T v) v.
Lemma positive_op_pow (k j : nat)
  : IsPositiveOp (fun v => op_pow T k (op_pow (fun w => w - T w) j v)).
Lemma bernstein_op_positive (g : R -> R) (hg : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ g x) (n : nat)
  : IsPositiveOp (poly_op (bernstein_polyfun g n) T).
Lemma bernstein_op_bound (f : R -> R) (c : R) (hf : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c)
  (n : nat) (v : V) : nrm (poly_op (bernstein_polyfun f n) T v) ≤ c * nrm v.
Lemma bernstein_op_polyfun {f : R -> R} (hf : IsPolyFun f) (v : V)
  : is_lim (fun n => poly_op (bernstein_polyfun f n) T v) eventually (poly_op hf T v).
Theorem poly_op_bound {f : R -> R} (hf : IsPolyFun f) (c : R)
  (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V)
  : nrm (poly_op hf T v) ≤ c * nrm v.
Corollary poly_op_agree {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g)
  (e : forall x, 0 ≤ x -> x ≤ 1 -> f x = g x) (v : V) : poly_op hf T v = poly_op hg T v.
Lemma bernstein_op_cauchy (f : R -> R) (hc : continuous_on f 0 1) (v : V)
  : IsCauchy (inner_dist ip) (fun n => poly_op (bernstein_polyfun f n) T v).
Definition cfc (f : R -> R) (hc : continuous_on f 0 1) (v : V) : V
  := (lim_complete (inner_dist ip) _ (bernstein_op_cauchy f hc v)).1.
Theorem cfc_poly {f : R -> R} (hf : IsPolyFun f) (hc : continuous_on f 0 1) (v : V)
  : cfc f hc v = poly_op hf T v.
Theorem cfc_bound (f : R -> R) (hc : continuous_on f 0 1) (c : R)
  (hf : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V) : nrm (cfc f hc v) ≤ c * nrm v.
Theorem cfc_mult (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
  (hfg : continuous_on (fun x => f x * g x) 0 1) (v : V)
  : cfc (fun x => f x * g x) hfg v = cfc f hf (cfc g hg v).
Theorem cfc_plus (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
  (hfg : continuous_on (fun x => f x + g x) 0 1) (v : V)
  : cfc (fun x => f x + g x) hfg v = cfc f hf v + cfc g hg v.
Theorem cfc_selfadjoint (f : R -> R) (hc : continuous_on f 0 1) : IsSelfAdjoint ip (cfc f hc).
Theorem cfc_unique (Phi : forall f : R -> R, continuous_on f 0 1 -> V -> V)
  (pid : forall hc v, Phi (fun x => x) hc v = T v)
  (pconst : forall (c : R) hc v, Phi (fun _ => c) hc v = scalar c v)
  (pplus : forall f g hf hg hfg v, Phi (fun x => f x + g x) hfg v = Phi f hf v + Phi g hg v)
  (pmult : forall f g hf hg hfg v, Phi (fun x => f x * g x) hfg v = Phi f hf (Phi g hg v))
  (pbound : forall f hf c, (forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c)
     -> forall v, nrm (Phi f hf v) ≤ c * nrm v)
  (f : R -> R) (hc : continuous_on f 0 1) (v : V) : Phi f hc v = cfc f hc v.
```

**Already in Quince.**

- `Analysis/PolyFun.IsPolyFun` (with `polyfun_minus`, `polyfun_scal`,
  `polyfun_sum`), `poly_of_polyfun`.
- `Probability/Bernstein`: `bernstein`, `binp_polyfun`,
  `bernstein_polyfun`, `bernstein_error`; `Probability/Weierstrass`:
  `weierstrass`, `weierstrass_unit`. `Analysis/ExtremeValue.continuous_on`.
- `Topology/LaxMilgram` and `BilinearForm.IsCoercive`, if the inverse of
  `T − λ` is wanted for `λ` outside `[0, 1]`.
- Compact operators (b)'s `IsSelfAdjoint` and `op_norm_le_quadratic`
  (proposed there), so the row names Compact operators (b).

**Obstacles.**

- The row names only Weierstrass' theorem as a prerequisite. Taken as
  written, Schnaubelt's proof also needs complex Hilbert spaces, the
  spectral radius of a normal operator (the Banach algebra row, which
  comes after this one) and the spectral mapping theorem, which needs
  section 25's fundamental theorem of algebra. The real route above
  avoids all three; if a batch takes the textbook route instead, the
  order of this row and the Banach algebra row must swap.
- The calculus is on `[0, 1]` after rescaling, not on `σ(T)`: the bound
  is `sup` over the interval, a contraction rather than Schnaubelt's
  isometry on the spectrum. The isometry needs the spectrum, and so
  belongs with the spectral mapping theorem for continuous functions,
  a later sub-node.
- `poly_op` recurses on the derivation, but `binp_polyfun` and
  `bernstein_polyfun` end in `Qed`, so `poly_op` does not reduce on
  them. Make them `Defined` (with the comment `proofs.md` requires), or
  prove `poly_op` of a Bernstein derivation by induction on `n` with
  `binp`'s recursion.
- The row's "the spectral theorem" is the projection-valued measure of
  Sørensen's log and Schnaubelt's Theorem 4.19. It needs the Riesz
  representation theorem for measures, now the row "The Riesz–Markov
  theorem on `[0, 1]`" (2026-11-20, `Functional/RieszMarkov`); the scope
  is larger than one row, and this hint covers only the continuous
  calculus.

**Split.** (1) `poly_op` and positivity, steps 1–3; (2) the Bernstein
bound and `poly_op_bound`, steps 4–5; (3) the calculus, step 6; (4) the
spectral theorem as a projection-valued measure, step 7, a far target
needing a new row for the Riesz–Markov theorem. (1)–(3) are one batch
each.

**Departures in (a)** (map rows (a)–(d) split 2026-11-20). Landed as
`Functional/PolyOperator` and `Functional/PositiveOperator`, over a real
inner product space. `ismodulehom_poly_op` is a lemma, not a global
instance. The powers are Coq-HoTT's `nat_iter`, not a new `op_pow`, and
`positive_word` states `IsPositiveOp (fun v => nat_iter k T (nat_iter j
(fun w => w - T w) v))`. Step 3 does not use Cauchy–Schwarz for the
semi-inner product: `T − T² = T(I − T)T + (I − T)T(I − T)` gives
`positive_sub_square`, and `square_le_form` follows.

**Departures in (b)** (2026-11-20). Landed as
`Functional/BinomialOperator` and `Functional/PolyOperatorBound`. Step 5
does not use the convergence of Bernstein coefficients. The binomial
masses of `T` are their own family `binp_op n k`, by Pascal's
recursion in `T` and `I − T`, not `poly_op` of `binp_polyfun`, so no
`Qed` had to become `Defined`. `poly_op_bound` compares `⟨f(T) v, v⟩`
with `Σ_k f(k/n) ⟨binp_op n k v, v⟩` through `f(y) − f(T) = (y − T) R_y`
(`quot_op`, built along the derivation), Young's inequality for each
positive `binp_op n k`, and the variance `Σ_k ⟨binp_op n k (k/n − T) v,
(k/n − T) v⟩ ≤ ‖v‖²/n` (`op_variance_le`). `bernstein_op_bound` is then
`poly_op_bound` for the derivation `bernstein_polyfun f n`, and
`poly_op_positive` and `poly_op_agree` follow in the same way.
The bounds are pointwise (`‖f(T) v‖ ≤ c ‖v‖`), not on `op_norm`, so
they need no `IsBoundedLinear` instance for `poly_op`.

**Departures in (c)** (2026-11-20). Landed as
`Functional/ContinuousCalculus` and `Functional/ContinuousCalculusMult`,
over `IsHilbert V ip`. The calculus takes a function `f : R -> R` with
`continuous_on f 0 1`, not an element of the `C(K, F)` space; `cfc` is
the limit of `B_{n+1} f (T) v`. Every property comes from one estimate,
`cfc_approx`: `‖cfc f v − p(T) v‖ ≤ e ‖v‖` when `|f − p| ≤ e` on
`[0, 1]`, with `p` a Bernstein approximant (`bernstein_close`), closed
by `le_of_eps_mult` (`X ≤ eps C` for all `eps > 0` gives `X ≤ 0`). The
bound `cfc_bound` takes any `c` with `|f| ≤ c` on `[0, 1]`. Linearity in
`f` is `cfc_plus` and `cfc_scal` (the latter from `cfc_mult` with a
constant), and each `cfc f` is linear (`ismodulehom_cfc`). `cfc_unique`
takes the hint's hypotheses.

**Checked against.** Schnaubelt, 2025 notes, pp. 95–96 (text, and the
proof of 4.11 read); Sørensen's log (text); Axler, p. 298 (text); the
real route is this hint's suggestion; the statements typechecked at
`05b6a89`.

## The Riesz–Markov theorem on `[0, 1]`, and rows (d1) and (d2)

**Landed** 2026-11-20 as `Functional/PositiveFunctional` and
`Functional/RieszMarkov`, the prerequisite of row (d). The functional
is a plain `L : (R -> R) -> R` and the class `IsUnitPositive L` asks
additivity, homogeneity and positivity only of functions with
`continuous_on f 0 1`, and `L 1 = 1`. `riesz_markov_unit` gives
`L f = expectation (rm_measure L) (fun x => f (clamp 0 1 x))`. The
measure is the law of the quantile of `rm_dist L` (moved for this from
`Statistics/QuantileLaw` to `Probability/QuantileLaw`), so no extension
of a premeasure is needed. The proof compares `L g` and `E g` with
Riemann–Stieltjes sums on a grid of continuity points of the
distribution function (`WeakConverse.continuity_grid`), through the
ramps `ψ k = ramp (s k) (s k + d)`, whose differences form a partition
of unity on `[0, 1]`.

Not done: the version without `L 1 = 1` (scale by `L 1`, or use the
Dirac measure when `L 1 = 0`).

**Uniqueness, row (b), landed 2026-11-20** as
`Probability/DistributionUnique` and `Functional/RieszMarkovUnique`.
The rays `is_ray` are a π-system generating the Borel sets (an open
interval is the union of `ray_le (b − 1/(n+1))` less `ray_le a`, an
open set the union of `RealGrid.grid_piece`s), so
`measure_eq_of_distribution` follows from
`MeasureUnique.measure_unique_choice`. For `0 ≤ t < b ≤ 1`,
`1_{x ≤ t} ≤ ramp t b (clamp 0 1 x) ≤ 1_{x ≤ b}`, which with
right-continuity gives equal distribution functions on `[0, 1)`
(`riesz_markov_distribution`); the measures are not determined above
`1` or below `0`, since the clamp moves that mass to the ends, so
`riesz_markov_unique` asks full mass on `[0, 1]` (`F t = 0` for
`t < 0`, `F 1 = 1`), which `rm_measure L` has.

**Row (d1), landed 2026-11-20** as `Functional/SpectralMeasure`. For a
unit vector `v`, `spec_fun v` is `f ↦ ⟨cfc f hc v, v⟩`, defined by cases
on `LEM (continuous_on f 0 1)` because `cfc` takes the proof `hc` and an
`IsUnitPositive` functional does not; `cfc_path` makes the value
independent of the proof. Positivity (`cfc_nonneg`) comes from
`cfc_bound` applied to `f − B/2` and Cauchy–Schwarz, with no square root
of `f` needed (Quince has no continuity lemma for `sqrt`).

**Row (d2)** follows van Neerven's proof of Theorem 9.16 (pp. 317–319),
split on 2026-11-20 into (d2a) the forms and operators `P(B)`, (d2b)
`P(∅) = 0`, `P(⊤) = I` and countable additivity, (d2c)
multiplicativity through (9.5) and (9.6), and (d2d) `T = ∫ λ dP` with
uniqueness (Proposition 9.14).

**Row (d2a), landed 2026-11-20** as `Functional/RampRep`,
`Functional/SpectralMass` and `Functional/SpectralForm`, with
`BoundedForm.isboundedform_half`. Departures from the plan above:

- No integral against a sum of measures is needed. `IsRampRep mu L`
  asks only `mu ⊤ = L 1`, full mass on `[0, 1]` and
  `F t ≤ L (ramp t b) ≤ F b`; it is closed under sums and nonnegative
  multiples, and `ramprep_unique` (finite measures, through
  `distribution_right_continuous`, now stated for `IsFiniteMeasure`)
  passes an identity between nonnegative combinations of the
  functionals `f ↦ ⟨f(T) v, v⟩` to the measures. Homogeneity for
  `c < 0` uses the same identity with the weight `−c` on the other
  side, so no case `q_{−v} = q_v` is needed.
- `q_v` is the zero measure when `ip v v = 0`, else `ip v v` times
  `rm_measure` of `f ↦ ⟨f(T) v, v⟩ / ip v v`; no vector is normalised.
- The bound `|P_{x,y}(U)| ≤ (‖x‖² + ‖y‖²) / 2` comes from
  `0 ≤ q_v(U) ≤ ‖v‖²` and the parallelogram law; `isboundedform_half`
  normalises `x` and `y` to reach `‖x‖ ‖y‖`.

**Row (d2b), landed 2026-11-21** as `Functional/SpectralAdditive`.
`spec_form U x y` is defined for every `U`, measurable or not, so
`U ↦ spec_form U v v` is stated as an `IsFiniteMeasure` instance with
no measurability proof in the map; `spec_op` needs one, so
`spec_op_sigma_additive` uses `measurable_sup U mU` for the union.
Countable additivity is `CV_minus` and `CV_scal` on the two measures
`q_{x+y}` and `q_{x−y}`. The instance `IsFiniteMeasure (spec_mass v)`
reaches a file only through `RampRep`'s `ramprep_finite`, so a file
using `measure_bot` or `measure_sigma_additive` on `spec_mass` imports
`Functional/RampRep`. `P(⊥) = 0` and `P(⊤) = I` go through
`ip a y = ip b y` for all `y` (`LinearFunctional.inner_ext`).

**Row (d2c), landed 2026-11-21** as `Functional/SpectralMult`, not
through (9.5) and (9.6): those need the measure `g q_x` and integrals
of bounded Borel functions, which Quince lacks. Instead:

- `P((−∞, t])` for `0 ≤ t < 1` is the weak limit of `r_n(T)`, `r_n =
  ramp t (min(t + 1/(n+1), c))` (`cfc_ray_ramp`), by
  `ramprep_squeeze` and `distribution_right_continuous`.
- If `f = 1` up to `c > t`, then `r_n f = r_n` as functions, so
  `cfc_mult` and `cfc_path` give `P(ray t) f(T) = P(ray t)`.
- `P(ray s) P(ray t) = P(ray s)` for `s < t` from that with `f` the
  ramps toward `t`; `s = t` by right continuity in `t`.
- Borel sets: `spec_form_ext_ray`, the π-λ theorem applied to
  `q_{a+b}(U) + q_{c−d}(U ∩ W)` and `q_{a−b}(U) + q_{c+d}(U ∩ W)`
  (`isfinitemeasure_restrict`), once with `W` a ray, then with `W` a
  Borel set.

**Row (d2d) split 2026-11-21** into (d2d1), the integral
representation, and (d2d2), uniqueness (Proposition 9.14), which needs
a class of projection-valued measures and their bounded Borel calculus.

**Row (d2d1), landed 2026-11-21** as `Functional/SpectralIntegral`.
`⟨f(T) v, v⟩ = integral (of_real ∘ q_v) (f ∘ clamp 0 1)`: unfold
`spec_mass`; for `v ≠ 0`, `of_real_scale` and
`integral_measure_scale` take out `‖v‖²`, and `riesz_markov_unit`
gives the rest; for `v = 0` the zero measure is `0` times
`dirac 0`. Measurability of `f ∘ clamp` is `borel_continuous_R` with
`iscontinuous_of_pt` and `continuity_pt_clamped`; `rewrite ... by
exact mg` supplies it, since inference does not find the hypothesis.

**Row (d2d2), landed 2026-11-21** as `Functional/ProjMeasure`, `ClampIntegral`,
`Functional/ProjMeasureUnique` and `Functional/SpectralUnique`, by a
route that needs no Borel calculus (van Neerven's proof uses
`T^m = ∫ λ^m dP` from the calculus, then Riesz uniqueness):
- `IsProjMeasure` is Definition 9.6 on a total family `E`; `P(∅) = 0`,
  splitting, disjoint products and `E(A) E(B) = E(A ∩ B)` are derived.
- `T E(B) = E(B) T`: for `E(B) a = a`, `E(B) b = 0`, `q_{a+b} = q_a + q_b`
  (`integral_agree` with `measure_plus`), so `⟨T a, b⟩ = 0`.
- On the range of `E((−∞, s])`, `⟨T u, u⟩ ≤ s ‖u‖²`; on the kernel of
  `E((−∞, t])`, `≥ t ‖u‖²` (bounds of `∫ clamp` by indicators). With
  commuting rays and `s < t`, `E₁((−∞, s]) (I − E₂((−∞, t])) = 0`, so
  `q¹_v((−∞, s]) ≤ q²_v((−∞, t])`; right continuity and
  `measure_unique_choice` finish.
- Rays of `spec_op` commute with any `E(B)`: `E(B)` commutes with the
  Bernstein polynomials of `T`, hence with `f(T)` (`cfc_approx`), hence
  with the weak limits `cfc_ray_ramp`.
- `spec_op` needs `mU`; `spec_pm` totalises it by `LEM` on
  measurability, with `spec_pm_eq` back.

## Banach algebras

**Statements.** Shapiro, chapter 6:

- Definition 6.1, p. 45: a Banach algebra is a Banach space with an
  associative multiplication, distributive and compatible with scalars,
  with `‖ab‖ ≤ ‖a‖ ‖b‖` and a unit of norm `1`.
- Lemma 6.5 and Claim 6.6, p. 46: `x` with `‖x − 1‖ < 1` is invertible,
  and the invertible elements form an open set.
- Theorem 6.20, p. 51: a weakly entire, weakly bounded Banach-valued map
  is constant; its proof applies scalar Liouville to `Λ ∘ f` and uses a
  functional not vanishing at `f(z) − f(0)`, that is, Hahn–Banach.
- Definition 6.21 and Theorem 6.23, p. 51: the spectrum
  `σ(a) = {z ∈ C | a − z1 not invertible}` is nonempty and compact;
  `r(a) = sup |σ(a)|`.
- Lemma 6.25 (Gelfand's formula), p. 53: `lim ‖aⁿ‖^{1/n}` exists and
  equals `r(a)`. The proof uses Fekete's lemma for the limit, the
  resolvent's Laurent series and a contour integral for `≤`, and
  `zⁿ ∈ σ(aⁿ)` for `≥`.

**Route.**

1. The class refines `Algebra/AlgebraOver.IsAlgebra` and normed spaces
   (a)'s `IsBanachModule` over `C` with `Cmod`, adding
   submultiplicativity and `‖1‖ = 1`.
2. Invertibility is two-sided (`balg_invertible`, a proposition since
   inverses are unique). The Neumann series `Σ (1 − x)ⁿ` converges in
   the complete space and inverts `x`; data by `lim_complete`. Openness
   follows by multiplying.
3. The spectrum is bounded by `‖a‖` and closed (step 2). The resolvent
   is defined off the spectrum, by `ExcludedMiddle` from the double
   negation, has complex derivative `R(z)²` there and tends to `0` at
   infinity.
4. Nonempty: if the spectrum were empty, the resolvent would be entire
   and bounded; for each bounded functional `φ`, section 25's
   `liouville` makes `φ ∘ R` constant, hence `0`; since functionals
   separate points (complex Hahn–Banach (b)), `R = 0`, against
   `R(z)(a − z) = 1`.
5. Gelfand's formula, as two bounds that avoid `n`-th roots of a norm
   that may be `0`: `r(a)ⁿ ≤ ‖aⁿ‖` from `zⁿ ∈ σ(aⁿ)`, and, for each
   `R₀ > r(a)`, `‖aⁿ‖ ≤ M R₀ⁿ`. The second is Shapiro's contour step:
   `aⁿ = −(1/2πi) ∮ zⁿ R(z) dz` on a circle of radius `R₀`. A
   Banach-valued contour integral needs section 25's scalar integrals
   carried to complete spaces, and the deformation of the contour from
   radius `> ‖a‖` down to `R₀` uses Hahn–Banach again with scalar
   Cauchy.

**Lemmas in build order.**

```coq
(* proposed shape *)
Class IsBanachAlgebra {K : Type} (A : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
  `{Plus A, Mult A, Zero A, One A, Neg A, Scalar K A} (abs : K -> R) `{!IsRing K}
  `{!IsAbsValue abs} (nrm : A -> R) := {
  balg_algebra :: IsAlgebra K A ;
  balg_banach :: IsBanachModule A abs nrm ;
  balg_submult : forall a b : A, nrm (a * b) ≤ nrm a * nrm b ;
  balg_norm_one : nrm 1 = 1 }.

(* in a section over Funext, ExcludedMiddle, IsBanachAlgebra (K := C) A Cmod nrm *)
Definition balg_invertible (a : A) : Type := {b : A & prod (a * b = 1) (b * a = 1)}.
Global Instance ishprop_balg_invertible (a : A) : IsHProp (balg_invertible a).
Definition neumann_inverse (x : A) (h : nrm (1 - x) < 1) : A.
Lemma neumann_inverse_spec (x : A) (h : nrm (1 - x) < 1)
  : prod (x * neumann_inverse x h = 1) (neumann_inverse x h * x = 1).
Lemma neumann_inverse_norm (x : A) (h : nrm (1 - x) < 1)
  : nrm (neumann_inverse x h) ≤ / (1 - nrm (1 - x)).
Lemma open_invertible (a : A) (ia : balg_invertible a)
  : merely {r : R & prod (0 < r) (forall b, nrm (b - a) < r -> balg_invertible b)}.
Definition spectrum (a : A) : C -> HProp
  := fun z => Build_HProp (~ balg_invertible (a - scalar z 1)).
Lemma spectrum_bounded (a : A) (z : C) (hz : spectrum a z) : Cmod z ≤ nrm a.
Lemma resolvent_open (a : A) (z : C) (hz : ~ spectrum a z)
  : merely {r : R & prod (0 < r) (forall w, Cmod (w - z) < r -> ~ spectrum a w)}.
Definition resolvent (a : A) (z : C) (hz : ~ spectrum a z) : A.
(* proposed shapes *)
Definition HasBDerivAt (f : C -> A) (z : C) (l : A) : Type
  := forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall h : C, h <> 0 -> Cmod h < d
       -> nrm (f (z + h) - f z - scalar h l) ≤ eps * Cmod h)}.
Definition SeparatesPoints : Type
  := forall x : A, x <> 0 -> merely {phi : A -> C & prod (IsBoundedLinear nrm Cmod phi) (phi x <> 0)}.
Theorem weak_liouville (sep : SeparatesPoints) (f f' : C -> A)
  (hf : forall z, HasBDerivAt f z (f' z)) (M : R) (hM : forall z, nrm (f z) ≤ M) (z : C)
  : f z = f 0.
Lemma resolvent_entire (a : A) (ne : forall z, ~ spectrum a z)
  : forall z, HasBDerivAt (fun w => resolvent a w (ne w)) z
      (resolvent a z (ne z) * resolvent a z (ne z)).
Lemma resolvent_small (a : A) (ne : forall z, ~ spectrum a z) (eps : R) (he : 0 < eps)
  : merely {R0 : R & forall z, R0 < Cmod z -> nrm (resolvent a z (ne z)) ≤ eps}.
Theorem spectrum_nonempty (sep : SeparatesPoints) (a : A) : merely {z : C & spectrum a z}.
Definition spectrum_moduli (a : A) : R -> HProp
  := fun r => Build_HProp (merely {z : C & prod (spectrum a z) (r = Cmod z)}).
Lemma spectrum_moduli_bound (a : A) : bound (spectrum_moduli a).
Lemma spectrum_moduli_inhabited (sep : SeparatesPoints) (a : A) : merely {r : R & spectrum_moduli a r}.
Definition spectral_radius (sep : SeparatesPoints) (a : A) : R
  := (completeness (spectrum_moduli a) (spectrum_moduli_bound a) (spectrum_moduli_inhabited sep a)).1.
Lemma spectrum_pow (a : A) (z : C) (n : nat) (hz : spectrum a z)
  : spectrum (npow a (S n)) (npow z (S n)).
Theorem gelfand_lower (sep : SeparatesPoints) (a : A) (n : nat)
  : pow (spectral_radius sep a) (S n) ≤ nrm (npow a (S n)).
Theorem gelfand_upper (sep : SeparatesPoints) (a : A) (R0 : R) (hR : spectral_radius sep a < R0)
  : merely {M : R & forall n, nrm (npow a n) ≤ M * pow R0 n}.
```

**Already in Quince.**

- `Algebra/AlgebraOver.IsAlgebra`; `Hierarchy/Power.npow`;
  `Reals/Pow.pow`.
- `Analysis/Complex`: `C_cring`, `C_decfield`, `C_of_R`, `Ci`;
  `Analysis/ComplexModulus.Cmod` and its lemmas.
- `Analysis/ComplexSeries` and `ComplexPowerSeries` for scalar series;
  nothing Banach-valued.
- Section 25's `liouville` and `C_derivable_pt_lim` are proposed shapes
  of its hint (Liouville row), not yet in Quince.
- `Algebra/RingUnits.ring_unit` is for commutative rings, so it does not
  serve a Banach algebra such as `B(X)`.

**Obstacles.**

- `SeparatesPoints` is the form in which Hahn–Banach enters: for a
  nonseparable algebra it comes from Hahn–Banach (b), so under section
  12's `HasPrimeFilters`, and in its complex form. The corrected row
  names Hahn–Banach (b) for this reason. A Banach-valued Cauchy theory
  (Shapiro's Lemma 6.19 states the Cauchy inequality for maps into a
  Banach space) would
  remove that hypothesis from nonemptiness, but Shapiro proves it through
  functionals too.
- Gelfand's upper bound needs Banach-valued contour integrals; no row
  holds them. Section 25's integrals are for `C`-valued functions. This
  is the largest step of the node; it may need its own sub-node with
  Shapiro's Definition 6.12 (the Riemann integral of a continuous
  Banach-valued map).
- `resolvent` is defined by cases on `ExcludedMiddle` (from
  `~ spectrum`, a double negation, to an inverse); a proposition-valued
  inverse is unique, so the value is data.
- A real Banach algebra can have elements with empty spectrum, which is
  why normed spaces (a) is stated over any scalars.

**Split.** The row is split (2026-11-21) into (a), steps 1–3; (b),
nonemptiness, step 4; (c), Gelfand's lower bound and the spectral
radius; (d), Banach-valued contour integrals and the upper bound. One
batch each.

**Row (a), landed 2026-11-21** as `Functional/BanachAlgebra` and
`Functional/BanachSpectrum`. Departures from the route above:
- The Neumann inverse is the fixed point of `z ↦ 1 + y z` (right
  inverse) and of `z ↦ 1 + z y` (left inverse), contractions of ratio
  `‖y‖`, by `banach_fixed_point` on `norm_dist nrm`; no series in `A`.
  `Functional/Neumann` does not apply: it is for real Banach spaces.
- `balg_invertible` is a Σ-type, not shown to be a proposition;
  `spectrum` is its negation, a proposition anyway.
- The spectrum's bound and the open resolvent set both come from
  `balg_invertible_open` (`‖b‖ ‖c − a‖ < 1`), the first around `−z 1`.
- In an `Example` of the class over `R`, give `(IsRing0 := R_ring)`:
  instance search otherwise takes the ring from `isalgebra_self`, and
  `isbanach_Rabs` does not unify with it.

**Row (b), landed 2026-11-21** as `Functional/Resolvent`,
`Functional/NormingFunctional` and `Functional/SpectrumNonempty`, with
`CLiouville.entire_vanishing_zero`. Departures from step 4:
- No `SeparatesPoints` and no global bound: `φ ∘ R` tends to `0` at
  infinity, so Cauchy's estimate on one large circle gives
  `φ (R 0) = 0`, and one norming functional of `R 0` (Axler 6.72, from
  `hahn_banach_complex`) gives `R 0 = 0`.
- The derivative of `φ ∘ R` is proved directly from the resolvent
  identity and `‖R w‖ ≤ 2 ‖R z‖` near `z`; no Banach-valued derivative.
- `ishprop_balg_invertible` (in `Resolvent`) makes the resolvent data
  by excluded middle, so (c) can define `R` on the resolvent set the
  same way.

**Row (c), landed 2026-11-21** as `Functional/SpectrumPow` and
`Functional/SpectralRadius`.
Departures from step 5 and the shapes above:
- No `SeparatesPoints`: `spectral_radius` takes
  `HasPrimeFilters ((A -> R) -> HProp)`, since `spectrum_moduli_inhabited`
  uses `spectrum_nonempty`.
- `spectrum_moduli a r` asks `Cmod z = r`, not `r = Cmod z`.
- `spectrum_pow` comes from `pow_minus_factor`: for central `c`,
  `aⁿ − cⁿ = (a − c) q = q (a − c)`; then `invertible_of_factor`.
- From `|z|ⁿ⁺¹ ≤ ‖aⁿ⁺¹‖` to the supremum without roots:
  `spectral_radius_approx` (a point of `σ(a)` within `ε` of `r(a)`)
  and `pow_diff_le` (`rⁿ⁺¹ − tⁿ⁺¹ ≤ (n + 1) rⁿ (r − t)`).
- The lower bound is on p. 54 of the notes, not p. 53.
- `spectrum_moduli` is the shapes' set of moduli; the name `radius_set`
  is `Analysis/Radius`'s.

**Row (d), split 2026-11-21** into (d1), Gelfand's formula, and (d2),
Banach-valued contour integrals (Shapiro's Definition 6.12), which the
holomorphic calculus of the next row still needs.

**Row (d1), landed 2026-11-21** as `Functional/DiscInverse`,
`Functional/DiscInverseSeries` and `Functional/GelfandFormula`.
Departures from step 5:
- No contour integral in `A`: in `w = 1/z`, `G w = (1 − w a)⁻¹`
  (`disc_inverse`) is invertible for `|w| r(a) < 1` (`disc_invertible`),
  and for each bounded functional `φ`, `φ ∘ G` is holomorphic there
  (`disc_inverse_deriv`).
- Its coefficients about `0` are `φ(aⁿ)`: the scalar series
  `Σ φ(aⁿ) wⁿ` sums to `φ (G w)` for `|w| ‖a‖ < 1`
  (`disc_inverse_series`), and `C_ps_unique` matches it with
  `holomorphic_analytic`'s expansion. `cauchy_estimate` on `|w| = 1/R₀`
  bounds them by `M R₀ⁿ`, with `M` from `Ccircle_bounded` applied to
  `‖G‖` (`disc_inverse_circle_bound`), the same for every `φ`.
- A norming functional at `aⁿ` gives `‖aⁿ‖ ≤ M R₀ⁿ` (`gelfand_upper`),
  so the bound takes `HasPrimeFilters`. No `n`-th roots and no limit.


**Row (d2), split 2026-11-21** into (d2a), the integral on an interval
(Definition 6.12, Lemma 6.13, Claim 6.14), and (d2b), contour integrals
(Definition 6.16, Lemma 6.17).

**Row (d2a), landed 2026-11-21** as `Functional/BanachRiemann`,
`Functional/BanachIntegral`, `Functional/BanachIntegralFunctional` and
`Analysis/RiemannSumLimit`. Departures from Definition 6.12:
- The sums are on `n + 1` equal pieces with left endpoints
  (`vec_riemann_seq`), and the map is taken uniformly continuous on
  `[a, b]` (`vec_uniform_continuity_ab`), not "integrable" by the
  oscillation sum; no Heine–Cantor for `V`-valued maps is proved.
- Cauchy by refinement: the sums on `p + 1` and `q + 1` pieces are each
  within `(b − a) e` of the sum on `(p + 1)(q + 1)` pieces
  (`vec_riemann_sum_refine`), so no general partitions are needed.
- `has_vec_integral` is the limit relation, unique; `vec_integral`
  takes `a ≤ b` and the modulus.
- Lemma 6.13's forward direction is `has_vec_integral_functional`
  against section 25's `C_has_integral`, for `|φ x| ≤ K ‖x‖`; it uses
  `riemann_sum_converges` (real sums on equal pieces converge to the
  Darboux integral). The converse is not proved.
- Claim 6.14 is only the bound `‖∫ f‖ ≤ (b − a) M`.

**Row (d2b), landed 2026-11-21** as `Functional/BanachScalarUniform`
and `Functional/BanachPathIntegral`. Departures from Definition 6.16
and Lemma 6.17:
- `has_vec_path_integral f g g' a b I` is `has_vec_integral` of
  `t ↦ scalar (g' t) (f (g t))`; nothing asks `g'` to be the
  derivative of `g`, so section 25's `IsC1On` is not used, and the
  independence of the parametrization is not proved.
- Existence (`vec_path_integral_exists`) asks `g'` and `f ∘ g` to be
  bounded and uniformly continuous on `[a, b]`; the product is then
  uniformly continuous (`vec_uniform_continuity_scalar`). No
  Heine–Cantor for `V`-valued maps is proved, so a continuous `f` on a
  C¹ path does not yet give these hypotheses.
- The ML bound (`has_vec_path_integral_ml`) is `(b − a) L M`, with
  `(b − a) L` for the length `L(γ) = ∫ |γ'|`.
- `has_vec_path_integral_functional` gives section 25's
  `has_path_integral` of `φ ∘ f`, so scalar Cauchy theory applies to
  `φ (∫_γ f)`; a route to Shapiro's Theorem 6.18 for `V`-valued maps is
  through it and a norming functional, as in (d1); not tried.

**Checked against.** Axler, pp. 163–169 (text); the statements
typechecked at `05b6a89`, and section 23's eight scratch files over them.

## Normed spaces (a1b)

**Statements.** Axler, *Measure, Integration & Real Analysis* (2020).
`ℓ¹` is defined in the last bullet of 6.32, p. 161. A Banach space is
6.37, p. 165. Axler gives no proofs here: 6.34's bullets end "as you
should verify", and a margin note on p. 165 leaves the verifications of
6.38 and 6.39 to the reader, so the route below is written here.

- F1. 6.34, first bullet, p. 163: for `n ∈ Z⁺`, `‖a‖₁ = |a₁| + ⋯ + |aₙ|`
  and `‖a‖∞ = max{|a₁|, …, |aₙ|}` are norms on `Fⁿ`. *Departures:* scalars
  are any `K` with an absolute value (`IsAbsValue`), and `n = 0` is
  allowed, where `fmax` of the empty family is 0.
- F2. 6.34, third bullet, p. 163: for a nonempty set `X`,
  `‖f‖ = sup{|f(x)| : x ∈ X}` is a norm on the bounded functions
  `b(X) ⊆ F^X`. *Departures:* the values lie in any normed `K`-module, and
  `X` may be empty. The supremum is taken over `{0}` together with the
  values (`cmap_sup_set`), which is Axler's supremum when `X` is nonempty.
- F3. 6.34, second bullet, p. 163: `‖a‖₁ = Σ_(k=1)^∞ |a_k|` is a norm on
  `ℓ¹`. *Departures:* any `K` with an absolute value, indices from 0.
- F4. 6.38, second bullet, p. 165: `ℓ¹` with `‖·‖₁` is a Banach space.
  *Departure:* over any `K` whose absolute value is complete; `R` is the
  test instance.
- F5. 6.34, fourth bullet, p. 163: `‖f‖ = ∫₀¹ |f|` is a norm on `C([0, 1])`.
  *Departure:* real-valued `f` only. `C([0, 1])` is Quince's `CMap` on the
  subspace `[0, 1]` of `R`.
- F6. 6.39, first bullet, p. 165: `C([0, 1])` with `∫₀¹ |f|` is not a
  Banach space. Real-valued, as in F5.
- F7. 6.39, second bullet, p. 165: `ℓ¹` with
  `‖a‖∞ = sup_(k∈Z⁺) |a_k|` is not a Banach space. Real scalars.
- 6.38's first bullet, `C([0, 1])` with the sup norm, is already
  `isbanach_c_interval`.

**Route.**

1. (x1) For `‖·‖₁`, sum the absolute value's triangle inequality and
   homogeneity over `sum_fin`. A zero sum of non-negative terms has every
   term zero. For `‖·‖∞` use `fmax_ge`, `fmax_le` and `fmax_eq_0`. L5 is
   `fmax_le` with `|aᵢ| ≤ ‖a‖₁`.
2. (x2) The bounded maps form a submodule: bounds add, and scale by
   `abs c`. The norm is the least upper bound from the axiom
   `completeness`, over `cmap_sup_set`, built as `ContinuousMaps` builds
   `sup_norm`. Its norm laws follow `sup_norm_triangle` and its
   neighbours. L14 and L15 show that both sups are the least upper bound
   of the same set, so they are equal. This agreement lemma is what
   `docs/standards/hierarchy.md` asks for when a second structure covers
   an existing one.
3. (x3) `ℓ¹` is closed under addition by `sum_cv_compare` against
   `Σ|a_k| + Σ|b_k|` (`infinite_sum_plus`). The norm is taken out of the
   truncation by L19 (`infinite_sum_unique`), and its laws hold in the
   limit of partial sums (`sum_range_le_lim` for the bounds).
4. (x3) Completeness without `growing_cv`, which needs `ExcludedMiddle`.
   A Cauchy sequence `uₘ` in `ℓ¹` is Cauchy in each coordinate, so it has
   a coordinate limit `a` in `K`. On any finite range,
   `Σ_(N ≤ k < N′) |a_k| ≤ Σ |a_k − u_(m,k)| + Σ_(k ≥ N) |u_(m,k)|`. The
   first sum is at most `ε` for large `m`, being a limit of the
   `‖u_(m′) − uₘ‖₁` bounds over a finite range. The second is a tail
   (`infinite_sum_tail`). So the partial sums of `|a_k|` are Cauchy, and
   `R_complete` sums them. The same estimate gives `‖a − uₘ‖₁ → 0`.
5. (x3) Each `|a_k| ≤ ‖a‖₁` (`sum_range_le_lim`), so `ℓ¹ ⊆ b(ℕ)` (L25).
   This needs `K` normed over itself (`IsNormedModule K abs abs`), as `R`
   and `C` are.
6. (x4) F7: let `a⁽ᵐ⁾_k = 1/(k+1)` for `k < m` and 0 otherwise. For
   `m ≤ m′`, `‖a⁽ᵐ⁾ − a⁽ᵐ′⁾‖∞ ≤ 1/(m+1)`, so the sequence is Cauchy. A
   sup-norm limit `a` would have `a_k = 1/(k+1)` for every `k`, because
   `|a_k − a⁽ᵐ⁾_k| ≤ ‖a − a⁽ᵐ⁾‖∞`. Then `a ∈ ℓ¹` contradicts
   `harmonic_series`. The goal is a negation, so the limit can be taken
   out of the truncation.
7. (x5) `c01_extend` composes `f` with `clamp 0 1` (`clamp_dist`), so it is
   continuous on `R`. `continuity_implies_RiemannInt` then gives L31.
   F5's laws follow from `RiemannInt_le`, `RiemannInt_plus`,
   `RiemannInt_scal` and `RiemannInt_P_indep`. Definiteness follows from
   `RiemannInt_nonneg_zero`.
8. (x5) F6: let `u_k(x) = clamp 0 1 ((k+1)(x − 1/2))`. For `j ≤ k`,
   `|u_k − u_j| ≤ 1` and it vanishes off `[1/2, 1/2 + 1/(j+1)]`, so
   `‖u_k − u_j‖ ≤ 1/(j+1)`. Suppose a continuous `f` had
   `‖u_k − f‖ → 0`. On `[0, 1/2]` every `u_k` is 0, so
   `∫₀^(1/2) |f| = 0`, and `f = 0` there (`RiemannInt_Chasles`,
   `RiemannInt_nonneg_zero`). On `[1/2 + δ, 1]`, `u_k = 1` once
   `k + 1 ≥ 1/δ`, so `f = 1` there. That contradicts continuity at `1/2`.

Tested by hand: for `a = (3, −4)` over `R`, `‖a‖₁ = 7`, `‖a‖∞ = 4 ≤ 7`.
In (x4), `a⁽¹⁾ = (1, 0, 0, …)` and `a⁽³⁾ = (1, 1/2, 1/3, 0, …)` are at
sup distance `1/2 = 1/(1+1)`. In (x5), for `1 ≤ j ≤ k`,
`∫₀¹ (u_k − u_j) = (1/2)(1/(j+1) − 1/(k+1))`, within the bound `1/(j+1)`.
The formula fails at `j = 0`, where `u₀ ≤ 1/2`. The bound still holds
there.

**Lemmas in build order.**

(x1), with a test that the empty sum is 0:

```coq
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Monoid Group Ring.
From Quince.Combinatorics Require Import ListSum FiniteTypes.
From Quince.Reals Require Import Axioms Derived Order Abs Dist MinMax Completeness Sum.
From Quince.Analysis Require Import Sequences Series FiniteMax Integral.
From Quince.Algebra Require Import Module ModuleHom Submodule FreeModule.
From Quince.Topology Require Import Space Metric CompleteMetric RealMetric Compact ContinuousMap
  CompactInterval CompactSubspace.
From Quince.Functional Require Import Normed NormedInstances ContinuousMaps.

Local Open Scope hierarchy_scope.

Section FinNorms.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs} (n : nat).
```

L1. `‖a‖₁ = |a₁| + ⋯ + |aₙ|`.

```coq
Definition fvec_sum_norm (a : fvec (R := K) n) : R := sum_fin n (fun i => abs (a i)).
```

L2. `‖a‖∞ = max |aᵢ|`, 0 when `n = 0`.

```coq
Definition fvec_max_norm (a : fvec (R := K) n) : R := fmax (fun i : Fin n => abs (a i)).
```

L3, L4 (F1). Both are norms.

```coq
Global Instance isnormedmodule_fvec_sum : IsNormedModule (fvec (R := K) n) abs fvec_sum_norm.
Admitted.

Global Instance isnormedmodule_fvec_max : IsNormedModule (fvec (R := K) n) abs fvec_max_norm.
Admitted.
```

L5. `‖a‖∞ ≤ ‖a‖₁`.

```coq
Lemma fvec_max_le_sum (a : fvec (R := K) n) : fvec_max_norm a ≤ fvec_sum_norm a.
Admitted.
```

The empty sum, outside the section:

```coq
Example fvec_sum_norm_zero {K : Type} `{Plus K, Mult K, Zero K} (abs : K -> R)
  (a : fvec (R := K) 0) : fvec_sum_norm abs 0 a = 0 := idpath.
```

(x2):

```coq
Section BoundedMaps.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    (X : Type) {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R)
    `{!IsNormedModule F abs nF}.
```

L6–L8. Bounded maps, a submodule `b(X)` of `X → F`.

```coq
Definition is_bounded_map (f : X -> F) : Type := merely {c : R & forall x, nF (f x) ≤ c}.

Global Instance issubmodule_bounded_map : IsSubmodule (R := K) is_bounded_map.
Admitted.

Definition bounded_maps : Type := submodule_carrier is_bounded_map.
```

L9, L10. `‖f‖ = sup({0} ∪ {‖f x‖ : x ∈ X})`.

```coq
Lemma bounded_sup_set_bound (f : bounded_maps) : bound (cmap_sup_set nF f.1).
Admitted.

Definition bounded_sup_norm (f : bounded_maps) : R
  := (completeness (cmap_sup_set nF f.1) (bounded_sup_set_bound f)
        (tr (0; tr (inl idpath)))).1.
```

L11, L12. `‖f x‖ ≤ ‖f‖`, and `‖f‖` is the least non-negative bound.

```coq
Lemma bounded_sup_norm_ge (f : bounded_maps) (x : X) : nF (f.1 x) ≤ bounded_sup_norm f.
Admitted.

Lemma bounded_sup_norm_least (f : bounded_maps) (c : R) (hc : 0 ≤ c)
  (h : forall x, nF (f.1 x) ≤ c) : bounded_sup_norm f ≤ c.
Admitted.
```

L13 (F2). The sup norm is a norm on `b(X)`.

```coq
Global Instance isnormedmodule_bounded_maps
  : IsNormedModule bounded_maps abs bounded_sup_norm.
Admitted.
```

L14, L15. A continuous map on a compact metric space is bounded, and the
two sup norms agree.

```coq
Section SupAgree.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    {X : Type} (dX : X -> X -> R) `{!IsMetric dX}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar K F} (nF : F -> R) `{!IsNormedModule F abs nF}.

  #[local] Instance open_X : Open X := open_metric dX.

  Context (cX : IsCompact (⊤ : X -> HProp)).

Lemma is_bounded_cmap (f : CMap dX nF) : is_bounded_map X nF f.
Admitted.

Theorem sup_norm_bounded (f : CMap dX nF)
  : sup_norm abs dX nF cX f = bounded_sup_norm abs X nF (f : X -> F; is_bounded_cmap f).
Admitted.
```

(x3):

```coq
Section Ell1.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.
```

L16–L18. `ℓ¹`, a submodule of the sequences.

```coq
Definition is_ell1 (a : nat -> K) : Type
  := merely {l : R & infinite_sum (fun k => abs (a k)) l}.

Global Instance issubmodule_ell1 : IsSubmodule (R := K) is_ell1.
Admitted.

Definition ell1 : Type := submodule_carrier is_ell1.
```

L19–L21. The sum is unique, so the norm is data. `‖a‖₁ = Σ |a_k|`.

```coq
Global Instance ishprop_abs_sum (a : nat -> K)
  : IsHProp {l : R & infinite_sum (fun k => abs (a k)) l}.
Admitted.

Definition ell1_norm (a : ell1) : R
  := (Trunc_rec (n := -1) idmap a.2 : {l : R & infinite_sum (fun k => abs (a.1 k)) l}).1.

Lemma ell1_norm_sum (a : ell1) : infinite_sum (fun k => abs (a.1 k)) (ell1_norm a).
Admitted.
```

L22 (F3). A norm.

```coq
Global Instance isnormedmodule_ell1 : IsNormedModule ell1 abs ell1_norm.
Admitted.
```

L23, L24 (F4). Complete when the scalars are.

```coq
Global Instance iscomplete_ell1 `{!IsComplete (norm_dist abs)}
  : IsComplete (norm_dist ell1_norm).
Admitted.

Global Instance isbanachmodule_ell1 `{!IsComplete (norm_dist abs)}
  : IsBanachModule ell1 abs ell1_norm.
Admitted.
```

L25–L27. `ℓ¹ ⊆ b(ℕ)`, and the sup norm on `ℓ¹`.

```coq
Context `{!IsNormedModule K abs abs}.

Lemma is_bounded_ell1 (a : ell1) : is_bounded_map nat abs a.1.
Admitted.

Definition ell1_sup_norm (a : ell1) : R
  := bounded_sup_norm abs nat abs (a.1; is_bounded_ell1 a).

Global Instance isnormedmodule_ell1_sup : IsNormedModule ell1 abs ell1_sup_norm.
Admitted.
```

The real instance, found by instance search, outside the section:

```coq
Example isbanach_ell1_R `{Funext} : IsBanach (ell1 Rabs) (ell1_norm Rabs) := _.
```

(x4) F7. `ℓ¹` with the sup norm is not complete.

```coq
Theorem not_complete_ell1_sup `{Funext} : ~ IsComplete (norm_dist (ell1_sup_norm Rabs)).
Admitted.
```

(x5):

```coq
Section IntNorm.

  Context `{Funext}.
```

L28–L30. `C([0, 1])`, and `f` extended to `R` as a constant off `[0, 1]`.
The name `clamp_unit` is taken (`Numbers/ApproxIVTUnit`), hence L29's
name.

```coq
Definition c01 : Type := CMap (sub_dist Rdist (closed_interval 0 1)) Rabs.

Lemma clamp_unit_interval (x : R) : closed_interval 0 1 (clamp 0 1 x).
Admitted.

Definition c01_extend (f : c01) (x : R) : R := f (clamp 0 1 x; clamp_unit_interval x).
```

L31, L32. `|f|` is integrable on `[0, 1]`, and `‖f‖ = ∫₀¹ |f|`.

```coq
Lemma integrable_c01 (f : c01) : Riemann_integrable (fun x => Rabs (c01_extend f x)) 0 1.
Admitted.

Definition int_norm (f : c01) : R
  := RiemannInt (fun x => Rabs (c01_extend f x)) 0 1 (integrable_c01 f).
```

L33 (F5). A norm.

```coq
Global Instance isnormed_int_norm : IsNormed c01 int_norm.
Admitted.
```

F6. Not complete.

```coq
Theorem not_complete_int_norm : ~ IsComplete (norm_dist int_norm).
Admitted.
```

**Already in Quince.**

- `Functional/Normed`: `IsAbsValue`, `IsNormedModule`, `IsNormed`
  (`IsNormedModule V Rabs nrm`), `norm_dist`, `ismetric_norm_dist`,
  `normed_minus_split`, `IsBanachModule`, `IsBanach`.
  `Functional/NormedInstances`: `isnormed_Rabs`, `isbanach_Rabs`,
  `isnormedmodule_C_self`, `isbanachmodule_C_self`.
- `Functional/ContinuousMaps`: `CMap dX nF`, `cmap_sup_set` (any
  `f : X → F`; the set contains 0), `cmap_sup_set_le`, `sup_norm abs dX nF cX`,
  `sup_norm_ge`, `sup_norm_least`. `Functional/ContinuousMapsComplete`:
  `isbanachmodule_cmap`, `compact_c_interval`, `isbanach_c_interval`
  (both under `ExcludedMiddle`), `cmap_pointwise_cauchy`.
- `Topology/CompleteMetric`: `IsCauchy`, `IsComplete` (merely a limit),
  `lim_complete`, `lim_unique`, `cauchy_of_lim`, `ishprop_lim`.
- `Analysis/Series`: `infinite_sum`, `infinite_sum_unique`,
  `infinite_sum_plus`. `Analysis/AbsoluteSeries`: `sum_cv_compare`,
  `sum_cv_abs`, `sum_range_le_lim`, `infinite_sum_tail`, `cv_cauchy`,
  `partial_sums_dist_le`. `Analysis/CauchyComplete`: `R_complete`.
  `Analysis/HarmonicSeries`: `harmonic_series` (`cv_infty` of the partial
  sums of `1/(k+1)`).
- `Analysis/FiniteMax`: `fmax`, `fmax_ge`, `fmax_le`, `fmax_eq_0`.
  `Combinatorics/ListSum`: `sum_fin`. `Reals/Completeness`: the axiom
  `completeness`.
- `Analysis/Integral`: `RiemannInt`, `Riemann_integrable`,
  `RiemannInt_P_indep`. `Analysis/IntegralContinuous`:
  `continuity_implies_RiemannInt` (`ExcludedMiddle`).
  `Analysis/IntegralPositive`: `RiemannInt_nonneg_zero`.
  `Analysis/IntegralLinear`: `RiemannInt_plus`, `RiemannInt_scal`,
  `RiemannInt_le`. `Analysis/IntegralAdditive`: `RiemannInt_Chasles`.
- `Reals/MinMax`: `clamp`, `clamp_lo`, `clamp_hi`, `clamp_dist`.
  `Topology/CompactInterval`: `closed_interval`.
  `Topology/CompactSubspace`: `sub_dist`. `Algebra/Module`:
  `plus_pointwise`, `isleftmodule_pointwise`.
- To avoid: `Analysis/MonotoneConvergence`'s `growing_cv`, which needs
  `ExcludedMiddle`.

Quince lacks all of the row except 6.38's first bullet.

**Obstacles.** (x5) is under `ExcludedMiddle`, through
`continuity_implies_RiemannInt`. (x1)–(x4) need no classical axiom; (x3)'s
completeness goes through `R_complete`, as step 4 says. Pitfalls:

- "Instance search: missing or wrong instances". The scratch files needed
  `Topology` `Compact` for `IsCompact`, `Reals` `Dist` for `Rdist`,
  `FilterConstructions` for `eventually`, and HoTT's `Spaces.Nat.Core`
  for `≤` on `nat`. `Algebra/Module`'s pointwise scalar did not take
  `(R := K)`, so the sections write the scalar instance by hand as
  `fun c f x => scalar c (f x)`.
- "Notations", section "Names that clash", for L29's name.

**Split.**

- (x1) `Fⁿ`: L1–L5, F1; 6.34, first bullet, p. 163.
- (x2) `b(X)`: L6–L15, F2; 6.34, third bullet, p. 163. Row (a2b) reuses it.
- (x3) `ℓ¹`: L16–L27, F3, F4; 6.32, p. 161, 6.34, second bullet, p. 163,
  and 6.38, second bullet, p. 165. L25–L27 need (x2).
- (x4) F7; 6.39, second bullet, p. 165. Needs (x2) and (x3).
- (x5) `C([0, 1])`: L28–L33, F5, F6; 6.34, fourth bullet, p. 163, and 6.39,
  first bullet, p. 165. Independent of the others.

**Faults in the source.** None found. Axler gives no proofs to check;
the statements were read on the rendered pages.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
pp. 161, 165 (page text), pp. 163, 165 (rendered pages). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Normed spaces (a1c)

Short hint. Axler, *Measure, Integration & Real Analysis* (2020), gives a
complete proof of 6.41 on p. 166. A session can follow it. 6.40, on the
same page, defines `Σ g_k` as the limit of the partial sums.

**Statement.** 6.41, p. 166: a normed vector space `V` is a Banach space
if and only if `Σ_(k=1)^∞ g_k` converges for every sequence `g_k` in `V`
with `Σ_(k=1)^∞ ‖g_k‖ < ∞`. *Departures:* scalars are any `K` with an
absolute value, indices start at 0, and `sum_range g n` is
`g 0 + ⋯ + g (n − 1)`.

**Gaps in the book's proof.**

- The reverse direction passes to a subsequence whose consecutive
  differences have summable norms. To get one, pick for each `j` an index
  past which the distances are below `2^(−j)`. `IsCauchy` gives each such
  index merely, so picking the whole sequence of indices needs
  `HasTrChoice 0 nat`. F2 assumes it. Make the indices increasing by
  taking running maxima plus `j`. Then `sum_cv_compare` gives the
  summable norms.
- The proof cites Exercise 14 of section 6A, p. 154: a Cauchy sequence
  with a convergent subsequence converges. Quince has no metric-space
  form of it. `Analysis/SubsequenceLimit`'s `Un_cv_of_subseq` is a
  different statement, on `R` and under `ExcludedMiddle`. L1 supplies the
  missing form, and needs only `m ≤ φ m`.
- The forward direction needs no choice. `lim_complete` turns
  `IsComplete`'s mere limit into one.
- Checked: in the forward direction, for `k > j ≥ n`, the book bounds
  `‖g_(j+1) + ⋯ + g_k‖` by the tail `Σ_(m=n)^∞ ‖g_m‖`. This holds because
  `j + 1 > n`. No fault.

**Starting declarations.** `Topology/CompleteMetric` (`IsCauchy`,
`IsComplete`, `lim_complete`, `cauchy_of_lim`, `lim_unique`),
`Topology/MetricLimit` (`is_lim_sequence_metric_iff`),
`Functional/Normed` (`norm_dist`, `normed_minus_split`),
`Hierarchy/RangeSum` (`sum_range`), `Analysis/Series` (`infinite_sum`),
`Analysis/AbsoluteSeries` (`sum_cv_compare`, `partial_sums_dist_le`).

**Typechecked statements.**

```coq
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets Monoid Group Ring RangeSum
  Projective.
From Quince.Reals Require Import Axioms Derived Order Abs Dist Completeness Sum.
From Quince.Analysis Require Import Sequences Series.
From Quince.Algebra Require Import Module ModuleHom Submodule.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit CompleteMetric.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear ContinuousMaps.

Local Open Scope hierarchy_scope.
```

L1. A Cauchy sequence with a convergent subsequence converges (Exercise
6A.14).

```coq
Lemma lim_of_cauchy_subseq {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (u : nat -> X) (c : IsCauchy d u) (phi : nat -> nat) (hphi : forall m, (m <= phi m)%nat)
  (x : X) (l : @is_lim _ _ (open_metric d) (fun m => u (phi m)) eventually x)
  : @is_lim _ _ (open_metric d) u eventually x.
Admitted.
```

```coq
Section AbsSeries.

  Context `{Funext} {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar K V} (nrm : V -> R)
    `{!IsNormedModule V abs nrm}.

  #[local] Instance open_V : Open V := open_metric (norm_dist nrm).
```

L2. `‖g₀ + ⋯ + g_(n−1)‖ ≤ ‖g₀‖ + ⋯ + ‖g_(n−1)‖`.

```coq
Lemma normed_sum_range_le (g : nat -> V) (n : nat)
  : nrm (sum_range g n) ≤ sum_range (fun k => nrm (g k)) n.
Admitted.
```

F1, F2, F3. 6.41: the forward direction, the reverse direction, and the
equivalence.

```coq
Theorem abs_series_lim `{!IsComplete (norm_dist nrm)} (g : nat -> V) (l : R)
  (h : infinite_sum (fun k => nrm (g k)) l)
  : {s : V & is_lim (sum_range g) eventually s}.
Admitted.

Theorem complete_of_abs_series `{HasTrChoice 0 nat}
  (h : forall (g : nat -> V) (l : R), infinite_sum (fun k => nrm (g k)) l
       -> merely {s : V & is_lim (sum_range g) eventually s})
  : IsComplete (norm_dist nrm).
Admitted.

Corollary complete_iff_abs_series `{HasTrChoice 0 nat}
  : IsComplete (norm_dist nrm)
    <-> (forall (g : nat -> V) (l : R), infinite_sum (fun k => nrm (g k)) l
         -> merely {s : V & is_lim (sum_range g) eventually s}).
Admitted.
```

**Split.** One session: L1, L2, F1–F3; 6.40–6.41, p. 166, and Exercise
6A.14, p. 154.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
p. 166 (rendered pages), p. 154 (page text). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Normed spaces (a2b)

**Statements.** Axler, *Measure, Integration & Real Analysis* (2020),
Example 6.45, p. 168. Bounded linear maps are 6.43, p. 167. Let `V` be the
sequences `(a₁, a₂, …)` in `F` with `a_k = 0` for all but finitely many
`k`, normed by `‖a‖∞ = max_k |a_k|`. Define
`T(a₁, a₂, a₃, …) = (a₁, 2a₂, 3a₃, …)`.

- F1. `T` is linear.
- F2. `T` is not bounded.

*Departures:* real scalars (`Rabs`). Indices start at 0, so
`(T a)_k = (k+1) a_k`. `V` is a submodule of (a1b)'s `b(ℕ)`, normed by
its sup norm, which equals Axler's max on finitely supported sequences.
That equality is not stated and is not needed. Axler gives no proof
("as you should verify"), so the route below is written here.

**Route.**

1. `V` is the finitely supported members of `b(ℕ)` (L1–L5). Build it after
   (a1b)'s (x2), which supplies `bounded_maps` and `bounded_sup_norm`. If
   this row lands first, it defines them and (x2) reuses them.
2. `T` is well defined: if `a_k = 0` for `k ≥ N`, then
   `|(k+1) a_k| ≤ N ‖a‖`, and `T a` vanishes from `N` on (L6, L7). `T` is
   linear pointwise (L9).
3. The unit sequence `e_j` has norm 1, by `bounded_sup_norm_ge` at `j` and
   `bounded_sup_norm_least` at 1. `T e_j = (j+1) e_j`, and the paths in
   the truncated components are trivial (L10–L13).
4. F2: `IsBoundedLinear` gives merely `c ≥ 0` with `‖T v‖ ≤ c ‖v‖`. Take
   `j` with `c < INR j` from `archimedes`. Then
   `‖T e_j‖ = (j+1) ‖e_j‖ = j + 1 > c`, a contradiction. The goal is a
   negation, so the truncation can be eliminated.

Tested by hand: `e₂ = (0, 0, 1, 0, …)` has `T e₂ = (0, 0, 3, 0, …)`, so the
ratio `‖T e₂‖ / ‖e₂‖ = 3`, and it grows without bound in `j`. The
computation rule `c00_weight_at` is checked by `idpath` below.

**Lemmas in build order.** The (x2) block of (a1b) is restated in the
scratch file. Here it is used through `bounded_maps nat Rabs`:

```coq
Section Weight.

  Context `{Funext}.

  Local Notation bseq := (bounded_maps nat Rabs).
```

L1–L3. Finitely supported, a submodule, and `V` as a carrier.

```coq
Definition finitely_supported (f : bseq) : Type
  := merely {N : nat & forall k, (N <= k)%nat -> f.1 k = 0}.

Global Instance issubmodule_finitely_supported : IsSubmodule (R := R) finitely_supported.
Admitted.

Definition c00 : Type := submodule_carrier finitely_supported.
```

L4, L5. The sup norm of `b(ℕ)` on `V`.

```coq
Definition c00_norm (a : c00) : R := bounded_sup_norm Rabs nat Rabs a.1.

Global Instance isnormed_c00 : IsNormed c00 c00_norm.
Admitted.
```

L6–L8. `k ↦ (k+1) a_k` is bounded and finitely supported, and `T`, with
its computation rule.

```coq
Lemma weight_bounded (a : c00) : is_bounded_map nat Rabs (fun k => INR (S k) * a.1.1 k).
Admitted.

Lemma weight_supported (a : c00)
  : finitely_supported ((fun k => INR (S k) * a.1.1 k); weight_bounded a).
Admitted.

Definition c00_weight (a : c00) : c00
  := (((fun k => INR (S k) * a.1.1 k); weight_bounded a); weight_supported a).

Example c00_weight_at (a : c00) (k : nat) : (c00_weight a).1.1 k = INR (S k) * a.1.1 k
  := idpath.
```

L9 (F1). `T` is linear.

```coq
Global Instance ismodulehom_c00_weight : IsModuleHom (R := R) c00_weight.
Admitted.
```

L10–L13. `e_j`, its entries, `‖e_j‖ = 1`, and `T e_j = (j+1) e_j`.

```coq
Definition c00_unit (j : nat) : c00.
Admitted.

Lemma c00_unit_at (j k : nat) : (c00_unit j).1.1 k = if dec_paths j k then 1 else 0.
Admitted.

Lemma c00_norm_unit (j : nat) : c00_norm (c00_unit j) = 1.
Admitted.

Lemma c00_weight_unit (j : nat) : c00_weight (c00_unit j) = scalar (INR (S j)) (c00_unit j).
Admitted.
```

F2. `T` is not bounded.

```coq
Theorem c00_weight_unbounded : ~ IsBoundedLinear c00_norm c00_norm c00_weight.
Admitted.
```

**Already in Quince.** `Functional/BoundedLinear`: `IsBoundedLinear nE nF A`
(fields `bounded_hom` and `bounded_const`, the latter
`merely {c & prod (0 ≤ c) (forall v, nF (A v) ≤ c * nE v)}`).
`Functional/Normed`: `IsNormed`. `Reals/Axioms`: `INR`, `archimedes`. The
rest comes from (a1b)'s (x2), which is proposed. Quince lacks any
unbounded linear map.

**Obstacles.** Nothing classical. `c00_unit` decides `j = k` on `nat`.
Row (a2) is present.

**Split.** One session, after (a1b)'s (x2): L1–L13, F1, F2; 6.45,
p. 168, with 6.43, p. 167.

**Faults in the source.** None found.

**Checked against.** Axler, *Measure, Integration & Real Analysis* (2020),
p. 168 (rendered pages), p. 167 (page text). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Normed spaces (b)

**Statements.**

- Wang, 1.2, pp. 2–3: a `k`-linear map `f` is continuous exactly when
  `|f(x₁, …, x_k)| ≤ C |x₁| ⋯ |x_k|` for some `C`; its norm is defined
  as for linear maps; `φ ↦ f_φ`, `f_φ(x₁, …, x_k) = φ(x₁)(x₂, …, x_k)`,
  is a bijective linear map `L(E₁, L(E₂, …, E_k; G)) → L(E₁, …, E_k; G)`,
  and its Exercise 4 says it preserves the norm. Wang's 1.1, p. 2,
  Exercise 1: `L(E, F)` is Banach when `F` is.
- Lebl, 8.2, p. 32, Exercise 8.2.12: for a finite-dimensional normed
  space with basis `x₁, …, x_n`, `c ↦ ‖Σ cⱼ xⱼ‖` is continuous on `R`ⁿ,
  and bounded above and below by positive numbers on the Euclidean unit
  sphere; part (d), with Proposition 8.2.4, p. 22: every linear map out
  of a finite-dimensional normed space is bounded.
- Lebl, p. 33, Exercise 8.2.13: `m ‖c‖ ≤ ‖Σ cⱼ xⱼ‖ ≤ M ‖c‖` with
  `m, M > 0`; any two norms on a finite-dimensional space are
  equivalent, and give the same open sets.
- The row's Dieudonné, chapter V ("Normed spaces"; the title from the
  table of contents only), was not read.

**Route.**

1. Bounded multilinear maps refine `Tensor/Multilinear.IsMultilinear`
   with a constant, as section 23's hint proposed, now over any `K`.
   Their norm is a supremum by `completeness`, as for `op_norm`, and
   `BoundedMultilinear k` is a normed space, complete when `F` is.
2. Currying takes the last argument, because `Tensor/MultilinearExpand`'s
   `fin_snoc vs x` puts `x` last and section 23's derivative towers use it:
   `ml_curry Q x vs = Q (fin_snoc vs x)`. Wang curries the first argument;
   the two differ by a permutation of the arguments, and the last is
   cheaper here.
3. The curried map is bounded linear into `BoundedMultilinear k` with
   the same norm (Wang's Exercise 4): `≤` from `ml_norm_le`, `≥` by
   taking the supremum in two stages. `ml_uncurry` inverts it.
4. A positive continuous function on a compact set has a positive lower
   bound, with no choice and no attained minimum: the open sets
   `{x | f x > 1/(n+1)}` cover the set, a finite subcover has a largest
   index, and its reciprocal is the bound. This replaces Lebl's
   extreme-value step, since Quince has no attained minimum on a compact
   set of `R`ⁿ.
5. All norms on `R`ⁿ are equivalent to the Euclidean norm: the upper
   bound `nrm v ≤ (Σ nrm eⱼ) · ‖v‖` by the triangle inequality and
   `|vⱼ| ≤ ‖v‖` (`Hilbert.coord_le_norm`); so `nrm` is continuous for the
   Euclidean metric; the unit sphere is compact by
   `EuclideanCompact.heine_borel_euclid`; step 4 gives the lower bound.
   Any two norms are then equivalent, and every norm on `R`ⁿ is complete
   because the Euclidean one is (`iscomplete_dot`).
6. A space with a basis `vs` (independent and spanning,
   `LinearAlgebra/VectorSpace`) is isomorphic to `R`ⁿ by
   `Algebra/FreeModuleRec.fvec_rec`;
   transporting the norm gives completeness and the boundedness of every
   linear map out of it (Lebl's Proposition 8.2.4 in general).

**Lemmas in build order.**

```coq
(* proposed shape; section 23's, over any K *)
Class IsBoundedMultilinear {K E F : Type} `{Plus E, Scalar K E} `{Plus F, Scalar K F}
  (nE : E -> R) (nF : F -> R) {k : nat} (Q : (Fin k -> E) -> F) := {
  bml_multilinear :: IsMultilinear (R := K) (M := fun _ => E) Q ;
  bml_const : merely {c : R & prod (0 ≤ c)
    (forall vs, nF (Q vs) ≤ c * prod_fin k (fun i => nE (vs i)))} }.

(* in a section over K, IsCommutativeRing K, IsAbsValue abs,
   IsNormedModule E abs nE, IsNormedModule F abs nF *)
Definition ml_set {k : nat} (Q : (Fin k -> E) -> F) : R -> HProp
  := fun r => Build_HProp (merely {vs : Fin k -> E &
       prod (forall i, nE (vs i) ≤ 1) (r = nF (Q vs))}).
Lemma ml_set_bound {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q}
  : bound (ml_set Q).
Lemma ml_set_inhabited {k : nat} (Q : (Fin k -> E) -> F) : merely {r : R & ml_set Q r}.
Definition ml_norm {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q} : R
  := (completeness (ml_set Q) (ml_set_bound Q) (ml_set_inhabited Q)).1.
Lemma ml_norm_le {k : nat} (Q : (Fin k -> E) -> F) `{!IsBoundedMultilinear nE nF Q}
  (vs : Fin k -> E) : nF (Q vs) ≤ ml_norm Q * prod_fin k (fun i => nE (vs i)).
(* proposed shape *)
Record BoundedMultilinear (k : nat) := {
  bml_map :> (Fin k -> E) -> F ;
  bml_bounded :: IsBoundedMultilinear nE nF bml_map }.
Definition bml_norm {k : nat} (Q : BoundedMultilinear k) : R := ml_norm Q.
Global Instance isboundedmultilinear_plus {k : nat} (Q P : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} `{!IsBoundedMultilinear nE nF P}
  : IsBoundedMultilinear nE nF (fun vs => Q vs + P vs).
Global Instance isboundedmultilinear_scalar {k : nat} (c : K) (Q : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} : IsBoundedMultilinear nE nF (fun vs => scalar c (Q vs)).
Global Instance isboundedmultilinear_zero {k : nat}
  : IsBoundedMultilinear (K := K) (k := k) nE nF (fun _ => 0).
Lemma isboundedmultilinear_neg {k : nat} (Q : (Fin k -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} : IsBoundedMultilinear nE nF (fun vs => - Q vs).
(* plus_bml, zero_bml, neg_bml, scalar_bml as for BoundedLinear *)
Global Instance isnormedmodule_bml `{Funext} {k : nat}
  : IsNormedModule (BoundedMultilinear k) abs bml_norm.
Theorem iscomplete_bml `{Funext} {k : nat} `{!IsComplete (norm_dist nF)}
  : IsComplete (norm_dist (bml_norm (k := k))).

Definition ml_curry {k : nat} (Q : (Fin (S k) -> E) -> F) (x : E) : (Fin k -> E) -> F
  := fun vs => Q (fin_snoc vs x).
Global Instance isboundedmultilinear_curry {k : nat} (Q : (Fin (S k) -> E) -> F)
  `{!IsBoundedMultilinear nE nF Q} (x : E) : IsBoundedMultilinear nE nF (ml_curry Q x).
Definition bml_curry {k : nat} (Q : BoundedMultilinear (S k)) (x : E) : BoundedMultilinear k
  := Build_BoundedMultilinear k (ml_curry Q x) _.
Global Instance isboundedlinear_bml_curry {k : nat} (Q : BoundedMultilinear (S k))
  : IsBoundedLinear nE bml_norm (bml_curry Q).
Theorem op_norm_bml_curry {k : nat} (Q : BoundedMultilinear (S k))
  : op_norm abs nE bml_norm (bml_curry Q) = bml_norm Q.
Definition ml_uncurry {k : nat} (L : E -> BoundedMultilinear k) : (Fin (S k) -> E) -> F
  := fun vs => L (vs (inr tt)) (fun i => vs (inl i)).
Global Instance isboundedmultilinear_uncurry {k : nat}
  (L : E -> BoundedMultilinear k) `{!IsBoundedLinear nE bml_norm L}
  : IsBoundedMultilinear nE nF (ml_uncurry L).
Lemma ml_uncurry_curry {k : nat} (Q : BoundedMultilinear (S k)) (vs : Fin (S k) -> E)
  : ml_uncurry (bml_curry Q) vs = Q vs.
Lemma ml_curry_uncurry {k : nat} (L : E -> BoundedMultilinear k) `{!IsBoundedLinear nE bml_norm L}
  (x : E) (vs : Fin k -> E) : ml_curry (ml_uncurry L) x vs = L x vs.

(* finite-dimensional spaces, over R *)
Lemma compact_pos_lower `{Funext} {X : Type} `{Open X} (C : X -> HProp) (cC : IsCompact C)
  (f : X -> R) (cf : @IsContinuous X R _ open_R f) (hp : forall x, C x -> 0 < f x)
  : merely {m : R & prod (0 < m) (forall x, C x -> m ≤ f x)}.
(* in a section over Funext and n; local Open (fvec n) := open_metric (inner_dist dot) *)
Definition unit_sphere : fvec (R := R) n -> HProp
  := fun v => Build_HProp (inner_norm dot v = 1).
Lemma compact_unit_sphere `{ExcludedMiddle} : IsCompact unit_sphere.
(* and a norm nrm with IsNormed (fvec n) nrm *)
Lemma norm_le_euclid : merely {M : R & prod (0 ≤ M) (forall v, nrm v ≤ M * inner_norm dot v)}.
Lemma continuous_norm_euclid : @IsContinuous _ R _ open_R nrm.
Theorem norm_equiv_euclid `{ExcludedMiddle}
  : merely {m : R & {M : R & prod (prod (0 < m) (0 < M))
      (forall v, prod (m * inner_norm dot v ≤ nrm v) (nrm v ≤ M * inner_norm dot v))}}.
Theorem norm_equiv `{ExcludedMiddle} (nrm' : fvec (R := R) n -> R)
  `{!IsNormed (fvec (R := R) n) nrm'}
  : merely {m : R & {M : R & prod (prod (0 < m) (0 < M))
      (forall v, prod (m * nrm v ≤ nrm' v) (nrm' v ≤ M * nrm v))}}.
Theorem iscomplete_fvec_norm `{ExcludedMiddle} : IsComplete (norm_dist nrm).
(* in a section over Funext, ExcludedMiddle, IsNormed V nV, IsNormed W nW, and a basis
   vs : Fin n -> V with li : lin_indep (R := R) vs, sp : forall v, span (R := R) vs v *)
Theorem iscomplete_finite_dim : IsComplete (norm_dist nV).
Theorem isboundedlinear_finite_dim (A : V -> W) `{!IsModuleHom (R := R) A}
  : IsBoundedLinear nV nW A.
```

**Already in Quince.**

- `Tensor/Multilinear`: `IsMultilinear`, `multilinear_zero`, over `Hierarchy/Update`'s `update`;
  `Hierarchy/FinSnoc`: `fin_snoc`, `fin_snoc_eta`;
  `LinearAlgebra/PermSum.prod_fin`.
- `Topology/EuclideanCompact.heine_borel_euclid` (under `Funext` and
  `ExcludedMiddle`) and `inner_dist_le_sup`; `Topology/Compact.IsCompact`;
  `Topology/RealContinuous.open_lt` and `continuous_real_*`, for step 4.
- `Topology/Hilbert.coord_le_norm`, `iscomplete_dot`, `ishilbert_dot`.
- `LinearAlgebra/VectorSpace`: `span`, `lin_indep`, `span_fbasis`,
  `lin_indep_fbasis`; `Algebra/FreeModuleRec.fvec_rec`.
- `Analysis/FrechetDerivative` and `VectorBounds` hold the `R`ⁿ bound
  `|L h|² ≤ K |h|²` for matrices; `isboundedlinear_finite_dim` is its
  general form.

**Obstacles.**

- The row names section 12's compact metric spaces row (absent) as a
  prerequisite. The route uses only Heine–Borel for `R`ⁿ, which is
  present (`Topology/EuclideanCompact`), and the lower bound of step 4,
  which is a lemma of this node; the compact metric spaces row is not
  needed, and the corrected row says so.
- `heine_borel_euclid` takes `ExcludedMiddle`, so norm equivalence does
  too; Bishop's school proves it constructively, but that route is not
  read here.
- `fin_snoc` (Hierarchy/FinSnoc) takes no `Funext`; its eta law
  `fin_snoc_eta` does.
- The dependency on section 16 is `IsMultilinear` over a constant family
  of modules `M := fun _ => E`; Wang's spaces may differ (`E₁, …, E_k`),
  which section 23 does not need. State the general family only if a
  later row needs it.

**Split.** (b1) bounded multilinear maps, their norm and completeness;
(b2) currying and its isometry; (b3) step 4, norm equivalence on `R`ⁿ and
completeness; (b4) spaces with a basis. (b1) and (b2) are section 23's
prerequisite for its higher derivatives; (b3) and (b4) are one batch.

**Checked against.** Wang, pp. 2–3 (text); Lebl, version 6.3, pp. 22
and 32–33 (text, and p. 33 rendered); step 4 is this hint's suggestion;
Dieudonné not read; the statements typechecked at `05b6a89`.

**Landed (b1), 2026-11-20.** `Functional/BoundedMultilinear`,
`BoundedMultilinearSpace`, `BoundedMultilinearComplete`. Departures from
the proposal above:

- `ml_set` is not the unit ball: it is `0` and the ratios
  `nF (Q vs) / ml_prod nE vs` at a positive product, as `op_set` is, since
  the unit-ball supremum is not the least bound over any `K` (OperatorNorm's
  header). `ml_prod nE vs` is `prod_fin k (fun i => nE (vs i))`.
- `ml_norm_le` at a product `0` uses the defining bound `c * 0`, so no
  argument is shown to be `0` and no zero-product lemma is needed.
- Multilinearity of a sum: the goal is a β-redex
  `(fun vs => Q vs + P vs) (update vs i _)`, where `rewrite
  multilinear_plus` finds no subterm (pitfalls, `tactics-rewriting.md`);
  `ap011 plus` of the two laws works. For limits, `rewrite` with the law
  fully applied and its type ascribed works.
- Argument orders: `bml_le abs nE nF k Q vs`, but
  `bml_norm_nonneg nE nF k Q` and `bml_norm_least nE nF k Q` (no `abs`);
  `BoundedLinearComplete.norm_dist_zero abs nF x`.
- On `Fin 1`, `isboundedmultilinear_fin_one` reads a bounded linear map
  as a bounded multilinear one; `ml_prod nE vs` is `1 * nE (vs (inr tt))`
  by `change`.

**Landed (b2), 2026-11-20.** `Functional/BoundedMultilinearCurry`, as
proposed above, with the multilinearity from `Tensor/MultilinearExpand`
(`ismultilinear_fin_snoc_init`, `ismodulehom_fin_snoc_last`,
`ismultilinear_of_fin_snoc`); `ml_prod nE (fin_snoc vs x)` is
`ml_prod nE vs * nE x` by `change`. Bundled: `bml_curry_bl` into
`BoundedLinear K nE (bml_norm nE nF)`, `equiv_bml_curry`,
`ismodulehom_bml_curry_bl`, `bl_norm_bml_curry`. In
`path_bounded_linear abs nE nF A B h`, give `A` and `B`: with `_` the
coercion `bl_map ?A x` does not unify.

**Landed (b3a), 2026-11-20.** `Functional/NormEquivRn`. Departures from
the route above: step 4 is not needed, since
`Topology/CompactMin.compact_attains_min` gives an attained minimum on a
compact set of a metric space (under `ExcludedMiddle`); the unit sphere
`euclid_sphere` is compact by `heine_borel_euclid`, its closedness by
`open_metric_iff` and the reverse triangle inequality. An empty sphere
(`n = 0`) is handled by `LEM` on its inhabitation, not by cases on `n`.
The upper constant is `Σⱼ nrm eⱼ + 1`, so that it is positive. The map
row was split: (b3b), step 6 (spaces with a basis), is left.
Pitfall: `cbn in hk |- *` on a goal `preimage u (ball (norm_dist nrm) x e) k`
ran until the build was killed; `change` to the unfolded inequality works.

**Landed (b3b), 2026-11-20.** `Functional/NormFinBasis`. Departures from
step 6: the basis is not turned into an equivalence with `R`ⁿ. The norm
is pulled back along `fvec_rec` (`basis_norm`, a norm by independence),
and the coordinates `basis_coord` are taken out of `span`'s mere
existence, since independence makes them unique and `E` is a set. The
proofs pass the instance `isnormed_basis_norm hi` by name: it takes the
independence hypothesis, so instance search cannot find it. Writing
`normed_nonneg _` for the pulled-back norm made unification run until
the build was killed; give `(nrm := nE)` and the vector.

## Hahn–Banach (a)

**Statements.**

- Axler, 6.63 (Extension Lemma), p. 178: on a real normed space, a
  bounded functional `ψ` on a subspace `U` extends to `U + Rh`, for
  `h ∉ U`, with the same norm. The value `c` at `h` must lie between
  `sup_f (−‖ψ‖ ‖f + h‖ − ψ f)` and `inf_f (‖ψ‖ ‖f + h‖ − ψ f)`, which
  6.66 shows to be ordered.
- Axler, 6.69 (Hahn–Banach), p. 179: a bounded functional on a subspace
  of a normed space extends to the whole space with the same norm. The
  proof uses Zorn's lemma for `F = R`, and the real part for `F = C`.
- nLab, "Hahn-Banach theorem", foundational issues: for separable
  spaces, with a continuous bound, the theorem holds constructively from
  dependent choice; the full theorem follows from the ultrafilter
  theorem.
- Bishop and Bridges, chapter 7, the row's constructive source, was not
  read.

**Route.** Under `ExcludedMiddle` the separable case needs no choice at
all; this route is this hint's, assembled from Axler's lemma.

1. Represent a functional on a subspace `U` as a total map that is
   linear on `U` and dominated there by `c · nrm` (`linear_on`,
   `dominated_on`), so extensions compare as maps on `V`.
2. One step (Axler 6.63): take the value at `h` to be the supremum of
   Axler's lower bounds, which `completeness` returns as data. Decide
   whether `h ∈ U` by `ExcludedMiddle`; if not, the decomposition
   `u + a h` is unique, so `a` is data too.
3. Along a dense sequence `s` (the separability witness, untruncated
   because the goal is a proposition): extend from `U` to
   `U + span(s₀, …, s_{n−1})` by recursion on `n`. Each step is
   determined, so the sequence of extensions is a definition, not a
   choice; later extensions agree with earlier ones.
4. The union `W` of these subspaces is dense, and the extension is
   `c`-Lipschitz on it. Extend to `V` by the McShane formula
   `Φ v = sup_{w ∈ W} (φ w − c ‖w − v‖)`, again a supremum, so no
   approximating sequence is chosen. `Φ` agrees with `φ` on `W`, is
   `c`-Lipschitz, and is linear because it is linear on a dense set
   and continuous.
5. The theorem: `Φ` extends `ψ` and `|Φ v| ≤ c ‖v‖`.

**Lemmas in build order.**

```coq
(* proposed shape *)
Definition IsSeparable {X : Type} (d : X -> X -> R) : Type
  := merely {s : nat -> X & forall (x : X) (e : R), 0 < e -> merely {n : nat & d x (s n) < e}}.

(* in a section over Funext, IsNormed V nrm, c with 0 ≤ c *)
Definition linear_on (U : V -> HProp) (phi : V -> R) : Type
  := forall (a b : R) (u v : V), U u -> U v
     -> phi (scalar a u + scalar b v) = a * phi u + b * phi v.
Definition dominated_on (U : V -> HProp) (phi : V -> R) : Type
  := forall u, U u -> Rabs (phi u) ≤ c * nrm u.
Definition add_line (U : V -> HProp) (h : V) : V -> HProp
  := fun v => Build_HProp (merely {u : V & {a : R & prod (U u) (v = u + scalar a h)}}).
Lemma issubmodule_add_line (U : V -> HProp) `{!IsSubmodule (R := R) U} (h : V)
  : IsSubmodule (R := R) (add_line U h).
Lemma add_line_incl (U : V -> HProp) (h u : V) (hu : U u) : add_line U h u.
Lemma extension_constant (U : V -> HProp) `{!IsSubmodule (R := R) U} (phi : V -> R)
  (lp : linear_on U phi) (dp : dominated_on U phi) (h : V)
  : {a : R & forall u, U u -> Rabs (phi u + a) ≤ c * nrm (u + h)}.
Definition extend_line `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (h : V)
  : {phi' : V -> R & prod (prod (linear_on (add_line U h) phi') (dominated_on (add_line U h) phi'))
      (forall u, U u -> phi' u = phi u)}.
Fixpoint span_seq (U : V -> HProp) (s : nat -> V) (n : nat) : V -> HProp
  := match n with
     | O => U
     | S m => add_line (span_seq U s m) (s m)
     end.
Global Instance issubmodule_span_seq (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (s : nat -> V) (n : nat) : IsSubmodule (R := R) (span_seq U s n).
Definition extend_seq `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (s : nat -> V) (n : nat)
  : {phi' : V -> R & prod (prod (linear_on (span_seq U s n) phi')
      (dominated_on (span_seq U s n) phi')) (forall u, U u -> phi' u = phi u)}.
Lemma extend_seq_agree `{ExcludedMiddle} (U : V -> HProp) `{!IsSubmodule (R := R) U}
  (phi : V -> R) (lp : linear_on U phi) (dp : dominated_on U phi) (s : nat -> V)
  (m n : nat) (hmn : (m <= n)%nat) (v : V) (hv : span_seq U s m v)
  : (extend_seq U phi lp dp s n).1 v = (extend_seq U phi lp dp s m).1 v.
Definition mcshane_set (W : V -> HProp) (phi : V -> R) (v : V) : R -> HProp
  := fun r => Build_HProp (merely {u : V & prod (W u) (r = phi u - c * nrm (u - v))}).
Lemma mcshane_bound (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v : V) : bound (mcshane_set W phi v).
Lemma mcshane_inhabited (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R) (v : V)
  : merely {r : R & mcshane_set W phi v r}.
Definition mcshane (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v : V) : R
  := (completeness (mcshane_set W phi v) (mcshane_bound W phi lp dp v)
        (mcshane_inhabited W phi v)).1.
Lemma mcshane_on (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (w : V) (hw : W w)
  : mcshane W phi lp dp w = phi w.
Lemma mcshane_lipschitz (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi) (v w : V)
  : Rabs (mcshane W phi lp dp v - mcshane W phi lp dp w) ≤ c * nrm (v - w).
Theorem mcshane_linear (W : V -> HProp) `{!IsSubmodule (R := R) W} (phi : V -> R)
  (lp : linear_on W phi) (dp : dominated_on W phi)
  (dW : forall (v : V) (e : R), 0 < e -> merely {w : V & prod (W w) (nrm (v - w) < e)})
  : IsModuleHom (R := R) (mcshane W phi lp dp).
Theorem hahn_banach_separable `{ExcludedMiddle} (sep : IsSeparable (norm_dist nrm))
  (U : V -> HProp) `{!IsSubmodule (R := R) U} (psi : submodule_carrier U -> R)
  `{!IsModuleHom (R := R) psi} (hb : forall u : submodule_carrier U, Rabs (psi u) ≤ c * nrm u.1)
  : merely {phi : V -> R & prod (prod (IsModuleHom (R := R) phi)
      (forall u : submodule_carrier U, phi u.1 = psi u)) (forall v, Rabs (phi v) ≤ c * nrm v)}.
```

**Already in Quince.**

- `Algebra/Submodule`: `IsSubmodule`, `submodule_carrier` with its module
  instances, `issubmodule_criterion`, `issubmodule_sum`.
- `Reals/Completeness.completeness`, for steps 2 and 4.
- `Topology/LinearFunctional.kernel_hprop` and `closed_kernel`;
  `Topology/Riesz.riesz` is the Hilbert-space case of the theorem, with
  `ExcludedMiddle` and `HasTrChoice 0 nat`.
- No separability notion exists (`grep` for `separable`).

**Obstacles.**

- The row says "with dependent choice". The route above takes
  `ExcludedMiddle` and no choice principle: every step picks a supremum
  or recurses deterministically. Dependent choice is what Bishop and
  Bridges need without excluded middle (from memory; the nLab page says
  the constructive proof uses dependent choice). The node's scope needs
  no change, but its hypothesis can be weaker than the row says; the
  planning session should state the theorem without `HasDependentChoice`
  if the route holds, and reword the node's name to match; the
  corrected row leaves the name alone.
- The bound is `c · nrm`, not the norm of `ψ`: stating it for any `c`
  avoids the operator norm on a subspace, and `op_norm_least` turns it
  into norm preservation.
- Step 2 builds a map defined by cases on `ExcludedMiddle`; such a map
  does not compute, so state its properties by lemmas, never by
  `idpath`.

**Split.** (a1) steps 1–2, one-step extension; (a2) steps 3–5. One
batch each.

**Landed (a1), 2026-11-20.** `Functional/HahnBanachStep`. Departures
from the proposed shapes:

- Subspaces are `U : V -> Type` with `IsSubmodule`, which already makes
  each `U v` a proposition, not `V -> HProp`.
- Every declaration of the step takes `0 ≤ c` (`hc`): without it, at
  `U = 0` no value at `h` exists.
- `extend_line` is the map `V -> R` (the value off `U + Rh` is `0`);
  `extend_line_linear`, `extend_line_dominated` and `extend_line_on`
  are its properties, and `extension_lemma` packages the three in the
  hint's sigma shape. Each takes the arguments
  `nrm c hc U phi lp dp h` in that order.
- The coordinates of `u + a h` come from `add_line_coord`, through
  `add_line_unique` (the coefficient of `h` is unique when `h ∉ U`).
- `Rabs`, and so `dominated_on`, need `ExcludedMiddle` and
  `Univalence`; the instance `IsAbsValue Rabs` is in
  `Functional/NormedInstances`.

For (a2), `extend_seq` recurses with `extend_line`, whose
`extend_line_on` gives `extend_seq_agree`.

**Landed (a2), 2026-11-20.** `Functional/McShane` (step 4) and
`Functional/HahnBanachSeparable` (steps 3 and 5). Departures from the
proposed shapes:

- No `IsSeparable`: the theorem takes `merely {s : nat -> V &
  IsDenseSeq (norm_dist nrm) s}`, with `Topology/Dense.IsDenseSeq`.
- `extend_seq_data` is the recursion, carrying linearity and the bound
  that the next `extend_line` consumes; `extend_seq` is its map.
  `extend_seq_agree` is stated as `extend_seq (k + m) v = extend_seq m
  v` for `v` in `span_seq U s m`, and `extend_seq_agree2` compares any
  two indices.
- The union `span_union U s` gets its own functional `extend_union`:
  the common value is a proposition (`ishprop_union_value`), so it is
  read off the mere index, and `LEM` gives `0` off the union.
- `mcshane` takes `0 ≤ c`; `mcshane_le` and `mcshane_ge` are the
  supremum's two properties, `mcshane_linear` takes the density
  hypothesis and proves `Φ (a v + b v') = a Φ v + b Φ v'` by
  `eq_zero_of_abs_le_mult`, and `mcshane_modulehom` is `IsModuleHom`.
- `hahn_banach_map s` is the extension along a given dense sequence,
  `hahn_banach_seq` its three properties, untruncated, and
  `hahn_banach_separable` the truncated theorem. The functional on `U`
  stays a total map linear and dominated on `U`, as in (a1); no form
  over `submodule_carrier U` was added.

**Checked against.** Axler, pp. 178–179 (text); nLab "Hahn-Banach
theorem" (source); the choice-free route is this hint's suggestion;
Bishop and Bridges not read; the statements typechecked at `05b6a89`.

## Hahn–Banach (b)

**Statements.** The extension theorem of Hahn–Banach (a), Axler 6.69,
for any real normed space, under section 12's prime filter class. The
row's Luxemburg (1962) and Pincus (1974) were not read; that the theorem
follows from the Boolean prime ideal theorem and is strictly weaker is
from the row and from memory.

**Route.** This route is from memory of the ultrafilter proof, adapted
so that the limit is a supremum.

1. For a finite list `l` of vectors, extend `ψ` to `U + span l` by
   finitely many steps of (a)'s `extend_line`; no choice.
2. Let `E_l` be the set of maps `V → R` that are linear and dominated on
   `U + span l` and extend `ψ`. Each is inhabited, and a finite meet
   `E_{l₁} ⊓ ⋯ ⊓ E_{l_k}` contains `E_{l₁ ++ ⋯ ++ l_k}`, so no finite
   meet is `⊥`.
3. Section 12's `HasPrimeFilters` on the subsets of `V → R` gives a
   lattice homomorphism `h` into `Bool` sending every `E_l` to `true`:
   an ultrafilter on the candidate maps.
4. The limit along `h` at `v` is `sup {t | h {φ | t ≤ φ v} = true}`,
   data by `completeness` (bounded by `c ‖v‖`, since `E_[v]` forces
   `|φ v| ≤ c ‖v‖`). For every `ε > 0`, the set of maps within `ε` of
   it is sent to `true`.
5. Linearity, the bound and the extension pass to the limit, because
   each is a condition at finitely many vectors that holds on some
   `E_l`, and `h` preserves finite meets.

**Lemmas in build order.**

```coq
(* section 12's proposed shapes (the Stone hint), reused unchanged *)
Class IsBoundedLatticeHom {A B : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} (f : A -> B) := {
  hom_meet : forall x y, f (x ⊓ y) = f x ⊓ f y ;
  hom_join : forall x y, f (x ⊔ y) = f x ⊔ f y ;
  hom_top : f ⊤ = ⊤ ;
  hom_bot : f ⊥ = ⊥ }.
Fixpoint list_meet {B I : Type} `{Meet B, Top B} (c : I -> B) (l : list I) : B
  := match l with
     | nil => ⊤
     | i :: l => c i ⊓ list_meet c l
     end.
Class HasPrimeFilters (B : Type) `{Meet B, Join B, Top B, Bot B} :=
  prime_filter_above : forall (I : Type) (c : I -> B), (forall l : list I, list_meet c l <> ⊥)
    -> merely {h : B -> Bool & (IsBoundedLatticeHom h * forall i, h (c i) = true)%type}.
Global Instance isbooleanalgebra_subset `{ExcludedMiddle} `{Univalence} (X : Type)
  : IsBooleanAlgebra (X -> HProp).

(* in a section over Univalence, ExcludedMiddle, IsNormed V nrm, c, U a submodule,
   psi : submodule_carrier U -> R linear with |psi u| ≤ c * nrm u.1 *)
Fixpoint span_list (l : list V) : V -> HProp
  := match l with
     | nil => U
     | h :: l => add_line (span_list l) h
     end.
Definition extension_set (l : list V) : (V -> R) -> HProp
  := fun phi => Build_HProp (merely (prod (prod (linear_on (span_list l) phi)
       (dominated_on nrm c (span_list l) phi)) (forall u : submodule_carrier U, phi u.1 = psi u))).
Lemma extension_set_inhabited (l : list V) : merely {phi : V -> R & extension_set l phi}.
Lemma extension_set_meet (ls : list (list V)) : list_meet extension_set ls <> ⊥.
(* with HasPrimeFilters ((V -> R) -> HProp) *)
Definition ultra_set (h : ((V -> R) -> HProp) -> Bool) (v : V) : R -> HProp
  := fun t => Build_HProp (h (fun phi => Build_HProp (t ≤ phi v)) = true).
Lemma ultra_set_bound (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : bound (ultra_set h v).
Lemma ultra_set_inhabited (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : merely {t : R & ultra_set h v t}.
Definition ultra_limit (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) : R
  := (completeness (ultra_set h v) (ultra_set_bound h hE v) (ultra_set_inhabited h hE v)).1.
Lemma ultra_limit_near (h : ((V -> R) -> HProp) -> Bool) `{!IsBoundedLatticeHom h}
  (hE : forall l, h (extension_set l) = true) (v : V) (e : R) (he : 0 < e)
  : h (fun phi => Build_HProp (Rabs (phi v - ultra_limit h hE v) < e)) = true.
Theorem hahn_banach_prime
  : merely {phi : V -> R & prod (prod (IsModuleHom (R := R) phi)
      (forall u : submodule_carrier U, phi u.1 = psi u)) (forall v, Rabs (phi v) ≤ c * nrm v)}.
```

**Already in Quince.**

- `Hierarchy/Subsets`: `meet_subset`, `join_subset`, `top_subset`,
  `bot_subset`, the operations `HasPrimeFilters` needs on
  `(V → R) → HProp`; `Hierarchy/BooleanAlgebra` for `compl`.
- Everything of Hahn–Banach (a) except the separability steps.

**Obstacles.**

- `HasPrimeFilters` and `isbooleanalgebra_subset` are section 12's
  proposed shapes (Stone's representation theorem, parts (a) and (c));
  this node waits for that class, so the corrected row names it as a
  prerequisite. Section 12's hint already asks that the class be defined
  once where both rows can import it.
- The family is indexed by `list V`, an index type the class quantifies
  over; section 12's former hint (`git show
  298414b:docs/hints/12-topology.md`) asked to check such
  instantiations, and this is one.
- `Univalence` enters through `isbooleanalgebra_subset`; step 5 needs
  only `h`'s preservation of meets and complements.
- The complex case (Axler 6.69, second half) applies this to the real
  part `Re ψ` and sets `φ f = Re-ext f − i · Re-ext (i f)`. The Banach
  algebra row needs it, to separate points of a complex Banach space.

**Split.** (b1) steps 1–2; (b2) steps 3–5; (b3) the complex case. One
batch each, after section 12's prime filter class.

**Landed (b1), 2026-11-20.** `Functional/HahnBanachFinite`. Departures
from the proposed shapes:

- As in (a1) and (a2), the functional on `U` is `phi : V -> R` with
  `linear_on U phi` and `dominated_on nrm c U phi`, not `psi` on
  `submodule_carrier U`; `extension_set l` asks agreement on `U`
  (`forall u, U u -> phi' u = phi u`). `span_list` takes `U` and
  returns `V -> Type`, a submodule by `issubmodule_span_list`.
- `extend_list_data` recurses like (a2)'s `extend_seq_data`;
  `extension_set_inhabited` is untruncated, its witness `extend_list`.
- `extension_set_meet` puts `extend_list (fold_right app nil ls)` in
  the meet, through `list_meet_extension_set` and
  `extension_set_restrict`.

For (b2), `prime_filter_above` takes `extension_set` and
`extension_set_meet` as they stand. The `(V -> R) -> HProp`
operations are `Hierarchy/Subsets`' instances.

**Landed (b2), 2026-11-20.** `Functional/HahnBanachPrime`. The row
was split again: (b2) the real case, (b3) the complex case. Departures
from the proposed shapes:

- `ultra_set` and `ultra_limit` take `h` and `hE` as above, with no
  `psi` on `submodule_carrier U` (as in (b1)); the instance argument
  `IsBoundedLatticeHom h` is a section variable.
- Step 5 does not use complements of the Boolean algebra, so
  `isbooleanalgebra_subset` was not needed (it was not searched for).
  The large sets' laws are `ultra_mono`, `ultra_meet`, `ultra_prop` (a
  constant set `{_ | P}` large gives `P`) and `ultra_cases` (a set or
  its `complement` is large), from the homomorphism's laws and
  excluded middle.
- Linearity is `ultra_limit_linear`, through McShane's
  `eq_zero_of_abs_le_mult`, which carries a spurious `c` and `0 ≤ c`.
- `hc : 0 ≤ c` is kept out of the section of `ultra_limit`: `linarith`
  uses every hypothesis in context, so with `hc` there it entered
  `ultra_set_bound` and made `ultra_limit` depend on it.

For (b3): a complex normed space, `IsNormedModule (K := C) V Cmod nrm`
(`Functional/NormedInstances` has the instance for `C` itself), has to
be read as a real one (scalars through `R → C`) before
`hahn_banach_prime` applies to `Re ∘ ψ`; then `φ f = Φ f − i Φ (i f)`
is complex linear, and `|φ f| ≤ c ‖f‖` needs a unit `w` with
`w φ f = |φ f|`. The prime filter hypothesis is then on the subsets of
`V → R` for the real reading.

**Landed (b3), 2026-11-20.** `Functional/HahnBanachComplex`. The
complex space is read as a real one by `scalar_real` (a real `r` acts
as `C_of_R r`), with `isleftmodule_real`, `isnormed_real` and
`issubmodule_real`. `ψ` is a map `V → C`, additive and `C`-homogeneous
on `U` (two hypotheses, not a complex `linear_on`). The bound needs no
unit `w`: Axler's `|φ f|² = Φ (conj (φ f) f)` holds as stated, since
`Re ∘ φ = Φ` (`re_complexify`), and the division by `|φ f|` is a case
split by `Rle_lt_dec` and `Rmult_le_reg_l`; it takes `0 ≤ c`.

**Checked against.** Axler, pp. 178–180 (text); the route is from
memory; Luxemburg and Pincus not read; the statements typechecked at
`05b6a89`.

## The uniform boundedness principle

**Statements.** Axler, section 6E:

- 6.86 (Principle of Uniform Boundedness), p. 190: `V` Banach, `W`
  normed, `𝒜` a family of bounded linear maps with
  `sup {‖Tf‖ : T ∈ 𝒜} < ∞` for each `f`; then `sup {‖T‖ : T ∈ 𝒜} < ∞`.
  The proof covers `V` by the closed sets
  `V_n = {f : ‖Tf‖ ≤ n for all T}`, gets a ball `B(h, r) ⊆ V_n` from
  Baire, and bounds `‖T‖ ≤ 2n/r`.
- 6.81 (Open Mapping Theorem), p. 186: a bounded linear map of a Banach
  space onto a Banach space maps open sets to open sets.
- 6.83 (Bounded Inverse Theorem), p. 188; 6.85 (Closed Graph Theorem),
  p. 189: a linear map between Banach spaces is bounded exactly when its
  graph is closed.

**Route.**

1. Uniform boundedness, as Axler: the level sets are closed (each
   `‖T ·‖` is continuous), they cover `V`, so section 12's
   `baire_closed` gives one with nonempty interior, and the ball gives
   the bound. Getting from "not every level set has empty interior" to
   a ball needs `ExcludedMiddle`.
2. Open mapping, first half: Baire applied to `W = ∪ k · T(B)` gives a
   ball `B(0, r)` inside the closure of `T(B)`.
3. Second half: given `g` with `‖g‖ < r/2`, build partial sums `s_k`
   in `V` with `‖g − T s_k‖ < r 2^{−k}` and `‖s_{k+1} − s_k‖ ≤ 2^{−k}`;
   each step picks a point merely given by step 2, so the sequence comes
   from staged dependent choice at `nat * V`. The partial sums are
   Cauchy and their limit maps to `g`.
4. Bounded inverse: open mapping applied to `T`.
5. Closed graph, in sequential form: for a linear `T` whose graph is
   sequentially closed, the graph norm `‖v‖ + ‖Tv‖` is complete, the
   identity from it to `V`'s norm is a bounded bijection, and step 4
   bounds its inverse. This avoids the product space `V × W`, which
   needs a product module that Quince lacks (section 23's hint met the
   same gap).

**Lemmas in build order.**

```coq
(* section 12's proposed shapes (the Baire hint), reused unchanged *)
Class HasDependentChoice (A : Type) :=
  dependent_choice : forall (Rel : A -> A -> HProp), (forall a, merely {b : A & Rel a b})
    -> forall a0 : A, merely {u : nat -> A & ((u 0%nat = a0) * forall n, Rel (u n) (u (S n)))%type}.
Definition closed_ball (x : X) (r : R) : X -> HProp := fun y => Build_HProp (d x y ≤ r).
Definition empty_interior (F : X -> HProp) : Type
  := forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F.
Theorem baire_closed `{ExcludedMiddle} `{HasDependentChoice (nat * (X * R))%type} (h : merely X)
  (F : nat -> X -> HProp) (cF : forall n, closed (F n)) (iF : forall n, empty_interior (F n))
  : ~ (forall x, merely {n : nat & F n x}).

(* (a) landed as Functional/UniformBoundedness (see "Departures" below);
   (b) and (c) are over Funext, ExcludedMiddle, IsBanach V nV, IsNormed W nW,
   with local Open V and W from norm_dist *)
(* and IsBanach W nW *)
Lemma open_mapping_closure `{HasDependentChoice (nat * (W * R))%type} (T : V -> W)
  `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  : merely {r : R & prod (0 < r) (forall w, nW w ≤ r -> forall e, 0 < e
      -> merely {v : V & prod (nV v < 1) (nW (w - T v) < e)})}.
Lemma open_mapping_ball `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  : merely {r : R & prod (0 < r) (forall w, nW w < r -> merely {v : V & prod (nV v < 1) (T v = w)})}.
Theorem open_mapping `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (sT : forall w, merely {v : V & T v = w})
  (G : V -> HProp) (oG : is_open G)
  : is_open (fun w => Build_HProp (merely {v : V & prod (G v) (T v = w)})).
Theorem bounded_inverse `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (W * R))%type}
  (T : V -> W) `{!IsBoundedLinear nV nW T} (S : W -> V)
  (hST : forall w, T (S w) = w) (hTS : forall v, S (T v) = v)
  : IsBoundedLinear nW nV S.
Definition graph_norm (T : V -> W) (v : V) : R := nV v + nW (T v).
Global Instance isnormed_graph_norm (T : V -> W) `{!IsModuleHom (R := R) T}
  : IsNormed V (graph_norm T).
Lemma iscomplete_graph_norm (T : V -> W) `{!IsModuleHom (R := R) T}
  (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
     -> is_lim (fun n => T (u n)) eventually g -> T f = g)
  : IsComplete (norm_dist (graph_norm T)).
Theorem closed_graph `{HasDependentChoice (nat * V)%type}
  `{HasDependentChoice (nat * (V * R))%type}
  (T : V -> W) `{!IsModuleHom (R := R) T}
  (cg : forall (u : nat -> V) (f : V) (g : W), is_lim u eventually f
     -> is_lim (fun n => T (u n)) eventually g -> T f = g)
  : IsBoundedLinear nV nW T.
```

**Already in Quince.**

- `Topology/Baire.baire_closed`, `Topology/Dense.empty_interior`,
  `Hierarchy/DependentChoice` (`HasDependentChoice`,
  `dependent_choice_staged`), with the shapes above.
- `Topology/MetricClosed` (`closed_forall`, `closed_sublevel`);
  `Topology/ClosedLimit.lim_dist_le`; `Reals/Laws.archimedes` for the
  cover.
- `Functional/UniformBoundedness` (row (a)): `level_set`,
  `continuous_norm_image` (`v ↦ ‖A v‖` continuous for a bounded linear
  `A`), `closed_level_set`, `level_set_cover`, `ball_in_level_half`,
  `ball_in_level_bound`, `uniform_boundedness`,
  `uniform_boundedness_op_norm`.
- `CompleteMetric.lim_complete` for the limit of the partial sums.

**Departures in (a).** The section is over any ring `K` with an
absolute value, and the theorems take `IsAbsSurjective abs` (so `R` and
`C`), not the reals only. `V`'s completeness is `IsComplete (norm_dist
nV)` on the theorem, which `IsBanachModule` gives. `level_set` takes
`Univalence`, which `Build_HProp` over `≤` needs. The family's
boundedness is an instance binder `` `{bT : forall i, IsBoundedLinear
...} ``, so `op_norm nV nW (T i)` resolves. The ball step bounds the
vectors of norm `e / 2` by `2n` and rescales with
`BoundedLinear.bound_of_scaled`, so the constant is `4n / e`, twice
Axler's `2n / r`. Excluded middle decides whether the uniform bound
exists, rather than extracting a level set with interior.

**Departures in (b).** Landed as `Functional/SelfAdjoint`,
`Functional/SelfAdjointDefect` and `Functional/CompactEigen`, over a
real inner product space, not assumed complete. `op_norm_le_quadratic`
takes `0 ≤ c` and is proved by polarisation at `w = s T u` with
`s = 1 / c` (`selfadjoint_square_le`); the statement
`‖T‖ = sup |⟨Tv, v⟩|` is cited to van Neerven's Problem 9.7 (p. 336),
which poses it for normal operators. Step 4 does not follow MIT's
maximising sequence for `|⟨Tv, v⟩|`: `compact_selfadjoint_eigen` takes
unit `v_n` with `‖T‖ − ‖T v_n‖ < 1/(n+1)` (dependent choice at
`nat * V`, in place of `HasTrChoice 0 nat`), the estimate of Axler's
proof of 10.96 (`square_defect_le`), compactness for a unit `e` with
`T² e = ‖T‖² e`, and the factorisation of 10.99's proof, deciding by
excluded middle whether `‖T e + ‖T‖ e‖ = 0`. It takes `T` bounded as an
instance and a mere nonzero vector, which the shape above lacks, and
concludes `lam = ‖T‖` or `lam = −‖T‖`.

**Departures in (b).** Landed as `Functional/OpenMappingBaire` and
`Functional/OpenMapping`. Over a ring, a vector cannot be scaled down,
so the theorems take `scalar_right_inverses abs`, a right inverse for
each scalar of positive absolute value (`scalar_right_inverses_R` for
`R`); `rescale_down` writes `w = c (d w)` with `abs c = s`. The Baire
step `open_mapping_closure` needs `T` linear and onto only, and gives
`approx_on_ball T M e` (each `w` of norm `< e` approximated by `T v`
with `‖v‖ ≤ M`) in place of the shape with `‖v‖ < 1` above.
`open_mapping_ball` gives preimages of norm `≤ C` on `B(0, e)`, not of
norm `< 1`. The partial sums use `dependent_choice_staged` with
`approx_rel`, an implication from the invariant at step `n`, so that
the relation is total. `bounded_inverse` takes `S` with `T (S w) = w`
and `S (T v) = v`, and bounds `S` by `bound_of_scaled` from
`open_mapping_ball`, without `open_mapping`.

**Departures in (c).** Landed as `Functional/ClosedGraph`, by step 5.
`isnormed_graph_norm` is a lemma, not a global instance, since an
instance of `IsNormedModule` for `graph_norm T` would be an orphan;
`closed_graph` puts it in context. `closed_graph` applies
`bounded_inverse` to the identity from the graph norm, so it takes
`scalar_right_inverses` and dependent choice at `nat * V` and
`nat * (V * R)`. `closed_graph_of_bounded` is Axler's other direction,
in the same sequential form.

**Obstacles.**

- The theorems take `HasDependentChoice` at the carriers where choices
  happen: `nat * (V * R)` or `nat * (W * R)` for Baire's balls, and
  `nat * V` for the successive approximations of step 3. The closed
  graph theorem applies the bounded inverse theorem to two norms on `V`,
  so it takes both at `V`.
- Uniform boundedness for a separable `V` should need no choice
  (section 12's former hint remarked the same for Baire, from memory); not
  pursued.
- Step 1's "some level set has interior" comes from the negation
  `baire_closed` gives, through `ExcludedMiddle`.
- The open mapping theorem is stated with surjectivity as mere
  existence of preimages; the image of an open set is a subset under
  `merely`.

**Split** (map rows (a), (b), (c), 2026-11-20). (a) uniform
boundedness, present; (b) open mapping and bounded inverse; (c) the
graph norm and the closed graph theorem. One batch each.

**Checked against.** Axler, pp. 186–190 (text, and pp. 186, 189 and
190 rendered); step 5's graph-norm route is not Axler's, and (c) proves
it. The proposed shapes above typechecked at `05b6a89`; the landed
statements are in the files the departures name.

## Compact operators

**Statements.**

- Axler, 10.66, p. 312: an operator on a Hilbert space is compact when
  it maps every bounded sequence to one with a convergent subsequence;
  10.67–10.68, p. 312: bounded operators of finite-dimensional range are
  compact, and compact operators are bounded; 10.69, p. 313: the compact
  operators form a closed two-sided ideal of `B(V)`.
- Axler, 10.85 (Fredholm Alternative), p. 319: for compact `T` and
  `α ≠ 0`, `α ∈ sp(T)` exactly when `α` is an eigenvalue, exactly when
  `T − αI` is not surjective.
- Axler, 10.99, p. 326: a self-adjoint compact operator on a nonzero
  Hilbert space has `‖T‖` or `−‖T‖` as an eigenvalue; 10.102, p. 327:
  the orthogonal complement of an invariant subspace of a self-adjoint
  operator is invariant.
- Axler, 10.106 (Spectral Theorem for self-adjoint compact operators),
  p. 329: an orthonormal basis of eigenvectors, and
  `T f = Σ_k α_k ⟨f, e_k⟩ e_k` over a countable orthonormal family with
  nonzero real `α_k`.
- MIT 18.102, lecture 22: the Fredholm alternative for self-adjoint
  compact `A` and real `λ ≠ 0` (`Range(A − λ) = Null(A − λ)^⊥`); an
  eigenvalue `λ₁` with `|λ₁| = sup_{‖u‖=1} |⟨Au, u⟩|`; the maximum
  principle, eigenvalues ordered `|λ₁| ≥ |λ₂| ≥ ⋯` tending to `0`; and
  the spectral theorem on a separable space.

**Route.**

1. Compactness as Axler's sequential definition, over section 12's real
   Hilbert spaces, with the subsequence an `increasing_index`
   (`Analysis/MonotoneSubsequence`). Compact maps are bounded; finite
   rank maps are compact by `bolzano_weierstrass_fvec` on coordinates;
   sums and compositions with bounded maps are compact.
2. Closedness under operator-norm limits is a diagonal argument: one
   subsequence per approximant, each refining the last. That is staged
   dependent choice on index maps.
3. For self-adjoint `T`, `‖T‖ = sup |⟨Tv, v⟩|` over unit `v`: one
   inequality is Cauchy–Schwarz, the other the polarisation estimate.
4. The eigenvalue (Axler 10.99, MIT): a maximising sequence for
   `|⟨Tv, v⟩|` (countable choice, `HasTrChoice 0 nat`), a convergent
   subsequence of its images by compactness, and the identity
   `‖Tv − λv‖² ≤ λ² − 2λ⟨Tv, v⟩ + ‖Tv‖² → 0` show the limit is an
   eigenvector.
5. The Fredholm alternative. Injective implies surjective (Axler's
   (a)⇒(b)): otherwise the ranges of `(T − α)^n` decrease strictly, and
   unit vectors chosen in successive orthogonal differences have images
   at distance at least `|α|`, against compactness. Surjective implies
   injective uses the adjoint, built from `Topology/Riesz.riesz`. MIT's
   self-adjoint form follows with `orthogonal_decomposition`.
6. The spectral theorem (MIT's maximum principle): repeat step 4 on the
   orthogonal complement of the eigenvectors found, which is invariant
   (Axler 10.102). The eigenvalues fall in absolute value and tend to
   `0` by compactness; the remainder `T − Σ_{k<n}` has norm `|λ_n|`,
   so the partial sums converge to `T f`. A finite-rank `T` gives a
   finite list; pad it with `λ_k = 0`, `e_k = 0`, as `IsEigenSystem`
   allows.

**Lemmas in build order.**

```coq
(* in a section over Funext, ExcludedMiddle, IsHilbert V ip;
   local Open V := open_metric (inner_dist ip); nrm is inner_norm ip *)
(* proposed shapes *)
Definition IsCompactOperator (T : V -> V) : Type
  := forall u : nat -> V, merely {M : R & forall k, nrm (u k) ≤ M}
     -> merely {phi : nat -> nat & prod (increasing_index phi)
          (merely {l : V & is_lim (fun k => T (u (phi k))) eventually l})}.
Definition IsSelfAdjoint (T : V -> V) : Type := forall u v, ip (T u) v = ip u (T v).

Lemma isboundedlinear_compact (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) : IsBoundedLinear nrm nrm T.
Lemma compact_finite_rank (T : V -> V) `{!IsBoundedLinear nrm nrm T} {k : nat}
  (vs : Fin k -> V) (hr : forall v, span (R := R) vs (T v)) : IsCompactOperator T.
Lemma compact_plus (S T : V -> V) (cS : IsCompactOperator S) (cT : IsCompactOperator T)
  : IsCompactOperator (fun v => S v + T v).
Lemma compact_compose_l (S T : V -> V) `{!IsBoundedLinear nrm nrm S}
  (cT : IsCompactOperator T) : IsCompactOperator (fun v => S (T v)).
Lemma compact_compose_r (S T : V -> V) `{!IsBoundedLinear nrm nrm S}
  (cT : IsCompactOperator T) : IsCompactOperator (fun v => T (S v)).
Theorem compact_limit `{HasDependentChoice (nat * (nat -> nat))%type}
  (T : nat -> V -> V) (bT : forall k, IsBoundedLinear nrm nrm (T k))
  (cT : forall k, IsCompactOperator (T k)) (S : V -> V) `{!IsBoundedLinear nrm nrm S}
  (lim : forall e, 0 < e -> merely {N : nat & forall k, (N <= k)%nat
     -> forall v, nrm (S v - T k v) ≤ e * nrm v})
  : IsCompactOperator S.
Lemma quadratic_le_op_norm (T : V -> V) `{!IsBoundedLinear nrm nrm T} (v : V)
  : Rabs (ip (T v) v) ≤ op_norm Rabs nrm nrm T * (nrm v * nrm v).
Lemma op_norm_le_quadratic (T : V -> V) `{!IsBoundedLinear nrm nrm T} (sT : IsSelfAdjoint T)
  (c : R) (hc : forall v, Rabs (ip (T v) v) ≤ c * (nrm v * nrm v))
  : op_norm Rabs nrm nrm T ≤ c.
Theorem compact_selfadjoint_eigen `{HasTrChoice 0 nat} (T : V -> V)
  `{!IsModuleHom (R := R) T} (cT : IsCompactOperator T) (sT : IsSelfAdjoint T)
  : merely {e : V & {lam : R & prod (prod (nrm e = 1) (T e = scalar lam e))
      (Rabs lam = op_norm Rabs nrm nrm T (IsBoundedLinear0 := isboundedlinear_compact T cT))}}.
Lemma orthogonal_invariant (T : V -> V) (sT : IsSelfAdjoint T) (M : V -> HProp)
  (iM : forall v, M v -> M (T v)) (v : V) (hv : orthogonal_complement ip M v)
  : orthogonal_complement ip M (T v).
Theorem fredholm_surjective `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (a : R) (ha : a <> 0)
  (inj : forall v, T v = scalar a v -> v = 0)
  : forall w, merely {v : V & T v - scalar a v = w}.
Theorem fredholm_injective `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (a : R) (ha : a <> 0)
  (surj : forall w, merely {v : V & T v - scalar a v = w})
  : forall v, T v = scalar a v -> v = 0.
Theorem fredholm_selfadjoint `{HasTrChoice 0 nat} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (sT : IsSelfAdjoint T) (a : R) (ha : a <> 0) (w : V)
  (hw : forall v, T v = scalar a v -> ip w v = 0)
  : merely {v : V & T v - scalar a v = w}.
(* proposed shape *)
Definition IsEigenSystem (T : V -> V) (e : nat -> V) (lam : nat -> R) : Type
  := (forall k, T (e k) = scalar (lam k) (e k))
     * (forall j k, j <> k -> ip (e j) (e k) = 0)
     * (forall k, lam k <> 0 -> nrm (e k) = 1)
     * (forall k, lam k = 0 -> e k = 0)
     * (forall k, Rabs (lam (S k)) ≤ Rabs (lam k)).
Theorem spectral_compact_selfadjoint `{HasTrChoice 0 nat}
  `{HasDependentChoice (nat * (V * R))%type} (T : V -> V) `{!IsModuleHom (R := R) T}
  (cT : IsCompactOperator T) (sT : IsSelfAdjoint T)
  : merely {e : nat -> V & {lam : nat -> R & prod (IsEigenSystem T e lam)
      (forall f, is_lim (fun k => sum_range (fun j => scalar (lam j * ip f (e j)) (e j)) k)
                   eventually (T f))}}.
```

**Already in Quince.**

- `Topology/Hilbert.IsHilbert`; `Topology/InnerNorm`;
  `Topology/OrthoProjection`: `orthogonal_complement`, `ortho_proj`,
  `orthogonal_decomposition`, `ortho_proj_pythagoras` (under
  `ExcludedMiddle` and `HasTrChoice 0 nat`); `Topology/Riesz.riesz`, for
  the adjoint; `Topology/Parallelogram` for step 4's identity.
- `Analysis/BolzanoWeierstrass.bolzano_weierstrass_fvec`;
  `Analysis/MonotoneSubsequence.increasing_index`.
- `Hierarchy/RangeSum.sum_range` over any `Plus`, `Zero`.
- `LinearAlgebra/InnerProduct.inner_cauchy_schwarz`.

**Obstacles.**

- Choice enters three times: the maximising sequence of step 4
  (`HasTrChoice 0 nat`, which `ortho_proj` already takes), the diagonal
  subsequences of step 2, and the eigenvectors of step 6 (staged
  dependent choice; the carrier `nat * (V * R)` holds the next
  eigenpair). A sequence picked from a compactness statement is under
  `merely`, so each pick is a choice.
- The spectral theorem is stated with sums converging pointwise, not
  with an orthonormal basis of `V`: a basis of the null space needs Zorn
  or separability (MIT states it for separable spaces, Axler with an
  orthonormal basis in general). Axler's (b) form is the one stated.
- Section 12's Hilbert spaces are real, so `F = R` throughout. Axler's
  10.85 holds for both fields; the complex form waits for complex
  Hilbert spaces, which no row holds.
**Split** (map rows (a) to (d), 2026-11-20). (a) compact operators,
the ideal and closedness, steps 1–2, present; (b) self-adjoint compact
operators and the eigenvalue, steps 3–4, present; (c) the Fredholm alternative,
step 5; (d) the spectral theorem, step 6. One batch each.

**Departures in (a).** Landed as `Functional/CompactOperator`,
`Functional/CompactBounded`, `Functional/CompactFiniteRank` and
`Functional/CompactLimit`.
`IsCompactOperator nE nF T` is stated for any map between normed
modules over a ring with an absolute value, not for operators on one
Hilbert space; (b) to (d) take `nE = nF = inner_norm ip`, a normed
module by `NormedInstances.isnormed_inner`. `isboundedlinear_compact`
takes `HasDependentChoice (nat * E)` (the sequence Axler's 10.68 picks)
and `IsAbsSurjective abs`, which the shape above lacks.
`iscompact_finite_rank` is over the reals for `T v = Σ_j f_j(v) w_j`
with `|f_j(v)| ≤ c ‖v‖`; Axler's form, `iscompact_unit_expansion`,
takes the expansion `T v = Σ_j ⟨T v, e_j⟩ e_j` over unit vectors as its
hypothesis in place of a finite-dimensional range, since
`LinearAlgebra/GramSchmidt` needs decidable equality of scalars.
`iscompact_limit` needs neither the limit nor the approximants linear
or bounded: the hypothesis is the uniform bound
`‖A v − T_k v‖ ≤ e ‖v‖` for large `k`. Its diagonal takes the index
maps `ψ_{m+1} = ψ_m ∘ χ_m`, with images under `T_m` within `1/(m+1)`,
by `dependent_choice_staged` at `nat * (nat -> nat)`, and the diagonal
`k ↦ ψ_{k+1}(k)`.

**Departures in (c).** Landed as `Functional/FredholmSeparated`,
`FredholmLowerBound`, `FredholmClosedRange`, `FredholmSurjective`,
`FredholmInjective` and `FredholmSelfAdjoint`, under `HasTrChoice 0 nat`
with `T` bounded as an argument. Step 5 is followed for injective
implies surjective, except that `range (T − α)ⁿ` is closed because
`T − α`, injective, is bounded below on the whole space (10.78), so its
powers are too; no compact `S` with `(T − α)ⁿ = S + (−α)ⁿ I` is built.
Surjective implies injective does not use the adjoint or
`Topology/Riesz`: the null spaces of `(T − α)ⁿ` increase strictly when
`T − α` is surjective and not injective, and the same separated unit
vectors contradict compactness. The self-adjoint form is
`fredholm_selfadjoint`, `image (T − α) w <-> w ⊥ null(T − α)`, cited
to Axler's remark after 10.77 (p. 317); MIT's lecture was not re-read.

**Departures in (d).** Landed as `Functional/SpectralDeflation`,
`SpectralTopEigen`, `SpectralSequence` and `SpectralCompact`. Step 6 is
followed without forming the orthogonal complement: `deflate S e c` is
`f ↦ S f − c⟨f, e⟩e`, which agrees with `S` on `e^⊥` and kills `e`, so
10.99 applies to it on the whole space and no subspace is built.
`IsTopEigen S e c` records `S e = c e`, `e` a unit vector or `0` with
`c`, and `‖S f‖ ≤ |c| ‖f‖`; the last makes `|λ_n|` decrease and the
remainder `‖T f − Σ_{j<n}‖ ≤ |λ_n| ‖f‖` without `op_norm`. The space is
an inner product space, not assumed complete. The choice is
`HasDependentChoice (nat * V)` (for 10.99) and plain dependent choice at
the states `(V → V) × (V × R)`, not `nat * (V * R)`, since a state must
carry the current map. `IsEigenSystem` is the shape above; the theorem
adds `Un_cv lam 0` and states the sums with `eigen_partial`. The
statement and pages are Axler pp. 326–329, rendered; MIT's lecture was
not read and is not cited.

**Checked against.** Axler, pp. 312–329 (text, and p. 319 rendered);
MIT 18.102, lecture 22, its LaTeX source; the statements typechecked at
`05b6a89`.

## Bounded self-adjoint operators

**Statements.**

- Schnaubelt, Theorem 4.11, p. 95: for self-adjoint `T ∈ B(X)` on a
  Hilbert space there is exactly one map `C(σ(T)) → B(X)`, `f ↦ f(T)`,
  that is linear, isometric (`‖f(T)‖ = ‖f‖_∞`), sends `1` to `I` and the
  identity to `T`, is multiplicative and commutes with the adjoint; any
  continuous map with linearity, the unit and multiplicativity equals
  it. The proof sets `‖p(T)‖ = r(p(T)) = max |p| on σ(T)` through the
  spectral radius of a normal operator (Proposition 4.3) and the
  spectral mapping theorem for polynomials (Lemma 4.12, p. 96), then
  extends by Weierstrass' theorem.
- Sørensen's lecture log, 2011-11-22 to 11-29 (chapter 2): the
  continuous functional calculus for bounded self-adjoint `T`, its
  uniqueness from Weierstrass' theorem, the spectral mapping theorem for
  continuous functions; then, from 12-05 to 12-20, the measurable
  calculus through the Riesz representation of measures, spectral
  measures, and the spectral theorem as integration against one. The
  log names results; it holds no proofs.
- Axler, 10.40, p. 298: the spectral mapping theorem `sp p(T) = p(sp T)`
  on complex Banach spaces, proved by factoring `p − α` with the
  fundamental theorem of algebra; Axler says it fails on real spaces.

**Route.** The textbook route needs complex scalars, the spectral
radius and the fundamental theorem of algebra. This hint suggests a real
route that needs none of them and no choice, using Quince's explicit
Bernstein polynomials; it is not taken from a text.

1. Rescale so that `0 ≤ ⟨Tv, v⟩ ≤ ‖v‖²` (`T` and `I − T` positive).
2. Apply polynomial functions to `T` by recursion on their
   `IsPolyFun` derivation (`poly_op`): constants act by `scalar`, the
   identity by `T`, sums and products by sums and composition. The
   results are linear, self-adjoint and commute.
3. `‖Tv‖² ≤ ⟨Tv, v⟩`: Cauchy–Schwarz for the semi-inner product
   `⟨Tu, w⟩` and `T ≤ I`. Hence `T(I − T)` is positive, and every word
   `T^k (I − T)^j` is positive: write it as `C X C` with `C` self-adjoint
   and `X` one of `I`, `T`, `I − T`, `T(I − T)`.
4. Bernstein's approximant of `g ≥ 0` on `[0, 1]` is a positive
   combination of those words, so `B_n g (T)` is positive. With
   `|f| ≤ c` on `[0, 1]`, both `B_n (c − f)(T)` and `B_n (c + f)(T)` are
   positive, so `|⟨B_n f (T) v, v⟩| ≤ c ‖v‖²`, and compact operators'
   `op_norm_le_quadratic` (it needs only self-adjointness) gives
   `‖B_n f (T)‖ ≤ c`.
5. For a polynomial `p`, `B_n p (T) → p(T)`, since `B_n` keeps degree
   and its coefficients converge; so `‖p(T)‖ ≤ sup_{[0,1]} |p|`. Two
   derivations of one function therefore give one operator.
6. The calculus: `f(T) v` is the limit of `B_n f (T) v`, Cauchy by
   `Probability/Bernstein`'s `bernstein_error` and step 5; the limit is
   data by `lim_complete`. Linearity, multiplicativity, the bound and
   self-adjointness pass to the limit; uniqueness is Schnaubelt's step 3,
   by density of polynomials.
7. The spectral theorem in Sørensen's and Schnaubelt's sense (a
   projection-valued measure: Schnaubelt's Theorems 4.18 (the bounded
   measurable calculus) and 4.19 (the spectral measure)) needs the
   Riesz representation of measures on `[0, 1]`, which no row of the map
   holds. It is a separate far target, below.

**Lemmas in build order.**

```coq
(* in a section over Funext, ExcludedMiddle, IsHilbert V ip; nrm is inner_norm ip *)
Fixpoint poly_op {f : R -> R} (hf : IsPolyFun f) (T : V -> V) : V -> V
  := match hf with
     | polyfun_const c => fun v => scalar c v
     | polyfun_id => T
     | polyfun_plus _ _ hf hg => fun v => poly_op hf T v + poly_op hg T v
     | polyfun_mult _ _ hf hg => fun v => poly_op hf T (poly_op hg T v)
     end.
(* proposed shape *)
Definition IsPositiveOp (S : V -> V) : Type := forall v, 0 ≤ ip (S v) v.
Fixpoint op_pow (T : V -> V) (k : nat) : V -> V
  := match k with
     | O => idmap
     | S k => fun v => T (op_pow T k v)
     end.
(* with T bounded linear, sT : IsSelfAdjoint ip T, h0 : IsPositiveOp T,
   h1 : IsPositiveOp (fun v => v - T v) *)
Global Instance ismodulehom_poly_op {f : R -> R} (hf : IsPolyFun f)
  : IsModuleHom (R := R) (poly_op hf T).
Lemma poly_op_selfadjoint {f : R -> R} (hf : IsPolyFun f) : IsSelfAdjoint ip (poly_op hf T).
Lemma poly_op_commute {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g) (v : V)
  : poly_op hf T (poly_op hg T v) = poly_op hg T (poly_op hf T v).
Lemma square_le_form (v : V) : nrm (T v) * nrm (T v) ≤ ip (T v) v.
Lemma positive_op_pow (k j : nat)
  : IsPositiveOp (fun v => op_pow T k (op_pow (fun w => w - T w) j v)).
Lemma bernstein_op_positive (g : R -> R) (hg : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ g x) (n : nat)
  : IsPositiveOp (poly_op (bernstein_polyfun g n) T).
Lemma bernstein_op_bound (f : R -> R) (c : R) (hf : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c)
  (n : nat) (v : V) : nrm (poly_op (bernstein_polyfun f n) T v) ≤ c * nrm v.
Lemma bernstein_op_polyfun {f : R -> R} (hf : IsPolyFun f) (v : V)
  : is_lim (fun n => poly_op (bernstein_polyfun f n) T v) eventually (poly_op hf T v).
Theorem poly_op_bound {f : R -> R} (hf : IsPolyFun f) (c : R)
  (hc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V)
  : nrm (poly_op hf T v) ≤ c * nrm v.
Corollary poly_op_agree {f g : R -> R} (hf : IsPolyFun f) (hg : IsPolyFun g)
  (e : forall x, 0 ≤ x -> x ≤ 1 -> f x = g x) (v : V) : poly_op hf T v = poly_op hg T v.
Lemma bernstein_op_cauchy (f : R -> R) (hc : continuous_on f 0 1) (v : V)
  : IsCauchy (inner_dist ip) (fun n => poly_op (bernstein_polyfun f n) T v).
Definition cfc (f : R -> R) (hc : continuous_on f 0 1) (v : V) : V
  := (lim_complete (inner_dist ip) _ (bernstein_op_cauchy f hc v)).1.
Theorem cfc_poly {f : R -> R} (hf : IsPolyFun f) (hc : continuous_on f 0 1) (v : V)
  : cfc f hc v = poly_op hf T v.
Theorem cfc_bound (f : R -> R) (hc : continuous_on f 0 1) (c : R)
  (hf : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V) : nrm (cfc f hc v) ≤ c * nrm v.
Theorem cfc_mult (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
  (hfg : continuous_on (fun x => f x * g x) 0 1) (v : V)
  : cfc (fun x => f x * g x) hfg v = cfc f hf (cfc g hg v).
Theorem cfc_plus (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
  (hfg : continuous_on (fun x => f x + g x) 0 1) (v : V)
  : cfc (fun x => f x + g x) hfg v = cfc f hf v + cfc g hg v.
Theorem cfc_selfadjoint (f : R -> R) (hc : continuous_on f 0 1) : IsSelfAdjoint ip (cfc f hc).
Theorem cfc_unique (Phi : forall f : R -> R, continuous_on f 0 1 -> V -> V)
  (pid : forall hc v, Phi (fun x => x) hc v = T v)
  (pconst : forall (c : R) hc v, Phi (fun _ => c) hc v = scalar c v)
  (pplus : forall f g hf hg hfg v, Phi (fun x => f x + g x) hfg v = Phi f hf v + Phi g hg v)
  (pmult : forall f g hf hg hfg v, Phi (fun x => f x * g x) hfg v = Phi f hf (Phi g hg v))
  (pbound : forall f hf c, (forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c)
     -> forall v, nrm (Phi f hf v) ≤ c * nrm v)
  (f : R -> R) (hc : continuous_on f 0 1) (v : V) : Phi f hc v = cfc f hc v.
```

**Already in Quince.**

- `Analysis/PolyFun.IsPolyFun` (with `polyfun_minus`, `polyfun_scal`,
  `polyfun_sum`), `poly_of_polyfun`.
- `Probability/Bernstein`: `bernstein`, `binp_polyfun`,
  `bernstein_polyfun`, `bernstein_error`; `Probability/Weierstrass`:
  `weierstrass`, `weierstrass_unit`. `Analysis/ExtremeValue.continuous_on`.
- `Topology/LaxMilgram` and `BilinearForm.IsCoercive`, if the inverse of
  `T − λ` is wanted for `λ` outside `[0, 1]`.
- Compact operators (b)'s `IsSelfAdjoint` and `op_norm_le_quadratic`
  (proposed there), so the row names Compact operators (b).

**Obstacles.**

- The row names only Weierstrass' theorem as a prerequisite. Taken as
  written, Schnaubelt's proof also needs complex Hilbert spaces, the
  spectral radius of a normal operator (the Banach algebra row, which
  comes after this one) and the spectral mapping theorem, which needs
  section 25's fundamental theorem of algebra. The real route above
  avoids all three; if a batch takes the textbook route instead, the
  order of this row and the Banach algebra row must swap.
- The calculus is on `[0, 1]` after rescaling, not on `σ(T)`: the bound
  is `sup` over the interval, a contraction rather than Schnaubelt's
  isometry on the spectrum. The isometry needs the spectrum, and so
  belongs with the spectral mapping theorem for continuous functions,
  a later sub-node.
- `poly_op` recurses on the derivation, but `binp_polyfun` and
  `bernstein_polyfun` end in `Qed`, so `poly_op` does not reduce on
  them. Make them `Defined` (with the comment `proofs.md` requires), or
  prove `poly_op` of a Bernstein derivation by induction on `n` with
  `binp`'s recursion.
- The row's "the spectral theorem" is the projection-valued measure of
  Sørensen's log and Schnaubelt's Theorem 4.19. It needs the Riesz
  representation theorem for measures, now the row "The Riesz–Markov
  theorem on `[0, 1]`" (2026-11-20, `Functional/RieszMarkov`); the scope
  is larger than one row, and this hint covers only the continuous
  calculus.

**Split.** (1) `poly_op` and positivity, steps 1–3; (2) the Bernstein
bound and `poly_op_bound`, steps 4–5; (3) the calculus, step 6; (4) the
spectral theorem as a projection-valued measure, step 7, a far target
needing a new row for the Riesz–Markov theorem. (1)–(3) are one batch
each.

**Departures in (a)** (map rows (a)–(d) split 2026-11-20). Landed as
`Functional/PolyOperator` and `Functional/PositiveOperator`, over a real
inner product space. `ismodulehom_poly_op` is a lemma, not a global
instance. The powers are Coq-HoTT's `nat_iter`, not a new `op_pow`, and
`positive_word` states `IsPositiveOp (fun v => nat_iter k T (nat_iter j
(fun w => w - T w) v))`. Step 3 does not use Cauchy–Schwarz for the
semi-inner product: `T − T² = T(I − T)T + (I − T)T(I − T)` gives
`positive_sub_square`, and `square_le_form` follows.

**Departures in (b)** (2026-11-20). Landed as
`Functional/BinomialOperator` and `Functional/PolyOperatorBound`. Step 5
does not use the convergence of Bernstein coefficients. The binomial
masses of `T` are their own family `binp_op n k`, by Pascal's
recursion in `T` and `I − T`, not `poly_op` of `binp_polyfun`, so no
`Qed` had to become `Defined`. `poly_op_bound` compares `⟨f(T) v, v⟩`
with `Σ_k f(k/n) ⟨binp_op n k v, v⟩` through `f(y) − f(T) = (y − T) R_y`
(`quot_op`, built along the derivation), Young's inequality for each
positive `binp_op n k`, and the variance `Σ_k ⟨binp_op n k (k/n − T) v,
(k/n − T) v⟩ ≤ ‖v‖²/n` (`op_variance_le`). `bernstein_op_bound` is then
`poly_op_bound` for the derivation `bernstein_polyfun f n`, and
`poly_op_positive` and `poly_op_agree` follow in the same way.
The bounds are pointwise (`‖f(T) v‖ ≤ c ‖v‖`), not on `op_norm`, so
they need no `IsBoundedLinear` instance for `poly_op`.

**Departures in (c)** (2026-11-20). Landed as
`Functional/ContinuousCalculus` and `Functional/ContinuousCalculusMult`,
over `IsHilbert V ip`. The calculus takes a function `f : R -> R` with
`continuous_on f 0 1`, not an element of the `C(K, F)` space; `cfc` is
the limit of `B_{n+1} f (T) v`. Every property comes from one estimate,
`cfc_approx`: `‖cfc f v − p(T) v‖ ≤ e ‖v‖` when `|f − p| ≤ e` on
`[0, 1]`, with `p` a Bernstein approximant (`bernstein_close`), closed
by `le_of_eps_mult` (`X ≤ eps C` for all `eps > 0` gives `X ≤ 0`). The
bound `cfc_bound` takes any `c` with `|f| ≤ c` on `[0, 1]`. Linearity in
`f` is `cfc_plus` and `cfc_scal` (the latter from `cfc_mult` with a
constant), and each `cfc f` is linear (`ismodulehom_cfc`). `cfc_unique`
takes the hint's hypotheses.

**Checked against.** Schnaubelt, 2025 notes, pp. 95–96 (text, and the
proof of 4.11 read); Sørensen's log (text); Axler, p. 298 (text); the
real route is this hint's suggestion; the statements typechecked at
`05b6a89`.

## The Riesz–Markov theorem on `[0, 1]`, and rows (d1) and (d2)

**Landed** 2026-11-20 as `Functional/PositiveFunctional` and
`Functional/RieszMarkov`, the prerequisite of row (d). The functional
is a plain `L : (R -> R) -> R` and the class `IsUnitPositive L` asks
additivity, homogeneity and positivity only of functions with
`continuous_on f 0 1`, and `L 1 = 1`. `riesz_markov_unit` gives
`L f = expectation (rm_measure L) (fun x => f (clamp 0 1 x))`. The
measure is the law of the quantile of `rm_dist L` (moved for this from
`Statistics/QuantileLaw` to `Probability/QuantileLaw`), so no extension
of a premeasure is needed. The proof compares `L g` and `E g` with
Riemann–Stieltjes sums on a grid of continuity points of the
distribution function (`WeakConverse.continuity_grid`), through the
ramps `ψ k = ramp (s k) (s k + d)`, whose differences form a partition
of unity on `[0, 1]`.

Not done: the version without `L 1 = 1` (scale by `L 1`, or use the
Dirac measure when `L 1 = 0`).

**Uniqueness, row (b), landed 2026-11-20** as
`Probability/DistributionUnique` and `Functional/RieszMarkovUnique`.
The rays `is_ray` are a π-system generating the Borel sets (an open
interval is the union of `ray_le (b − 1/(n+1))` less `ray_le a`, an
open set the union of `RealGrid.grid_piece`s), so
`measure_eq_of_distribution` follows from
`MeasureUnique.measure_unique_choice`. For `0 ≤ t < b ≤ 1`,
`1_{x ≤ t} ≤ ramp t b (clamp 0 1 x) ≤ 1_{x ≤ b}`, which with
right-continuity gives equal distribution functions on `[0, 1)`
(`riesz_markov_distribution`); the measures are not determined above
`1` or below `0`, since the clamp moves that mass to the ends, so
`riesz_markov_unique` asks full mass on `[0, 1]` (`F t = 0` for
`t < 0`, `F 1 = 1`), which `rm_measure L` has.

**Row (d1), landed 2026-11-20** as `Functional/SpectralMeasure`. For a
unit vector `v`, `spec_fun v` is `f ↦ ⟨cfc f hc v, v⟩`, defined by cases
on `LEM (continuous_on f 0 1)` because `cfc` takes the proof `hc` and an
`IsUnitPositive` functional does not; `cfc_path` makes the value
independent of the proof. Positivity (`cfc_nonneg`) comes from
`cfc_bound` applied to `f − B/2` and Cauchy–Schwarz, with no square root
of `f` needed (Quince has no continuity lemma for `sqrt`).

**Row (d2)** follows van Neerven's proof of Theorem 9.16 (pp. 317–319),
split on 2026-11-20 into (d2a) the forms and operators `P(B)`, (d2b)
`P(∅) = 0`, `P(⊤) = I` and countable additivity, (d2c)
multiplicativity through (9.5) and (9.6), and (d2d) `T = ∫ λ dP` with
uniqueness (Proposition 9.14).

**Row (d2a), landed 2026-11-20** as `Functional/RampRep`,
`Functional/SpectralMass` and `Functional/SpectralForm`, with
`BoundedForm.isboundedform_half`. Departures from the plan above:

- No integral against a sum of measures is needed. `IsRampRep mu L`
  asks only `mu ⊤ = L 1`, full mass on `[0, 1]` and
  `F t ≤ L (ramp t b) ≤ F b`; it is closed under sums and nonnegative
  multiples, and `ramprep_unique` (finite measures, through
  `distribution_right_continuous`, now stated for `IsFiniteMeasure`)
  passes an identity between nonnegative combinations of the
  functionals `f ↦ ⟨f(T) v, v⟩` to the measures. Homogeneity for
  `c < 0` uses the same identity with the weight `−c` on the other
  side, so no case `q_{−v} = q_v` is needed.
- `q_v` is the zero measure when `ip v v = 0`, else `ip v v` times
  `rm_measure` of `f ↦ ⟨f(T) v, v⟩ / ip v v`; no vector is normalised.
- The bound `|P_{x,y}(U)| ≤ (‖x‖² + ‖y‖²) / 2` comes from
  `0 ≤ q_v(U) ≤ ‖v‖²` and the parallelogram law; `isboundedform_half`
  normalises `x` and `y` to reach `‖x‖ ‖y‖`.

**Row (d2b), landed 2026-11-21** as `Functional/SpectralAdditive`.
`spec_form U x y` is defined for every `U`, measurable or not, so
`U ↦ spec_form U v v` is stated as an `IsFiniteMeasure` instance with
no measurability proof in the map; `spec_op` needs one, so
`spec_op_sigma_additive` uses `measurable_sup U mU` for the union.
Countable additivity is `CV_minus` and `CV_scal` on the two measures
`q_{x+y}` and `q_{x−y}`. The instance `IsFiniteMeasure (spec_mass v)`
reaches a file only through `RampRep`'s `ramprep_finite`, so a file
using `measure_bot` or `measure_sigma_additive` on `spec_mass` imports
`Functional/RampRep`. `P(⊥) = 0` and `P(⊤) = I` go through
`ip a y = ip b y` for all `y` (`LinearFunctional.inner_ext`).

**Row (d2c), landed 2026-11-21** as `Functional/SpectralMult`, not
through (9.5) and (9.6): those need the measure `g q_x` and integrals
of bounded Borel functions, which Quince lacks. Instead:

- `P((−∞, t])` for `0 ≤ t < 1` is the weak limit of `r_n(T)`, `r_n =
  ramp t (min(t + 1/(n+1), c))` (`cfc_ray_ramp`), by
  `ramprep_squeeze` and `distribution_right_continuous`.
- If `f = 1` up to `c > t`, then `r_n f = r_n` as functions, so
  `cfc_mult` and `cfc_path` give `P(ray t) f(T) = P(ray t)`.
- `P(ray s) P(ray t) = P(ray s)` for `s < t` from that with `f` the
  ramps toward `t`; `s = t` by right continuity in `t`.
- Borel sets: `spec_form_ext_ray`, the π-λ theorem applied to
  `q_{a+b}(U) + q_{c−d}(U ∩ W)` and `q_{a−b}(U) + q_{c+d}(U ∩ W)`
  (`isfinitemeasure_restrict`), once with `W` a ray, then with `W` a
  Borel set.

**Row (d2d) split 2026-11-21** into (d2d1), the integral
representation, and (d2d2), uniqueness (Proposition 9.14), which needs
a class of projection-valued measures and their bounded Borel calculus.

**Row (d2d1), landed 2026-11-21** as `Functional/SpectralIntegral`.
`⟨f(T) v, v⟩ = integral (of_real ∘ q_v) (f ∘ clamp 0 1)`: unfold
`spec_mass`; for `v ≠ 0`, `of_real_scale` and
`integral_measure_scale` take out `‖v‖²`, and `riesz_markov_unit`
gives the rest; for `v = 0` the zero measure is `0` times
`dirac 0`. Measurability of `f ∘ clamp` is `borel_continuous_R` with
`iscontinuous_of_pt` and `continuity_pt_clamped`; `rewrite ... by
exact mg` supplies it, since inference does not find the hypothesis.

**Row (d2d2), landed 2026-11-21** as `Functional/ProjMeasure`, `ClampIntegral`,
`Functional/ProjMeasureUnique` and `Functional/SpectralUnique`, by a
route that needs no Borel calculus (van Neerven's proof uses
`T^m = ∫ λ^m dP` from the calculus, then Riesz uniqueness):
- `IsProjMeasure` is Definition 9.6 on a total family `E`; `P(∅) = 0`,
  splitting, disjoint products and `E(A) E(B) = E(A ∩ B)` are derived.
- `T E(B) = E(B) T`: for `E(B) a = a`, `E(B) b = 0`, `q_{a+b} = q_a + q_b`
  (`integral_agree` with `measure_plus`), so `⟨T a, b⟩ = 0`.
- On the range of `E((−∞, s])`, `⟨T u, u⟩ ≤ s ‖u‖²`; on the kernel of
  `E((−∞, t])`, `≥ t ‖u‖²` (bounds of `∫ clamp` by indicators). With
  commuting rays and `s < t`, `E₁((−∞, s]) (I − E₂((−∞, t])) = 0`, so
  `q¹_v((−∞, s]) ≤ q²_v((−∞, t])`; right continuity and
  `measure_unique_choice` finish.
- Rays of `spec_op` commute with any `E(B)`: `E(B)` commutes with the
  Bernstein polynomials of `T`, hence with `f(T)` (`cfc_approx`), hence
  with the weak limits `cfc_ray_ramp`.
- `spec_op` needs `mU`; `spec_pm` totalises it by `LEM` on
  measurability, with `spec_pm_eq` back.

## Banach algebras

**Statements.** Shapiro, chapter 6:

- Definition 6.1, p. 45: a Banach algebra is a Banach space with an
  associative multiplication, distributive and compatible with scalars,
  with `‖ab‖ ≤ ‖a‖ ‖b‖` and a unit of norm `1`.
- Lemma 6.5 and Claim 6.6, p. 46: `x` with `‖x − 1‖ < 1` is invertible,
  and the invertible elements form an open set.
- Theorem 6.20, p. 51: a weakly entire, weakly bounded Banach-valued map
  is constant; its proof applies scalar Liouville to `Λ ∘ f` and uses a
  functional not vanishing at `f(z) − f(0)`, that is, Hahn–Banach.
- Definition 6.21 and Theorem 6.23, p. 51: the spectrum
  `σ(a) = {z ∈ C | a − z1 not invertible}` is nonempty and compact;
  `r(a) = sup |σ(a)|`.
- Lemma 6.25 (Gelfand's formula), p. 53: `lim ‖aⁿ‖^{1/n}` exists and
  equals `r(a)`. The proof uses Fekete's lemma for the limit, the
  resolvent's Laurent series and a contour integral for `≤`, and
  `zⁿ ∈ σ(aⁿ)` for `≥`.

**Route.**

1. The class refines `Algebra/AlgebraOver.IsAlgebra` and normed spaces
   (a)'s `IsBanachModule` over `C` with `Cmod`, adding
   submultiplicativity and `‖1‖ = 1`.
2. Invertibility is two-sided (`balg_invertible`, a proposition since
   inverses are unique). The Neumann series `Σ (1 − x)ⁿ` converges in
   the complete space and inverts `x`; data by `lim_complete`. Openness
   follows by multiplying.
3. The spectrum is bounded by `‖a‖` and closed (step 2). The resolvent
   is defined off the spectrum, by `ExcludedMiddle` from the double
   negation, has complex derivative `R(z)²` there and tends to `0` at
   infinity.
4. Nonempty: if the spectrum were empty, the resolvent would be entire
   and bounded; for each bounded functional `φ`, section 25's
   `liouville` makes `φ ∘ R` constant, hence `0`; since functionals
   separate points (complex Hahn–Banach (b)), `R = 0`, against
   `R(z)(a − z) = 1`.
5. Gelfand's formula, as two bounds that avoid `n`-th roots of a norm
   that may be `0`: `r(a)ⁿ ≤ ‖aⁿ‖` from `zⁿ ∈ σ(aⁿ)`, and, for each
   `R₀ > r(a)`, `‖aⁿ‖ ≤ M R₀ⁿ`. The second is Shapiro's contour step:
   `aⁿ = −(1/2πi) ∮ zⁿ R(z) dz` on a circle of radius `R₀`. A
   Banach-valued contour integral needs section 25's scalar integrals
   carried to complete spaces, and the deformation of the contour from
   radius `> ‖a‖` down to `R₀` uses Hahn–Banach again with scalar
   Cauchy.

**Lemmas in build order.**

```coq
(* proposed shape *)
Class IsBanachAlgebra {K : Type} (A : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
  `{Plus A, Mult A, Zero A, One A, Neg A, Scalar K A} (abs : K -> R) `{!IsRing K}
  `{!IsAbsValue abs} (nrm : A -> R) := {
  balg_algebra :: IsAlgebra K A ;
  balg_banach :: IsBanachModule A abs nrm ;
  balg_submult : forall a b : A, nrm (a * b) ≤ nrm a * nrm b ;
  balg_norm_one : nrm 1 = 1 }.

(* in a section over Funext, ExcludedMiddle, IsBanachAlgebra (K := C) A Cmod nrm *)
Definition balg_invertible (a : A) : Type := {b : A & prod (a * b = 1) (b * a = 1)}.
Global Instance ishprop_balg_invertible (a : A) : IsHProp (balg_invertible a).
Definition neumann_inverse (x : A) (h : nrm (1 - x) < 1) : A.
Lemma neumann_inverse_spec (x : A) (h : nrm (1 - x) < 1)
  : prod (x * neumann_inverse x h = 1) (neumann_inverse x h * x = 1).
Lemma neumann_inverse_norm (x : A) (h : nrm (1 - x) < 1)
  : nrm (neumann_inverse x h) ≤ / (1 - nrm (1 - x)).
Lemma open_invertible (a : A) (ia : balg_invertible a)
  : merely {r : R & prod (0 < r) (forall b, nrm (b - a) < r -> balg_invertible b)}.
Definition spectrum (a : A) : C -> HProp
  := fun z => Build_HProp (~ balg_invertible (a - scalar z 1)).
Lemma spectrum_bounded (a : A) (z : C) (hz : spectrum a z) : Cmod z ≤ nrm a.
Lemma resolvent_open (a : A) (z : C) (hz : ~ spectrum a z)
  : merely {r : R & prod (0 < r) (forall w, Cmod (w - z) < r -> ~ spectrum a w)}.
Definition resolvent (a : A) (z : C) (hz : ~ spectrum a z) : A.
(* proposed shapes *)
Definition HasBDerivAt (f : C -> A) (z : C) (l : A) : Type
  := forall eps : R, 0 < eps -> merely {d : R & prod (0 < d) (forall h : C, h <> 0 -> Cmod h < d
       -> nrm (f (z + h) - f z - scalar h l) ≤ eps * Cmod h)}.
Definition SeparatesPoints : Type
  := forall x : A, x <> 0 -> merely {phi : A -> C & prod (IsBoundedLinear nrm Cmod phi) (phi x <> 0)}.
Theorem weak_liouville (sep : SeparatesPoints) (f f' : C -> A)
  (hf : forall z, HasBDerivAt f z (f' z)) (M : R) (hM : forall z, nrm (f z) ≤ M) (z : C)
  : f z = f 0.
Lemma resolvent_entire (a : A) (ne : forall z, ~ spectrum a z)
  : forall z, HasBDerivAt (fun w => resolvent a w (ne w)) z
      (resolvent a z (ne z) * resolvent a z (ne z)).
Lemma resolvent_small (a : A) (ne : forall z, ~ spectrum a z) (eps : R) (he : 0 < eps)
  : merely {R0 : R & forall z, R0 < Cmod z -> nrm (resolvent a z (ne z)) ≤ eps}.
Theorem spectrum_nonempty (sep : SeparatesPoints) (a : A) : merely {z : C & spectrum a z}.
Definition spectrum_moduli (a : A) : R -> HProp
  := fun r => Build_HProp (merely {z : C & prod (spectrum a z) (r = Cmod z)}).
Lemma spectrum_moduli_bound (a : A) : bound (spectrum_moduli a).
Lemma spectrum_moduli_inhabited (sep : SeparatesPoints) (a : A) : merely {r : R & spectrum_moduli a r}.
Definition spectral_radius (sep : SeparatesPoints) (a : A) : R
  := (completeness (spectrum_moduli a) (spectrum_moduli_bound a) (spectrum_moduli_inhabited sep a)).1.
Lemma spectrum_pow (a : A) (z : C) (n : nat) (hz : spectrum a z)
  : spectrum (npow a (S n)) (npow z (S n)).
Theorem gelfand_lower (sep : SeparatesPoints) (a : A) (n : nat)
  : pow (spectral_radius sep a) (S n) ≤ nrm (npow a (S n)).
Theorem gelfand_upper (sep : SeparatesPoints) (a : A) (R0 : R) (hR : spectral_radius sep a < R0)
  : merely {M : R & forall n, nrm (npow a n) ≤ M * pow R0 n}.
```

**Already in Quince.**

- `Algebra/AlgebraOver.IsAlgebra`; `Hierarchy/Power.npow`;
  `Reals/Pow.pow`.
- `Analysis/Complex`: `C_cring`, `C_decfield`, `C_of_R`, `Ci`;
  `Analysis/ComplexModulus.Cmod` and its lemmas.
- `Analysis/ComplexSeries` and `ComplexPowerSeries` for scalar series;
  nothing Banach-valued.
- Section 25's `liouville` and `C_derivable_pt_lim` are proposed shapes
  of its hint (Liouville row), not yet in Quince.
- `Algebra/RingUnits.ring_unit` is for commutative rings, so it does not
  serve a Banach algebra such as `B(X)`.

**Obstacles.**

- `SeparatesPoints` is the form in which Hahn–Banach enters: for a
  nonseparable algebra it comes from Hahn–Banach (b), so under section
  12's `HasPrimeFilters`, and in its complex form. The corrected row
  names Hahn–Banach (b) for this reason. A Banach-valued Cauchy theory
  (Shapiro's Lemma 6.19 states the Cauchy inequality for maps into a
  Banach space) would
  remove that hypothesis from nonemptiness, but Shapiro proves it through
  functionals too.
- Gelfand's upper bound needs Banach-valued contour integrals; no row
  holds them. Section 25's integrals are for `C`-valued functions. This
  is the largest step of the node; it may need its own sub-node with
  Shapiro's Definition 6.12 (the Riemann integral of a continuous
  Banach-valued map).
- `resolvent` is defined by cases on `ExcludedMiddle` (from
  `~ spectrum`, a double negation, to an inverse); a proposition-valued
  inverse is unique, so the value is data.
- A real Banach algebra can have elements with empty spectrum, which is
  why normed spaces (a) is stated over any scalars.

**Split.** The row is split (2026-11-21) into (a), steps 1–3; (b),
nonemptiness, step 4; (c), Gelfand's lower bound and the spectral
radius; (d), Banach-valued contour integrals and the upper bound. One
batch each.

**Row (a), landed 2026-11-21** as `Functional/BanachAlgebra` and
`Functional/BanachSpectrum`. Departures from the route above:
- The Neumann inverse is the fixed point of `z ↦ 1 + y z` (right
  inverse) and of `z ↦ 1 + z y` (left inverse), contractions of ratio
  `‖y‖`, by `banach_fixed_point` on `norm_dist nrm`; no series in `A`.
  `Functional/Neumann` does not apply: it is for real Banach spaces.
- `balg_invertible` is a Σ-type, not shown to be a proposition;
  `spectrum` is its negation, a proposition anyway.
- The spectrum's bound and the open resolvent set both come from
  `balg_invertible_open` (`‖b‖ ‖c − a‖ < 1`), the first around `−z 1`.
- In an `Example` of the class over `R`, give `(IsRing0 := R_ring)`:
  instance search otherwise takes the ring from `isalgebra_self`, and
  `isbanach_Rabs` does not unify with it.

**Row (b), landed 2026-11-21** as `Functional/Resolvent`,
`Functional/NormingFunctional` and `Functional/SpectrumNonempty`, with
`CLiouville.entire_vanishing_zero`. Departures from step 4:
- No `SeparatesPoints` and no global bound: `φ ∘ R` tends to `0` at
  infinity, so Cauchy's estimate on one large circle gives
  `φ (R 0) = 0`, and one norming functional of `R 0` (Axler 6.72, from
  `hahn_banach_complex`) gives `R 0 = 0`.
- The derivative of `φ ∘ R` is proved directly from the resolvent
  identity and `‖R w‖ ≤ 2 ‖R z‖` near `z`; no Banach-valued derivative.
- `ishprop_balg_invertible` (in `Resolvent`) makes the resolvent data
  by excluded middle, so (c) can define `R` on the resolvent set the
  same way.

**Row (c), landed 2026-11-21** as `Functional/SpectrumPow` and
`Functional/SpectralRadius`.
Departures from step 5 and the shapes above:
- No `SeparatesPoints`: `spectral_radius` takes
  `HasPrimeFilters ((A -> R) -> HProp)`, since `spectrum_moduli_inhabited`
  uses `spectrum_nonempty`.
- `spectrum_moduli a r` asks `Cmod z = r`, not `r = Cmod z`.
- `spectrum_pow` comes from `pow_minus_factor`: for central `c`,
  `aⁿ − cⁿ = (a − c) q = q (a − c)`; then `invertible_of_factor`.
- From `|z|ⁿ⁺¹ ≤ ‖aⁿ⁺¹‖` to the supremum without roots:
  `spectral_radius_approx` (a point of `σ(a)` within `ε` of `r(a)`)
  and `pow_diff_le` (`rⁿ⁺¹ − tⁿ⁺¹ ≤ (n + 1) rⁿ (r − t)`).
- The lower bound is on p. 54 of the notes, not p. 53.
- `spectrum_moduli` is the shapes' set of moduli; the name `radius_set`
  is `Analysis/Radius`'s.

**Row (d), split 2026-11-21** into (d1), Gelfand's formula, and (d2),
Banach-valued contour integrals (Shapiro's Definition 6.12), which the
holomorphic calculus of the next row still needs.

**Row (d1), landed 2026-11-21** as `Functional/DiscInverse`,
`Functional/DiscInverseSeries` and `Functional/GelfandFormula`.
Departures from step 5:
- No contour integral in `A`: in `w = 1/z`, `G w = (1 − w a)⁻¹`
  (`disc_inverse`) is invertible for `|w| r(a) < 1` (`disc_invertible`),
  and for each bounded functional `φ`, `φ ∘ G` is holomorphic there
  (`disc_inverse_deriv`).
- Its coefficients about `0` are `φ(aⁿ)`: the scalar series
  `Σ φ(aⁿ) wⁿ` sums to `φ (G w)` for `|w| ‖a‖ < 1`
  (`disc_inverse_series`), and `C_ps_unique` matches it with
  `holomorphic_analytic`'s expansion. `cauchy_estimate` on `|w| = 1/R₀`
  bounds them by `M R₀ⁿ`, with `M` from `Ccircle_bounded` applied to
  `‖G‖` (`disc_inverse_circle_bound`), the same for every `φ`.
- A norming functional at `aⁿ` gives `‖aⁿ‖ ≤ M R₀ⁿ` (`gelfand_upper`),
  so the bound takes `HasPrimeFilters`. No `n`-th roots and no limit.


**Row (d2), split 2026-11-21** into (d2a), the integral on an interval
(Definition 6.12, Lemma 6.13, Claim 6.14), and (d2b), contour integrals
(Definition 6.16, Lemma 6.17).

**Row (d2a), landed 2026-11-21** as `Functional/BanachRiemann`,
`Functional/BanachIntegral`, `Functional/BanachIntegralFunctional` and
`Analysis/RiemannSumLimit`. Departures from Definition 6.12:
- The sums are on `n + 1` equal pieces with left endpoints
  (`vec_riemann_seq`), and the map is taken uniformly continuous on
  `[a, b]` (`vec_uniform_continuity_ab`), not "integrable" by the
  oscillation sum; no Heine–Cantor for `V`-valued maps is proved.
- Cauchy by refinement: the sums on `p + 1` and `q + 1` pieces are each
  within `(b − a) e` of the sum on `(p + 1)(q + 1)` pieces
  (`vec_riemann_sum_refine`), so no general partitions are needed.
- `has_vec_integral` is the limit relation, unique; `vec_integral`
  takes `a ≤ b` and the modulus.
- Lemma 6.13's forward direction is `has_vec_integral_functional`
  against section 25's `C_has_integral`, for `|φ x| ≤ K ‖x‖`; it uses
  `riemann_sum_converges` (real sums on equal pieces converge to the
  Darboux integral). The converse is not proved.
- Claim 6.14 is only the bound `‖∫ f‖ ≤ (b − a) M`.

**Row (d2b), next.** Along a path `γ : [a, b] → C` with derivative
`γ'`, `∫_γ f := ∫_{[a, b]} γ'(t) f(γ(t))` (Definition 6.16, p. 50),
using `has_vec_integral` on `t ↦ scalar (γ' t) (f (γ t))`; its uniform
continuity has to come from that of `γ'` and of `f` on the image. Lemma
6.17 (ML) is `has_vec_integral_bound` with `M = sup ‖f ∘ γ‖ · sup |γ'|`
when `L(γ)` is taken as `(b − a) sup |γ'|`; with the exact length it
needs `∫ |γ'|`, which the equal-pieces integral does not give directly.
Section 25's paths (`Complex/CPath`, `CPathIntegral`) give the shapes.

**Checked against.** Shapiro, typeset 2025-12-10, pp. 45–54 (pp. 49–50 for (d2a), p. 49 rendered) (text, and
p. 51 rendered); the statements typechecked at `05b6a89`.

## Gelfand duality for commutative C*-algebras

**Statements.**

- Shapiro, Theorem 6.26 (Gelfand–Mazur), p. 54: a Banach algebra in
  which every nonzero element is invertible is `C`.
- Shapiro, Claim 8.22 and Proposition 8.25, p. 86: every proper ideal is
  contained in a maximal ideal (by Zorn's lemma); in a commutative Banach
  algebra the nonzero homomorphisms to `C` correspond to the maximal
  ideals. Theorem 8.27, p. 86: the maximal ideal space is compact
  Hausdorff, and `σ(a) = {h(a) | h ∈ Σ}`.
- Shapiro, Definition 8.28 and Theorem 8.29, p. 87: the Gelfand
  transform `â(φ) = φ(a)` maps `A` into `C(Σ)` as a homomorphism of norm
  `1` (the proof cites Conway).
- Shapiro, Theorem 8.36, p. 88, stated without proof: for a commutative
  C*-algebra the Gelfand transform is an isometric `*`-isomorphism onto
  `C(Σ)`.
- The holomorphic functional calculus: Shapiro, Theorem 6.33, p. 59, and
  Schnaubelt, Theorems 5.1 and 5.3, pp. 110 and 112 (the calculus, and
  `σ(f(T)) = f(σ(T))`).
- The row cites Schnaubelt for both targets. Schnaubelt's notes hold the
  holomorphic calculus (chapter 5) but not Gelfand duality; the
  corrected row adds Shapiro, where the Gelfand transform and Theorem
  8.36 are.

**Route.** A far target: the outline only.

1. Characters are bounded by the norm (`|φ a| ≤ ‖a‖`, since
   `φ(a) − z ≠ 0` off the spectrum).
2. Gelfand–Mazur: for each `a`, the spectrum holds some `z`
   (nonemptiness), and `a − z` is not invertible, so it is `0`.
3. The spectrum is the set of character values. One direction is direct;
   the other needs a maximal ideal containing `a − z`, so Zorn's lemma or
   a choice principle; take it as a hypothesis (`maxi` below), to be
   discharged by section 12's prime filter class or by separability.
4. The Gelfand transform is multiplicative and bounded by the norm.
5. For a C*-algebra: `‖a*a‖ = ‖a‖²` gives `r(a) = ‖a‖` for
   self-adjoint `a` (Gelfand's formula on `a^{2^n}`), hence the
   isometry; characters commute with the involution; the image is dense
   by the Stone–Weierstrass theorem and closed by isometry.
6. The holomorphic calculus is a separate target, through the
   Banach-valued contour integrals of the row above.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Class Star (A : Type) := star : A -> A.
Class IsCStarAlgebra (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A, Star A}
  (nrm : A -> R) := {
  cstar_banach :: IsBanachAlgebra (K := C) A Cmod nrm ;
  star_plus : forall a b : A, star (a + b) = star a + star b ;
  star_scalar : forall (z : C) (a : A), star (scalar z a) = scalar (Cconj z) (star a) ;
  star_mult : forall a b : A, star (a * b) = star b * star a ;
  star_star : forall a : A, star (star a) = a ;
  cstar_identity : forall a : A, nrm (star a * a) = nrm a * nrm a }.

(* in a section over Funext, ExcludedMiddle, IsBanachAlgebra (K := C) A Cmod nrm,
   comm : forall a b, a * b = b * a *)
Definition IsCharacter (phi : A -> C) : Type
  := prod (IsModuleHom (R := C) phi)
       (prod (forall a b, phi (a * b) = phi a * phi b) (phi 1 = 1)).
Definition characters : Type := {phi : A -> C & IsCharacter phi}.
Lemma character_bounded (phi : A -> C) (hp : IsCharacter phi) (a : A) : Cmod (phi a) ≤ nrm a.
Theorem gelfand_mazur (sep : SeparatesPoints nrm)
  (field : forall a : A, a <> 0 -> balg_invertible a)
  : forall a : A, merely {z : C & a = scalar z 1}.
Theorem spectrum_characters (sep : SeparatesPoints nrm) (a : A) (z : C)
  (maxi : forall a0 : A, ~ balg_invertible a0
     -> merely {phi : characters & phi.1 a0 = 0})
  : spectrum a z <-> merely {phi : characters & phi.1 a = z}.
Definition gelfand_transform (a : A) : characters -> C := fun phi => phi.1 a.
Lemma gelfand_transform_mult (a b : A) (phi : characters)
  : gelfand_transform (a * b) phi = gelfand_transform a phi * gelfand_transform b phi.
Lemma gelfand_transform_bound (a : A) (phi : characters) : Cmod (gelfand_transform a phi) ≤ nrm a.
(* in a section over IsCStarAlgebra A nrm and comm *)
Theorem gelfand_isometry (sep : SeparatesPoints nrm) (a : A) (M : R)
  (hM : forall phi : characters, Cmod (gelfand_transform a phi) ≤ M)
  : nrm a ≤ M.
Theorem gelfand_star (a : A) (phi : characters)
  : gelfand_transform (star a) phi = Cconj (gelfand_transform a phi).
```

**Already in Quince.**

- `Analysis/ComplexModulus.Cconj` and its laws (`Cconj_mult`,
  `Cconj_involutive`).
- `Topology/FunctionAlgebra` and `Probability/StoneWeierstrass`: the
  real Stone–Weierstrass theorem on a compact metric space.
- No involution class exists (`grep` for `Star`, `Involution`).

**Obstacles.**

- The character space is compact Hausdorff in the weak-* topology
  (Banach–Alaoglu, which is Tychonoff for compact Hausdorff spaces, so
  section 12's Tychonoff (b) and the prime ideal principle); it is
  metrisable only for separable `A`. Quince's Stone–Weierstrass theorem
  is for compact metric spaces and real functions, so the surjectivity
  of the transform needs a complex form with conjugation. Section 12's
  Stone-Weierstrass (c), added on 2026-10-22, is that form on compact
  metric spaces, which covers separable `A`; non-separable `A` needs a
  compact Hausdorff form, which no row holds.
  (c) landed on 2026-10-24 as `Probability/StoneWeierstrassComplex`
  (`stone_weierstrass_complex`, with `continuous_complex` and
  `uniform_closure_C` through `Cmod`).
- Step 3's maximal ideals need Zorn or the prime filter class; they
  enter as the hypothesis `maxi`.
- The row's two targets have no common route: Gelfand duality needs
  section 12's Tychonoff (b) and a complex Stone–Weierstrass theorem,
  the holomorphic calculus needs Banach-valued contour integrals. They
  are better two rows. The corrected row adds Tychonoff (b) as a
  prerequisite, and since 2026-10-22 also section 12's
  Stone-Weierstrass (c) and the `C(K, F)` row.

**Split.** (1) characters, Gelfand–Mazur and the transform, steps 1–4;
(2) C*-algebras and the isometry, step 5; (3) surjectivity, after a
complex Stone–Weierstrass theorem; (4) the holomorphic functional
calculus. Each is at least one batch; (3) and (4) wait for rows that do
not exist.

**Checked against.** Shapiro, pp. 54, 59 and 86–88 (text); Schnaubelt,
pp. 110–112 (text); the statements typechecked at `05b6a89`.
