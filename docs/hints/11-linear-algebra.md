# Hints: 11. Linear algebra

Hints for the original nodes of section 11 of the
[concept map](../concept-map/11-linear-algebra.md); [README.md](README.md) says what a
hint holds. Every node below has landed: the file stays because the
headers and ledger rows of `LinearAlgebra/` cite its routes, and
planning skips it. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. A declaration marked "proposed" does not
exist yet; a later node's block restates an earlier node's proposed
declarations only to typecheck.

The works cited are under NonCommercial terms (Axler's two books CC
BY-NC 4.0, Treil's CC BY-NC-ND 3.0), so they give statements only: the
routes below are this file's own, and nothing is ported from them.

## Dimension and rank–nullity (landed: route record)

**Statements.** Axler, *Linear Algebra Done Right*, 4th ed. (Springer,
2024), read in the author's open-access PDF of that edition (dated
16 August 2026):

- 2.22, p. 35: in a finite-dimensional space, a linearly independent
  list is no longer than any spanning list.
- 2.34, p. 44: any two bases have the same length; 2.35 defines the
  dimension as that length.
- 3.21, p. 62 (fundamental theorem of linear maps): for `T ∈ L(V, W)`
  with `V` finite-dimensional, `range T` is finite-dimensional and
  `dim V = dim null T + dim range T`.
- 3.26, p. 65: a homogeneous system with more variables than equations
  has a nonzero solution.

Axler proves 3.21 by extending a basis of `null T` to one of `V`
(2.32). Over `Fⁿ`, with elimination in Quince, the echelon form gives
both bases directly. That is the route of Treil, *Linear Algebra Done
Wrong* (author's PDF, version of 2017-09-04), chapter 2:
Proposition 3.1 (p. 48: columns are independent exactly when the
echelon form has a pivot in every column), Proposition 3.3 (p. 49:
bases have equal size), and section 7 (pp. 59–64): bases of the column
space and the null space read off the echelon form, Theorem 7.1
(`rank A = rank Aᵀ`) and Theorem 7.2 (`dim Ker A + rank A = n`).

**Route.**

1. Count the pivots. `IsPivoted U p` does not bound `p` by the number
   of rows `m`: once every row leads it holds for every `p ≥ m` (for
   `m = 0`, for every `p`). The pivot count is `min p m`;
   `pivoted_rows` turns `m ≤ p` into `IsPivoted U m`.
2. Wide systems (3.26). For pivoted `U` with fewer pivots than
   columns, peel the last column as `LinearSystem.pivoted_solvable`
   does. If no row leads there, the column is free: give it the
   coordinate `1` and solve the rest by `pivoted_solvable` on
   `matrix_init U` with the column negated as right side (its entries
   from row `p` down are zero by `pivoted_zero`). If row `r` leads
   there, recurse on `matrix_init U` with `r` pivots
   (`pivoted_init_last`) and extend by `0`. For general `A` with
   `m < n`, eliminate: `E A` has at most `m` pivots, and
   `equiv_solutions_mult` at `b = 0` moves the kernel vector back. For
   square `A`, `Invertible.square_elimination` gives the inverse or
   the elimination data with `p < n`; do not split
   `elimination_pivoted` again (S11-9, fixed 2026-10-23). In the second
   case `pivoted_kernel_nonzero` gives the kernel vector that
   `square_invertible_or_kernel` returns. Both landed on 2026-10-22 in
   `LinearAlgebra/KernelNonzero`, for Eigenvalue theory (c).
3. Steinitz by elimination (2.22). Let `vs : Fin k -> fvec n` be
   independent, each in the span of `ws : Fin l -> fvec n`. The goal
   `k ≤ l` is a proposition, so the kernel's `finite_choice` and `strip_truncations`
   give coefficient vectors `C j` with `fvec_rec ws (C j) = vs j`. If
   `l < k`, the `l × k` matrix with columns `C j` has a nonzero kernel
   vector `c` by step 2, and `fvec_rec vs c = fvec_rec ws (C c) = 0`
   contradicts independence. Decide `k ≤ l` by `leq_dichotomy`.
4. Step 3 both ways gives 2.34, and `has_dim_unique` after stripping
   the truncations.
   Since row (c) (2026-11-14) steps 3 and 4 are stated for any vector
   space `M` over `F` (step 3's proof never used `M = Fⁿ`); the `fvec`
   statements below are their instances, and a predicate on `fvec n`
   now needs `(R := F)` written so instance search does not pick `M`.
5. Images. `image (matrix_apply U) w` holds exactly when `w` vanishes
   from row `p` down: `pivoted_solvable` one way, `pivoted_zero` the
   other. So the first `min p m` standard basis vectors (indexed
   through `Hierarchy/FinOffset`'s `fin_of_nat`) are a basis of the image of `U`, and
   their images under `E⁻¹` a basis of the image of `A`.
   `matrix_rank` takes the count from `elimination_pivoted`.
6. Kernels, by the same peeling of the last column. A free column adds
   one dimension: with `w` solving `matrix_init U w = ` the column,
   `(v, t) ↦ (v + t w, t)` is `pivoted_kernel_free`. A leading column
   adds none: its row forces `t = 0` (`pivoted_kernel_lead`).
   Induction on `n` gives a kernel basis of length `n - min p m`.
7. Rank–nullity (3.21): `kernel_basis` and `image_basis` have lengths
   `n - r` and `r` with `r ≤ n`, and `has_dim_unique` turns any other
   dimensions into these.

**Lemmas in build order.**

```coq
(* in a section over `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F} *)
(* proposed *)
Definition is_basis {n k : nat} (P : fvec (R := F) n -> Type) (vs : Fin k -> fvec n) : Type
  := lin_indep (R := F) vs * (forall v, P v <-> span (R := F) vs v).
Definition has_dim {n : nat} (P : fvec (R := F) n -> Type) (d : nat) : Type
  := merely {vs : Fin d -> fvec n & is_basis P vs}.

Lemma pivoted_rows {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
  (h : (m <= p)%nat) : IsPivoted U m.
(* present since 2026-10-22, in LinearAlgebra/KernelNonzero, whose
   kernel_nonzero A is {v : fvec n & ((matrix_apply A v = 0) * (v <> 0))%type}:
   pivoted_kernel_nonzero U p (h : (p < n)%nat) : kernel_nonzero U
   square_invertible_or_kernel A : {B & matrix_inverse A B} + kernel_nonzero A *)
Theorem kernel_nonzero_wide {m n : nat} (A : matrix (R := F) m n) (h : (m < n)%nat)
  : {v : fvec n & ((matrix_apply A v = 0) * (v <> 0))%type}.
Theorem lin_indep_le_span {n k l : nat} (vs : Fin k -> fvec (R := F) n) (ws : Fin l -> fvec n)
  (hv : lin_indep (R := F) vs) (hs : forall j, span (R := F) ws (vs j)) : (k <= l)%nat.
Theorem basis_length_unique {n k l : nat} (P : fvec (R := F) n -> Type)
  (vs : Fin k -> fvec n) (ws : Fin l -> fvec n) (bv : is_basis P vs) (bw : is_basis P ws)
  : k = l.
Corollary has_dim_unique {n : nat} (P : fvec (R := F) n -> Type) (d d' : nat)
  : has_dim P d -> has_dim P d' -> d = d'.
Lemma has_dim_invertible {n : nat} (E E' : matrix (R := F) n n) (e : matrix_inverse E E')
  (P : fvec n -> Type) (d : nat) (h : has_dim P d)
  : has_dim (fun w => P (matrix_apply E' w)) d.
Lemma has_dim_full (n : nat) : has_dim (fun _ : fvec (R := F) n => Unit) n.

Theorem pivoted_image_iff {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
  (w : fvec m) : image (matrix_apply U) w <-> (forall i : Fin m, (p <= fin_to_nat i)%nat -> w i = 0).
Definition pivoted_kernel_free {m n : nat} (U : matrix (R := F) m (S n)) (p : nat)
  `{!IsPivoted U p} (nl : forall i, ~ is_leading (U i) (inr tt))
  : matrix_kernel U <~> matrix_kernel (matrix_init U) * F.
Definition pivoted_kernel_lead {m n : nat} (U : matrix (R := F) m (S n)) (r : Fin m)
  (lr : is_leading (U r) (inr tt))
  : matrix_kernel U <~> matrix_kernel (matrix_init U).
(* proposed *)
Definition matrix_rank {m n : nat} (A : matrix (R := F) m n) : nat
  := nat_min (snd (elimination_pivoted A).2).1 m.
Theorem image_basis {m n : nat} (A : matrix (R := F) m n)
  : {vs : Fin (matrix_rank A) -> fvec m & is_basis (image (matrix_apply A)) vs}.
Theorem kernel_basis {m n : nat} (A : matrix (R := F) m n)
  : {vs : Fin (n - matrix_rank A) -> fvec n & is_basis (kernel (eB := 0) (matrix_apply A)) vs}.
Lemma rank_le_cols {m n : nat} (A : matrix (R := F) m n) : (matrix_rank A <= n)%nat.
Theorem rank_nullity {m n : nat} (A : matrix (R := F) m n) (dk dr : nat)
  (hk : has_dim (kernel (eB := 0) (matrix_apply A)) dk) (hr : has_dim (image (matrix_apply A)) dr)
  : (dk + dr)%nat = n.
Lemma rank_mult_invertible {m n : nat} (E E' : matrix (R := F) m m) (e : matrix_inverse E E')
  (A : matrix m n) : matrix_rank (matrix_mult E A) = matrix_rank A.
```

**Already in Quince.**

- `VectorSpace`: `span`, `span_in`, `span_least`, `lin_indep`,
  `span_fbasis`, `lin_indep_fbasis`, `matrix_col`,
  `matrix_apply_columns`, `image_matrix_apply` (the image is the span
  of the columns); `LinearMap.lin_indep_injective`.
- `Echelon`: `IsPivoted`, `is_leading`, `pivoted_lead_lt`,
  `matrix_init`; `Elimination.elimination_pivoted` (the count `p` is
  its last component).
- `LinearSystem`: `pivoted_solvable`, `pivoted_init_nolast`,
  `pivoted_init_last`, `below_last_zero`, `leading_last_dec`; steps 2
  and 6 follow `pivoted_solvable`'s induction.
- `Solutions`: `matrix_kernel`, `equiv_solutions_mult`,
  `equiv_solutions_kernel`; `LinearMap`: `matrix_inverse`,
  `isequiv_matrix_apply`.
- `Invertible`: `matrix_invertible_dec`; `Hierarchy/FinOffset`: `fin_of_nat`.
- `Combinatorics/FiniteDecidable`'s `finite_choice` for step 3;
  `Combinatorics/FinSearch.search_fin`.

**Obstacles.**

- No `ExcludedMiddle` or choice beyond finite choice: everything
  computes from `DecidablePaths F`. A subspace given by an arbitrary
  predicate has no computed basis, so bases are built for images and
  kernels only, and elsewhere `has_dim P d` is a hypothesis.
- `span` is truncated: coefficients come from `finite_choice`, and the
  goals they serve (`≤` on `nat`, `has_dim`) are propositions.
- Write `lin_indep (R := F)` and `span (R := F)`. A binder `fvec n`
  whose ring is fixed only by a module class can elaborate as a vector
  of matrix rows, since `Scalar R (matrix m n)` is found first (met while
  checking the dual node below).
- `Fin (S n)` is `Fin n + Unit`, the last column `inr tt`, as in
  `LinearSystem`.
- `Dimension` and `RankNullity` are free names in `LinearAlgebra/`.

**Split.** (a) `LinearAlgebra/Dimension`, steps 1–4, through
`has_dim_full`; (b) `LinearAlgebra/RankNullity`, steps 5–7. Each is
one batch, (a) first. (a) landed on 2026-10-23 with the statements
above, `is_basis` and `has_dim` as proposed, and two more:
`is_basis_invertible` (the basis form of `has_dim_invertible`) and
`is_basis_fbasis`; `KernelNonzero.kernel_nonzero_mult` moves a kernel
vector of `E A` back to `A`, as step 2 says. (b) landed on
2026-10-23 by another route than steps 5–6: `PivotedBases.pivoted_bases`
peels the last column once for both bases (a leading column adds the
column to the image's basis, a free one adds `(w, −1)` to the kernel's,
with `U' w` the column), so the two lengths add to `n` at each step and
no `min p m` or `pivoted_image_iff` is needed. `RankNullity.bases`
moves them to any `A`; `matrix_rank` is the image's length (not
`nat_min`), `matrix_nullity` the kernel's, with `nullity_plus_rank`,
`rank_nullity`, `rank_le_cols` and `rank_mult_invertible` as proposed,
and `image_basis`, `kernel_basis` the record's fields `mb_image_basis`,
`mb_kernel_basis`.

**Checked against.** Axler, 4th ed., pp. 35, 44, 62 and 65 (text; p. 62
rendered); Treil, pp. 48–49 and 59–64 (text; p. 64 rendered); the
statements typechecked at `05b6a89`.

## Dual spaces (landed: route record)

**Statements.** Axler, 4th ed., section 3F, read in the same PDF:

- 3.110–3.111, p. 105: the dual space `V′ = L(V, F)`, and
  `dim V′ = dim V`.
- 3.112, p. 106: the dual basis `φ₁, …, φₙ` of `v₁, …, vₙ`, with
  `φⱼ(vₖ)` one when `k = j` and zero otherwise; 3.114, p. 106:
  `v = φ₁(v) v₁ + ⋯ + φₙ(v) vₙ`; 3.116, p. 107: the dual basis is a
  basis of `V′`.
- 3.118, p. 107: the dual map `T′(φ) = φ ∘ T`; 3.120, p. 108, its
  algebraic properties; 3.132, p. 113: the matrix of `T′` is the
  transpose of the matrix of `T`.
- 3.121, p. 109: the annihilator `U⁰`, the functionals vanishing on
  `U`; 3.125, p. 110: `dim U⁰ = dim V - dim U`.
- 3.128, p. 111: `null T′ = (range T)⁰`; 3.130, p. 112:
  `range T′ = (null T)⁰`; 3.133, p. 114: column rank equals row rank.
- Exercise 3F.32, p. 118: `Λ : V → V″`, `(Λv)(φ) = φ(v)`, is linear,
  commutes with double duals of operators, and is an isomorphism when
  `V` is finite-dimensional.

**Route.**

1. `fvec n` is its own dual through the dot product: `a ↦ dot a`, back
   by `φ ↦ (φ (fbasis n j))ⱼ` (`fvec_decompose` and linearity).
   `IsModuleHom (dot a)` is not in Quince; add it to `DotProduct`.
2. The dual basis of the columns of an invertible `V` is the rows of
   `W = V⁻¹`: `dual_basis W i v` is the `i`-th entry of `W v`. Then
   `W V = 1` is 3.112's defining property, and `V (W v) = v`, read by
   `matrix_apply_columns`, is 3.114. For 3.116, expand
   `φ v = φ (Σ (W v)ᵢ · Vᵢ)` by linearity; independence follows by
   testing on the columns of `V`.
3. The dual map is precomposition, and `dot_matrix_apply` with
   `dot_comm` turns `dot w ∘ A` into `dot (Aᵀ w)`: 3.132 in the
   identification of step 1.
4. The double dual (3F.32) is stated without a module structure on
   the dual: a `Ψ` additive and homogeneous on linear functionals is
   evaluation at exactly one `v`. Take `v j = Ψ (coordinate j)`;
   uniqueness because the coordinate functionals separate points.
5. Annihilators, read through step 1: `annihilator P a` says
   `dot a v = 0` on `P`. 3.128(a), `annihilator_image`, is the
   definition unfolded with step 3.
6. Row rank (3.133) by elimination, as in Treil's Theorem 7.1: the
   image of `Aᵀ` equals that of `(E A)ᵀ = Aᵀ Eᵀ`
   (`image_mult_invertible_r`), which is spanned by the `min p m`
   nonzero rows of the pivoted `E A`. Those rows are independent
   (`pivoted_rows_indep`: their leading columns increase), so
   `rank Aᵀ = rank (E A) = rank A` by `rank_mult_invertible`. Axler's
   route through 3.125 and 3.128 would be circular here, since 3.125
   for a span needs the row rank of the matrix of its basis.
7. 3.125: if `vs` is a basis of `P`, then `annihilator P` is the
   kernel of the `d × n` matrix with rows `vs`, of rank `d` by step 6,
   so rank–nullity gives `n - d`.
8. 3.130(b): `image Aᵀ` lies in the annihilator of `kernel A`
   (`dot (Aᵀ w) v = dot w (A v)`), both have dimension `rank A`, and
   `has_dim_sub_eq` closes. That lemma (2.39 for a subspace of a
   subspace) decides membership of `v` in the span of `P`'s basis by
   `solutions_dec`; if `v` is outside it, the basis and `v` are `d + 1`
   independent vectors in `Q`, against `lin_indep_le_span`.

**Lemmas in build order.**

```coq
(* in a section over `{Funext} {R : Type} `{IsCommutativeRing R} *)
(* proposed *)
Definition dual_space (n : nat) : Type
  := {phi : fvec (R := R) n -> R & IsModuleHom (R := R) phi}.
Global Instance ismodulehom_dot {n : nat} (a : fvec (R := R) n)
  : IsModuleHom (R := R) (dot a).
Definition functional_of {n : nat} (a : fvec (R := R) n) : dual_space n
  := (dot a; ismodulehom_dot a).
Theorem equiv_dual (n : nat) : fvec (R := R) n <~> dual_space n.
Example equiv_dual_apply {n : nat} (a : fvec (R := R) n) : (equiv_dual n a).1 = dot a.
(* proposed: the dual basis of the columns of an invertible V is the rows of W = V⁻¹ *)
Definition dual_basis {n : nat} (W : matrix (R := R) n n) (i : Fin n) : fvec n -> R
  := fun v => matrix_apply W v i.
Lemma dual_basis_kronecker {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
  (i j : Fin n) : dual_basis W i (matrix_col V j) = kronecker n i j.
Theorem dual_basis_coefficients {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
  (v : fvec n) : v = fvec_rec n (matrix_col V) (fun i => dual_basis W i v).
Theorem dual_basis_expand {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
  (phi : fvec (R := R) n -> R) `{!IsModuleHom (R := R) phi} (v : fvec n)
  : phi v = sum_fin n (fun i => phi (matrix_col V i) * dual_basis W i v).
Theorem dual_basis_indep {n : nat} (V W : matrix (R := R) n n) (p : matrix_inverse V W)
  (c : fvec n) (z : forall v, sum_fin n (fun i => c i * dual_basis W i v) = 0) : c = 0.
(* proposed *)
Definition dual_map {m n : nat} (A : matrix (R := R) m n) (phi : fvec m -> R) : fvec n -> R
  := fun v => phi (matrix_apply A v).
Theorem dual_map_transpose {m n : nat} (A : matrix (R := R) m n) (w : fvec m)
  : dual_map A (dot w) = dot (matrix_apply (matrix_transpose A) w).
Theorem double_dual {n : nat} (Psi : (fvec (R := R) n -> R) -> R)
  (hplus : forall phi psi, IsModuleHom (R := R) phi -> IsModuleHom (R := R) psi
           -> Psi (fun v => phi v + psi v) = Psi phi + Psi psi)
  (hscal : forall r phi, IsModuleHom (R := R) phi -> Psi (fun v => r * phi v) = r * Psi phi)
  : Contr {v : fvec n & forall phi, IsModuleHom (R := R) phi -> Psi phi = phi v}.

(* in a section over `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F},
   with the dimension node's is_basis, has_dim and matrix_rank *)
(* proposed: the annihilator, read through equiv_dual *)
Definition annihilator {n : nat} (P : fvec (R := F) n -> Type) (a : fvec n) : Type
  := forall v, P v -> dot a v = 0.
Global Instance issubmodule_annihilator {n : nat} (P : fvec (R := F) n -> Type)
  : IsSubmodule (R := F) (annihilator P).
Theorem annihilator_image {m n : nat} (A : matrix (R := F) m n) (w : fvec m)
  : annihilator (image (matrix_apply A)) w <-> kernel (eB := 0) (matrix_apply (matrix_transpose A)) w.
Lemma image_mult_invertible_r {m n : nat} (A : matrix (R := F) m n) (E E' : matrix n n)
  (e : matrix_inverse E E') (w : fvec m)
  : image (matrix_apply (matrix_mult A E)) w <-> image (matrix_apply A) w.
Lemma pivoted_rows_indep {m n : nat} (U : matrix (R := F) m n) (p : nat) `{!IsPivoted U p}
  (hp : (p <= m)%nat)
  : lin_indep (R := F) (fun i : Fin p => U (fin_of_nat (fin_to_nat i)
                                           (lt_lt_leq_trans (is_bounded_fin_to_nat i) hp))).
Theorem rank_transpose {m n : nat} (A : matrix (R := F) m n)
  : matrix_rank (matrix_transpose A) = matrix_rank A.
Theorem has_dim_annihilator {n : nat} (P : fvec (R := F) n -> Type) (d : nat)
  (h : has_dim P d) : has_dim (annihilator P) (n - d).
Lemma has_dim_sub_eq {n : nat} (P Q : fvec (R := F) n -> Type) `{!IsSubmodule (R := F) Q}
  (d : nat) (sub : forall v, P v -> Q v) (hP : has_dim P d) (hQ : has_dim Q d)
  (v : fvec n) (q : Q v) : P v.
Theorem annihilator_kernel {m n : nat} (A : matrix (R := F) m n) (a : fvec n)
  : annihilator (kernel (eB := 0) (matrix_apply A)) a <-> image (matrix_apply (matrix_transpose A)) a.
```

**Already in Quince.**

- `DotProduct`: `dot`, `dot_comm`, `dot_plus_l`, `dot_scalar_l`,
  `dot_fbasis_r`, `dot_fvec_rec_l`, `dot_matrix_apply` (step 3).
- `FreeModule`: `fbasis`, `kronecker`, `fvec_decompose`;
  `FreeModuleRec`: `fvec_rec`, `fvec_rec_unique`, `fvec_hom_ext`.
- `Algebra/MatrixTranspose`: `matrix_transpose`,
  `matrix_transpose_mult`, `matrix_transpose_identity`;
  `LeastSquares.transpose_apply_col` (row `j` of `Aᵀ w` is
  `dot (matrix_col A j) w`).
- `LinearMap`: `matrix_of_hom`, `equiv_matrix_hom` (linear maps
  `Fⁿ → Fᵐ` are matrices), `matrix_inverse`; `Invertible`:
  `left_inverse_invertible`; `Hierarchy/FinOffset`: `fin_of_nat`.
- `LinearSystem.solutions_dec` decides span membership for step 8.
- `DotProduct.dot_transpose_apply` is step 3's identity; it was moved
  down from `Optimization/LeastSquaresConvex` on 2026-10-23.
- (a) landed as `LinearAlgebra/Dual` on 2026-10-23: `dual_space`,
  `ismodulehom_dot`, `functional_of`, `dual_hom_dot`, `equiv_dual`,
  `dual_basis`, `ismodulehom_dual_basis`, `matrix_apply_inverse`,
  `matrix_apply_fbasis`, `dual_basis_kronecker`,
  `dual_basis_coefficients`, `dual_basis_expand`, `dual_basis_indep`,
  `dual_map`, `ismodulehom_dual_map`, `dual_map_transpose`,
  `ismodulehom_sum_fin`, `double_dual_eval` and `double_dual`, with
  the statements of the block above. The last three moved to
  `LinearAlgebra/DoubleDual` on 2026-10-29.

**Obstacles.**

- `dual_space` is a sigma type used once as the carrier of a subobject,
  as `hierarchy.md` allows. It gets no module instances; the double
  dual is stated through `Psi`'s linearity on linear functionals
  instead. (c) gave `V′` its module structure, as below.
- (c) landed on 2026-11-14 as `LinearAlgebra/Functionals` and
  `DualDimension`. `functionals M` is the sigma type of linear
  functionals on any module `M`, made a module as the submodule
  (`issubmodule_functionals`) of the pointwise operations restricted to
  `M → R`, so `dual_space n` is `functionals (fvec n)` by definition.
  The dual map of a linear `T` is `dual_hom T`; Axler's `Λ` is
  `evaluation_map`, and 3F.32(b) holds for any linear `T : M → N`.
  3.111 for `Fⁿ` goes through 3.116 (`is_basis_dual_functional`, from
  `dual_basis_indep` and `dual_basis_expand`), not through 3.72, so it
  holds over any commutative ring; uniqueness of the dimension needs a
  decidable field. 3.132 is `dual_hom_matrix_transpose`, the matrix of
  `A` in the bases of the columns of `V` and `V'` being `W' A V`.
- The annihilator through the dot product is, over an ordered field,
  the orthogonal complement. A later "orthogonal complement" should be
  this definition, not a second one.
- The `fvec n` elaboration trap of the node above: `phi : fvec n -> R`
  with `IsModuleHom (R := R) phi` elaborated `phi` on matrix rows until
  written `fvec (R := R) n`.
- Ring-level part (steps 1–4) over any commutative ring; steps 5–8
  need the dimension node, so `DecidablePaths F`.

**Split.** (a) `LinearAlgebra/Dual`, steps 1–4, one batch, independent
of the dimension node; (b) `LinearAlgebra/Annihilator`, steps 5–8, one
batch after the dimension node.
Both landed on 2026-10-23. (b) took another route for step 6: each
column of `A` is a combination of a basis of `A`'s image, of length
`rank A`, so every `Aᵀ w` lies in the span of the `rank A` rows of the
coefficient matrix, and `lin_indep_le_span` gives
`rank_transpose_le : rank Aᵀ ≤ rank A`; `matrix_transpose_transpose`
gives the converse. `image_mult_invertible_r` and `pivoted_rows_indep`
were not needed and do not exist. `has_dim_sub_eq` takes
`forall v, IsHProp (P v)` in place of `IsSubmodule Q`, since `has_dim`
is truncated, and decides span membership by `span_dec`; it extends
the basis by `lin_indep_snoc`.

**Checked against.** Axler, 4th ed., pp. 105–114 and 118 (text;
pp. 107 and 111 rendered); Treil, p. 64 (rendered) for step 6; the
statements typechecked at `05b6a89`.

## Dual spaces (b2)

**Statements.** Axler, *Linear Algebra Done Right*, 4th ed. (2024). The
dual space is 3.110 (p. 105), the dual map 3.118 (p. 107), the annihilator
`U⁰` 3.121 (p. 109), and the quotient map `π : V → V/U` 3.104 (p. 101).

- F1. Exercise 3F.31(a), p. 117: for a subspace `U` of `V` with inclusion
  `i : U → V`, so that `i′ ∈ L(V′, U′)`, `null i′ = U⁰`. *Departure:* stated
  for a submodule `P` of any module `M` over a commutative ring `R`, as
  `LinearAlgebra/Functionals` states the dual; the proof uses no field
  and no finiteness.
- F2. Exercise 3F.31(b), p. 117: if `V` is finite-dimensional, then
  `range i′ = U′`. *Departure:* stated for a subspace `P` of `Fⁿ` over a
  field with decidable equality, the setting of `LinearAlgebra/Annihilator`.
  A finite-dimensional `V` is isomorphic to `Fⁿ`; transporting F2 along
  that isomorphism is not part of this row.
- F3. Exercise 3F.33, p. 118: with `π′ ∈ L((V/U)′, V′)`, (a) `π′` is
  injective, (b) `range π′ = U⁰`, (c) `π′` is an isomorphism from `(V/U)′`
  onto `U⁰`. Axler notes there that no space need be finite-dimensional.
  *Departure:* any module over a commutative ring, as in F1.
- Not stated: Exercise 3F.31(c), p. 117 (`ĩ′` an isomorphism from `V′/U⁰`
  onto `U′`). The row leaves it out, and so does this hint.

**Route.**

1. Define the annihilator of `P` inside `functionals M` (L1). This is
   Axler's 3.121 for any module. Prove that it is a submodule (L2) with
   `issubmodule_criterion`. At `M = Fⁿ`, L4 says it agrees with
   `Annihilator`'s `annihilator P a` through `functional_of a`. The two
   sides are the same type, and L4's proof is `(idmap, idmap)`.
2. F1: a functional on `submodule_carrier P` is zero exactly when it
   vanishes at every `(m; p)`. Both directions are `path_functionals`
   and `ap` of evaluation. The scratch file proves F1.
3. F3(a): two functionals on `qm_carrier P` that agree after `qm_class P`
   agree everywhere, by `Quotient_ind_hprop` (a path of reals is an
   h-proposition). The scratch file proves it.
4. F3(b): in the forward direction, `ψ ∘ qm_class` vanishes on `P` by
   `qm_class_sub` and the linearity of `ψ`. In the reverse direction,
   `φ ∈ U⁰` lifts through `qm_rec` (L3), and L3's computation rule
   `dual_qm_lift_class` holds by `idpath`.
5. F3(c): the forward map sends `ψ` to `dual_hom (qm_class P) ψ` with
   F3(b)'s proof of membership. The inverse is L3. One round trip is L3's
   computation rule; the other is F3(a). Linearity comes from
   `ismodulehom_dual_hom`. Once the equivalence is defined from its forward
   map, `equiv_dual_quotient_apply` holds by `idpath`.
6. F2: the goal `image …` is a mere proposition, so take a basis
   `vs : Fin d → Fⁿ` of `P` out of `has_dim P d`. L5: the `d × n` matrix
   whose rows are `vs` has rank `d`. Its transpose has the independent
   `vs j` as columns, so `has_dim_image` and `has_dim_unique` give rank
   `d`, and `rank_transpose` carries that over. `has_dim_annihilator`
   proves the same step inside its proof (an `assert` named `er`), but
   does not export it. L6: the image of `matrix_apply vs` in `Fᵈ` then has
   dimension `d`, and `has_dim_sub_eq` against `has_dim_full` puts every
   `c` in it. Take `c j = ψ (vs j)` and `a` with `matrix_apply vs a = c`,
   that is `dot (vs j) a = ψ (vs j)`. L7: for `u = Σ c_j vs_j`,
   `ψ u = Σ c_j ψ (vs j)`, by `sum_fin_hom`. So `functional_of a` agrees
   with `ψ` on `P`, and `path_functionals` closes the goal.

Tested by hand: `n = 2` and `P = span e₁`. The matrix is `[1 0]`, of rank
1, and `ψ e₁ = 3` is extended by `a = (3, t)` for any `t`. A functional `φ`
has `i′ φ = 0` exactly when `φ e₁ = 0`, which is `φ ∈ U⁰`, as F1 says.

**Lemmas in build order.** Imports and contexts:

```coq
From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring Field DecField.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import KernelImage Module ModuleHom Submodule QuotientModule
  FreeModule FreeModuleRec Matrix MatrixRing.
From Quince.LinearAlgebra Require Import VectorSpace LinearMap DotProduct Dual Functionals
  Dimension RankNullity Annihilator.

Local Open Scope hierarchy_scope.

Section AnyModule.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}
    {M : Type} `{Plus M, Zero M, Neg M, Scalar R M} `{!IsLeftModule R M}
    (P : M -> Type) `{!IsSubmodule (R := R) P}.
```

L1. `U⁰ = {φ ∈ M′ : φ m = 0 for m ∈ P}`, with a test that `0 ∈ U⁰`.

```coq
Definition functional_annihilator (phi : functionals M) : Type
  := forall m, P m -> phi.1 m = 0.

Example functional_annihilator_zero : functional_annihilator 0
  := fun m _ => idpath.
```

L2. `U⁰` is a submodule of `M′`.

```coq
Global Instance issubmodule_functional_annihilator
  : IsSubmodule (R := R) functional_annihilator.
Admitted.
```

F1. `i′ φ = 0 ⇔ φ ∈ U⁰` (proved).

```coq
Theorem kernel_dual_hom_incl (phi : functionals M)
  : dual_hom (pr1 : submodule_carrier P -> M) phi = 0 <-> functional_annihilator phi.
Proof.
  split.
  - intros e m p. exact (ap (fun psi => psi.1 (m; p)) e).
  - intro h. apply path_functionals. intro u. exact (h u.1 u.2).
Qed.
```

L3. The functional on `M/P` induced by `φ ∈ U⁰`, with its computation rule.

```coq
Definition dual_qm_lift (phi : functionals M) (h : functional_annihilator phi)
  : functionals (qm_carrier P)
  := (qm_rec P phi.1 (IsModuleHom0 := phi.2) h;
      ismodulehom_qm_rec P phi.1 (IsModuleHom0 := phi.2) h).

Example dual_qm_lift_class (phi : functionals M) (h : functional_annihilator phi) (m : M)
  : (dual_qm_lift phi h).1 (qm_class P m) = phi.1 m := idpath.
```

F3(a). `π′` is injective (proved).

```coq
Theorem dual_hom_qm_class_injective (psi psi' : functionals (qm_carrier P))
  (e : dual_hom (qm_class P) psi = dual_hom (qm_class P) psi') : psi = psi'.
Proof.
  apply path_functionals. srapply Quotient_ind_hprop. intro m.
  exact (ap (fun phi => phi.1 m) e).
Qed.
```

F3(b). `range π′ = U⁰`.

```coq
Theorem image_dual_hom_qm_class (phi : functionals M)
  : image (dual_hom (qm_class P)) phi <-> functional_annihilator phi.
Admitted.
```

F3(c). `π′ : (M/P)′ ≅ U⁰`, linear, acting as `π′`.

```coq
Theorem equiv_dual_quotient
  : functionals (qm_carrier P) <~> submodule_carrier functional_annihilator.
Admitted.

Example equiv_dual_quotient_apply (psi : functionals (qm_carrier P))
  : (equiv_dual_quotient psi).1 = dual_hom (qm_class P) psi.
Admitted.

Global Instance ismodulehom_equiv_dual_quotient
  : IsModuleHom (R := R) equiv_dual_quotient.
Admitted.
```

From here on the field is decidable and `M = Fⁿ`:

```coq
Section FiniteDim.

  Context `{Funext} {F : Type} `{IsDecField F} `{!DecidablePaths F}.
```

L4. At `Fⁿ`, `functional_of a ∈ U⁰ ⇔ a ∈ annihilator P` (proved).

```coq
Lemma functional_annihilator_dot {n : nat} (P : fvec (R := F) n -> Type) (a : fvec (R := F) n)
  : functional_annihilator P (functional_of a) <-> annihilator P a.
Proof. exact (idmap, idmap). Qed.
```

L5. The `d × n` matrix whose rows are a basis of `P` has rank `d`.

```coq
Lemma matrix_rank_basis_rows {n d : nat} (P : fvec (R := F) n -> Type)
  (vs : Fin d -> fvec (R := F) n) (b : is_basis P vs)
  : matrix_rank (vs : matrix d n) = d.
Admitted.
```

L6. That matrix maps `Fⁿ` onto `Fᵈ`.

```coq
Lemma matrix_apply_basis_rows_surj {n d : nat} (P : fvec (R := F) n -> Type)
  (vs : Fin d -> fvec (R := F) n) (b : is_basis P vs) (c : fvec (R := F) d)
  : image (matrix_apply (vs : matrix d n)) c.
Admitted.
```

L7. `ψ u = Σ_j c_j ψ(v_j)` for `u = Σ_j c_j v_j`.

```coq
Context {n : nat} (P : fvec (R := F) n -> Type) `{!IsSubmodule (R := F) P}.

Lemma functional_basis_expand {d : nat} (vs : Fin d -> fvec (R := F) n) (b : is_basis P vs)
  (psi : functionals (submodule_carrier P)) (u : submodule_carrier P) (c : fvec (R := F) d)
  (e : u.1 = fvec_rec d vs c)
  : psi.1 u = sum_fin d (fun j => c j * psi.1 (vs j; snd (snd b (vs j)) (span_in vs j))).
Admitted.
```

F2. `range i′ = U′` for a subspace of `Fⁿ`.

```coq
Theorem image_dual_hom_incl (d : nat) (h : has_dim P d)
  (psi : functionals (submodule_carrier P))
  : image (dual_hom (pr1 : submodule_carrier P -> fvec (R := F) n)) psi.
Admitted.
```

**Already in Quince.**

- `LinearAlgebra/Functionals`: `functionals M` (linear maps to `R` as a
  sigma type), `path_functionals`, `dual_hom` (the dual map, `T′`),
  `ismodulehom_dual_hom`, `dual_hom_compose`.
- `Algebra/Submodule`: `submodule_carrier`, `ismodulehom_submodule_incl`,
  `issubmodule_criterion`.
- `Algebra/QuotientModule`: `qm_carrier`, `qm_class`, `qm_rec`,
  `ismodulehom_qm_rec`, `qm_class_sub` (`P m → qm_class m = 0`),
  `qm_rec_unique`. `kernel_qm_class`, the converse, needs `Univalence`,
  and this route does not need it.
- `Algebra/KernelImage`: `image f y`, merely a preimage.
- `LinearAlgebra/Dual`: `functional_of`.
- `LinearAlgebra/Annihilator`: `annihilator` (vectors `a` of `Fⁿ`, through
  `dot`), `has_dim_sub_eq`, `rank_transpose`, `has_dim_annihilator`,
  `annihilator_kernel`.
- `LinearAlgebra/RankNullity`: `matrix_rank`, `has_dim_image`,
  `has_dim_kernel`. `LinearAlgebra/Dimension`: `has_dim` (merely a
  basis), `is_basis`, `has_dim_full`, `has_dim_unique`.
- `LinearAlgebra/VectorSpace`: `span_in`. `Algebra/FreeModuleRec`:
  `fvec_rec`. `Combinatorics/ListSum`: `sum_fin`, `sum_fin_hom`.
- `LinearAlgebra/DualDimension`: `functionals_fvec_rec_at`, L7's pattern
  for a sum of functionals evaluated at a vector, and `has_dim_dual`.

Quince lacks an annihilator inside the dual of an arbitrary module (the
present one is a set of vectors of `Fⁿ`), and any statement about the dual
of an inclusion or of a quotient map.

**Obstacles.** Nothing classical. F2 needs decidable equality on `F`, as
all of `Annihilator` does. `has_dim` gives the basis merely, which is
enough because `image` is a mere proposition. Pitfalls: "Instance search:
missing or wrong instances". `qm_rec P phi.1` did not find
`IsModuleHom phi.1` from the sigma type, so pass `(IsModuleHom0 := phi.2)`,
as L3 does. `Quotient_ind_hprop` needs HoTT's `Colimits.Quotient`
imported.

**Split.**

- (x1) Any module: L1–L3, F1, F3; Exercises 3F.31(a) and 3F.33(a)–(c),
  pp. 117–118, with 3.121, p. 109.
- (x2) Subspaces of `Fⁿ`: L4–L7, F2; Exercise 3F.31(b), p. 117. Needs (x1)
  for L1.

**Faults in the source.** None found. The note under 3F.33 says no space
need be finite-dimensional, and (x1)'s route is consistent with it.

**Checked against.** Axler, *Linear Algebra Done Right*, 4th ed. (2024), pp.
101, 105, 107, 109 (page text), pp. 117–118 (rendered pages). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Dual spaces (b3)

**Statements.**

- F1. Over the reals, `rank (A Aᵀ) = rank A` for any matrix `A`.
  Soudry et al., arXiv 1710.10345v7, Appendix C.5, proof of Lemma 18,
  p. 42, uses it without proof ("for any matrix A"). The paper states no
  field; the statement holds over any ordered field and fails over the
  two-element field (Example below).
- F2. The step under it, here: `null (Aᵀ A) = null A` over an ordered
  field, since `vᵀ Aᵀ A v = ‖A v‖²`.

**Route.**

1. `dot v ((AᵀA) v) = dot (A v) (A v)` (`dot_gram_apply`), from
   `DotProduct.dot_matrix_apply`-style transposition.
2. F2 (`kernel_gram`): if `AᵀA v = 0` then `‖A v‖² = 0`, so `A v = 0`
   by `EuclideanNorm.dot_self_zero`; the converse is linearity.
3. `rank (AᵀA) = rank A` (`rank_gram`): equal kernels have equal
   nullity (`has_dim_kernel`, `has_dim_unique` through
   `Dimension.is_basis_iff`), and both matrices have `n` columns, so
   `nullity_plus_rank` gives equal ranks.
4. F1 (`rank_mult_transpose`): `A Aᵀ = gram Aᵀ` up to
   `matrix_transpose_transpose`; then `rank_gram Aᵀ` and
   `Annihilator.rank_transpose`.

**Lemmas in build order.** In a section over
`` `{Funext} {F : Type} `{IsOrderedField F} `{!DecidablePaths F} ``.

L1. `vᵀ (AᵀA) v = ‖A v‖²`; L2. F2; L3. `rank (AᵀA) = rank A`; L4. F1.

```coq
Lemma dot_gram_apply {m n : nat} (A : matrix (R := F) m n) (v : fvec n)
  : dot v (matrix_apply (gram A) v) = dot (matrix_apply A v) (matrix_apply A v).
Lemma kernel_gram {m n : nat} (A : matrix (R := F) m n) (v : fvec n)
  : kernel (eB := 0) (matrix_apply (gram A)) v <-> kernel (eB := 0) (matrix_apply A) v.
Theorem rank_gram {m n : nat} (A : matrix (R := F) m n)
  : matrix_rank (gram A) = matrix_rank A.
Theorem rank_mult_transpose {m n : nat} (A : matrix (R := F) m n)
  : matrix_rank (matrix_mult A (matrix_transpose A)) = matrix_rank A.
```

Test, typechecked with a real proof: over the two-element field,
`A = (1 1)` has rank `1` and `A Aᵀ = (1 + 1) = (0)` has rank `0`, so the
ordered field is needed.

```coq
(* in RankNullity's Bool section, with its Local Existing Instances *)
Example rank_mult_transpose_bool `{Funext}
  : (matrix_rank (F := Bool) (fun (_ : Fin 1) (_ : Fin 2) => true),
     matrix_rank (F := Bool) (matrix_mult (fun (_ : Fin 1) (_ : Fin 2) => true)
                                (matrix_transpose (fun (_ : Fin 1) (_ : Fin 2) => true))))
    = (1, 0)%nat
  := idpath.
```

**Already in Quince** (confirmed at `5b0ed38c`).

- `LinearAlgebra/Symmetric.v`: `gram` (`Bᵀ B`), `gram_symmetric`.
- `LinearAlgebra/EuclideanNorm.v`: `dot_self_zero`.
- `LinearAlgebra/RankNullity.v`: `matrix_rank`, `matrix_nullity`,
  `has_dim_kernel`, `nullity_plus_rank`.
- `LinearAlgebra/Dimension.v`: `has_dim_unique`, `is_basis_iff`.
- `LinearAlgebra/Annihilator.v`: `rank_transpose`.
- `Algebra/MatrixTranspose.v`: `matrix_transpose_transpose`.
- Lacking: only L1–L4. `DeepLearning/QuadSystem` proves Lemma 18 by
  least squares and does not need F1; F1 is a stand-alone fact.

**Obstacles.** None classical: every step is constructive over a
decidable ordered field. `matrix_rank` needs `IsDecField`; the scratch
file got it from `IsOrderedField` without further instances.

**Split.** One session: (b3) L1–L4 and the example, in a new
`LinearAlgebra/RankGram.v` (or appended to `Annihilator.v`).

**Faults in the source.** Soudry et al., p. 42, below eq. 118: the
chain `rank [E X_{S_k} Q_k W_{k,m}] = rank [X_{S_k} Q_k W_{k,m}] = d_k`
drops two transposes. `X_{S_k}` is `d × |S_k|` (its columns are the
`xₙ`, p. 41) and `E_k` is `|S_k| × |S_k|`, so neither product is
defined; eq. 116 (p. 41) has `X_{S_k}^⊤ Q_k W_{k,m}`, and the intended
chain is `rank [E_k X_{S_k}^⊤ Q_k W_{k,m}] = rank [X_{S_k}^⊤ Q_k W_{k,m}]
= d_k`. Checked by counting dimensions on the rendered pages 41–42.

**Checked against.** Soudry et al., pp. 41–42 (rendered p. 42, text
p. 41); the statements typechecked at `f34319d0`.

---

The sections below go in `docs/hints/21-deep-networks.md`, each at the
place its row has in map order.

**Checked against.** Soudry, Hoffer, Nacson, Gunasekar and Srebro, arXiv
1710.10345v7, p. 42 (rendered pages), p. 41 (page text). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## The spectral theorem for real symmetric matrices (landed: route record)

**Statements.** Axler, 4th ed.:

- 7.29, p. 245 (real spectral theorem): for `F = R` and `T ∈ L(V)`, the
  following are equivalent: `T` is self-adjoint; `T` has a diagonal
  matrix with respect to some orthonormal basis; `V` has an orthonormal
  basis of eigenvectors of `T`.
- 7.12, p. 233: eigenvalues of self-adjoint operators are real.
- Exercise 7B.19, p. 249: a subspace invariant under a self-adjoint `T`
  has an invariant orthogonal complement, and the restrictions are
  self-adjoint.

Axler proves 7.29 from the minimal polynomial (7.26–7.27, through the
factorisation of real polynomials) and Schur's theorem; Quince has
none of that. The row's second claim is not in Axler's chapter 7: it is
the case `k = 1` of Treil, chapter 7, Theorem 4.3 (p. 211, minimax
characterisation): for `A = A*` with eigenvalues
`λ₁ ≥ ⋯ ≥ λₙ`, `λ₁` is the maximum of `(Ax, x)` over unit `x`. Treil's
remark there says the maximum exists because the unit sphere is
compact. The route below takes the shape of Axler, *Measure,
Integration & Real Analysis* (GTM 282, 2020; author's PDF dated
12 June 2026), 10.96 and 10.99, p. 326: `‖T‖²` lies in the spectrum of
`T*T` because a maximising sequence makes `T*T - ‖T‖² I` almost kill
unit vectors, and so a self-adjoint compact `T` has `±‖T‖` as an
eigenvalue; 10.102, p. 327, is 7B.19 again, and 10.106, p. 329, the
spectral theorem for compact self-adjoint operators.

**Route.** Over `R`, no compactness; `ExcludedMiddle` through
`completeness` and `R_decpaths`, which take it on the cuts.

1. Bounds over any ordered field. Row by row, `cauchy_schwarz` gives
   `|C w|² ≤ tr(Cᵀ C) |w|²` (`dot_apply_le_trace`); so an invertible
   `B` with inverse `C` has `|v|² ≤ tr(Cᵀ C) |B v|²`, and
   `vᵀ A v ≤ c |v|²` with `c = 1 + tr(Aᵀ A)` (square both sides).
2. Approximate kernel. For positive semidefinite `B`, with `c` as in
   step 1, `0 ≤ q_B(v - t B v) = q_B(v) - 2t |Bv|² + t² q_B(Bv)` and
   `q_B(Bv) ≤ c |Bv|²`; at `t = 1/c`, `|B v|² ≤ c q_B(v)`. No
   Cauchy–Schwarz for the semidefinite form is needed.
3. The Rayleigh supremum. The set of quotients `vᵀAv / vᵀv` over
   `vᵀv > 0` (no square root needed) is bounded by step 1 and inhabited
   at `fbasis`; `Reals/Completeness.completeness` gives its least upper
   bound `λ`, so `vᵀAv ≤ λ vᵀv` for all `v`, and every `b` with that
   property has `λ ≤ b`. Hence `B = λ I - A` is positive semidefinite.
4. The eigenvector. `square_invertible_or_kernel` (`KernelNonzero`) on
   `B`, with `R_decpaths` as a local instance. A kernel vector `u ≠ 0`
   is the eigenvector, `A u = λ u`. If `B` has an inverse `C`, steps 1
   and 2 give `|v|² ≤ K q_B(v)` with `K = tr(Cᵀ C) (1 + tr(Bᵀ B))`, so
   `vᵀAv ≤ (λ - 1/(K + 1)) vᵀv` for all `v`, and leastness gives
   `λ ≤ λ - 1/(K + 1)`, a contradiction. Leastness replaces the maximising
   sequence of 10.96, so no approximation lemma and no countable choice
   is needed; `Analysis/IntervalCover.lub_approx`, which would need
   `ExcludedMiddle`, is not used.
5. `λ` is the largest eigenvalue: `A w = μ w` with `w ≠ 0` gives
   `μ = wᵀAw / wᵀw ≤ λ`; and `u` attains the supremum.
6. Deflation. Normalise `u` (square root, below). A Householder
   reflection `H = I - 2 w wᵀ / wᵀw` with `w = u - e` (or `H = I` when
   `u = e`, decided in `R`) is symmetric, orthogonal, and sends the last
   standard basis vector `e` to `u`. Then `Hᵀ A H` is symmetric with last
   column `λ e`, so it is `BackSubstitution.matrix_top` of itself plus
   `λ` in the corner. The induction on `n` applies the theorem to that
   top block and assembles `Q = H · block_last Q′`.
7. Order. The corner eigenvalue `λ` is at least each eigenvalue of the
   block, which are eigenvalues of `A` (step 5), so the diagonal comes
   out ascending, the largest last.

**Lemmas in build order.**

```coq
(* in a section over `{Funext} {F : Type} `{IsOrderedField F} *)
Theorem dot_apply_le_trace {m n : nat} (C : matrix (R := F) m n) (w : fvec n)
  : dot (matrix_apply C w) (matrix_apply C w) ≤ matrix_trace (gram C) * dot w w.
Corollary inverse_bounded_below {n : nat} (B C : matrix (R := F) n n) (e : matrix_inverse B C)
  (v : fvec n) : dot v v ≤ matrix_trace (gram C) * dot (matrix_apply B v) (matrix_apply B v).
Lemma quad_form_le_trace {n : nat} (A : matrix (R := F) n n) (v : fvec n)
  : quad_form A v ≤ (1 + matrix_trace (gram A)) * dot v v.
Theorem psd_apply_le_quad {n : nat} (B : matrix (R := F) n n) (hB : matrix_psd B)
  (v : fvec n)
  : dot (matrix_apply B v) (matrix_apply B v) ≤ (1 + matrix_trace (gram B)) * quad_form B v.

(* over R, in a section over `{Funext}, with #[local] Existing Instance R_decpaths *)
(* proposed *)
Definition rayleigh_set {n : nat} (A : matrix (R := R) n n) (r : R) : HProp
  := Build_HProp (merely {v : fvec n & ((0 < dot v v) * (r = quad_form A v / dot v v))%type}).
Lemma rayleigh_bound {n : nat} (A : matrix (R := R) n n) : bound (rayleigh_set A).
Lemma rayleigh_inhabited {n : nat} (A : matrix (R := R) (S n) (S n))
  : merely {r : R & rayleigh_set A r}.
Definition rayleigh_sup {n : nat} (A : matrix (R := R) (S n) (S n)) : R
  := (completeness _ (rayleigh_bound A) (rayleigh_inhabited A)).1.
Lemma quad_form_le_sup {n : nat} (A : matrix (R := R) (S n) (S n)) (v : fvec (R := R) (S n))
  : quad_form A v ≤ rayleigh_sup A * dot v v.
Lemma rayleigh_sup_least {n : nat} (A : matrix (R := R) (S n) (S n)) (b : R)
  (hb : forall v, quad_form A v ≤ b * dot v v) : rayleigh_sup A ≤ b.
Lemma shift_psd {n : nat} (A : matrix (R := R) (S n) (S n)) (hA : matrix_symmetric A)
  : matrix_psd (scalar (rayleigh_sup A) (identity_matrix (S n)) - A).
Theorem symmetric_top_eigen {n : nat} (A : matrix (R := R) (S n) (S n))
  (hA : matrix_symmetric A)
  : {u : fvec (S n) & ((u <> 0) * (matrix_apply A u = scalar (rayleigh_sup A) u))%type}.
Corollary eigenvalue_le_rayleigh_sup {n : nat} (A : matrix (R := R) (S n) (S n))
  (mu : R) (w : fvec (R := R) (S n)) (hw : w <> 0) (e : matrix_apply A w = scalar mu w)
  : mu ≤ rayleigh_sup A.
Corollary rayleigh_sup_attained {n : nat} (A : matrix (R := R) (S n) (S n))
  (hA : matrix_symmetric A)
  : {u : fvec (S n) & prod (0 < dot u u) (quad_form A u = rayleigh_sup A * dot u u)}.

(* over R, in a section over `{Funext} (sqrt : R -> R) (sqrt_nonneg : forall x, 0 ≤ sqrt x)
   (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x), with R_decpaths local *)
(* proposed *)
Definition matrix_orthogonal {n : nat} (Q : matrix (R := R) n n) : Type
  := matrix_mult (matrix_transpose Q) Q = identity_matrix n.
Definition householder {n : nat} (w : fvec (R := R) n) : matrix (R := R) n n
  := fun i j => kronecker n i j - 2 * (w i * w j) / dot w w.
Lemma householder_symmetric {n : nat} (w : fvec (R := R) n)
  : matrix_symmetric (householder w).
Lemma householder_orthogonal {n : nat} (w : fvec (R := R) n) (hw : 0 < dot w w)
  : matrix_orthogonal (householder w).
Lemma householder_swap {n : nat} (u e : fvec (R := R) n) (hu : dot u u = dot e e)
  (hw : 0 < dot (u - e) (u - e)) : matrix_apply (householder (u - e)) e = u.
Lemma orthogonal_last_column {n : nat} (u : fvec (R := R) (S n)) (hu : dot u u = 1)
  : {Q : matrix (S n) (S n) & (matrix_orthogonal Q * (matrix_col Q (inr tt) = u))%type}.
Lemma deflate {n : nat} (A Q : matrix (R := R) (S n) (S n)) (hA : matrix_symmetric A)
  (hQ : matrix_orthogonal Q) (lam : R)
  (e : matrix_apply A (matrix_col Q (inr tt)) = scalar lam (matrix_col Q (inr tt)))
  : prod (matrix_symmetric (matrix_mult (matrix_transpose Q) (matrix_mult A Q)))
      (forall i, matrix_mult (matrix_transpose Q) (matrix_mult A Q) i (inr tt)
                 = lam * kronecker (S n) i (inr tt)).
Definition block_last {n : nat} (Q : matrix (R := R) n n) : matrix (R := R) (S n) (S n)
  := fun i j => match i, j with
                | inl i, inl j => Q i j
                | inr _, inr _ => 1
                | _, _ => 0
                end.
Lemma block_last_orthogonal {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
  : matrix_orthogonal (block_last Q).
Theorem spectral_symmetric {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
  : {Q : matrix n n & {d : fvec n &
      (matrix_orthogonal Q
       * (matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
       * (forall i j : Fin n, (fin_to_nat i <= fin_to_nat j)%nat -> d i ≤ d j))%type}}.
Corollary spectral_eigenbasis {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
  : {Q : matrix n n & {d : fvec n &
      ((forall i j, dot (matrix_col Q i) (matrix_col Q j) = kronecker n i j)
       * (forall j, matrix_apply A (matrix_col Q j) = scalar (d j) (matrix_col Q j)))%type}}.
```

**Already in Quince.**

- `Semidefinite`: `quad_form`, `matrix_psd`, `psd_congr`, `gram_psd`,
  `matrix_apply_diag`, `quad_form_diag`; `Symmetric`:
  `matrix_symmetric`, `gram`, `symmetric_congr` (so `Qᵀ A Q` is
  symmetric), `symmetric_diag`, `matrix_inverse_symmetric`.
- `EuclideanNorm`: `cauchy_schwarz`, `dot_self_nonneg`,
  `dot_self_zero`; `DotProduct.dot_matrix_apply`.
- `Algebra/MatrixTranspose`: `matrix_transpose_mult`,
  `matrix_transpose_identity`, `matrix_trace`, `matrix_diag`,
  `kronecker_symm`.
- `Reals/Completeness`: `completeness`, `is_lub`, `bound`;
  `Reals/Order.R_decpaths` (from trichotomy; a definition, so declare
  it a local instance); elimination then applies over `R`, checked by
  typechecking `square_invertible_or_kernel` at `λ I - A`.
- `BackSubstitution.matrix_top` is the top-left block of step 6;
  `Invertible.left_inverse_invertible` turns `Qᵀ Q = I` into
  `Q Qᵀ = I`.
- `Analysis/Sqrt`'s `sqrt_pos` and `sqrt_sqrt` discharge the square
  root hypotheses, where a user in `Analysis/` or above instantiates
  the theorem.

**Obstacles.**

- Constructivity. The eigenvalue comes from `completeness` (the tenth
  axiom of `R`) and from elimination over `R`, whose decision comes
  from trichotomy, under `ExcludedMiddle` on the cuts. No choice or
  compactness. The
  compactness route would need `ExcludedMiddle` twice:
  `EuclideanCompact.heine_borel_euclid` is under it, and Quince has no
  extreme value theorem on a compact set, only boundedness
  (`RealContinuous.continuous_bounded_on`), so attaining the maximum
  would take another classical step. It would also put the node in
  `Topology/`. This route keeps it in `LinearAlgebra/`, which may import
  `Reals/`.
- The square root is in `Analysis/`, above `LinearAlgebra/`: take it as
  a section hypothesis, as `EuclideanNorm` does. Only the normalisation
  in step 6 uses it; steps 1–5 do not.
- `%type` and products: inside `(… * …)%type` every `*` is a product,
  so `rayleigh_sup A * dot u u` there fails ("expected to have type
  Type"); write `prod X Y`, as `rayleigh_sup_attained` does.
- Instances over `R`: import Hierarchy `OrderedRing` and `OrderedField`
  (`pitfalls.md`, Instance search), or `quad_form` at `R` does not find
  `IsOrderedField R`.
- The inequalities of steps 1–4 are `linarith` work with products as
  atoms (`pitfalls.md`, linarith): set `c`, `K` and the norms as
  variables first.
- `Householder`, `Rayleigh` and `SpectralSymmetric` are free names in
  `LinearAlgebra/`.

**Split.** (a) `LinearAlgebra/Rayleigh`: steps 1–5 (the bounds may go
in `Semidefinite`), one batch after the dimension node; (b)
`LinearAlgebra/Householder` and `SpectralSymmetric`: steps 6–7, one
batch.

**Landed (a), 2026-10-23.** Steps 1–2 went into a file of their own,
`LinearAlgebra/TraceBounds` (with `trace_gram_nonneg`, `dot_self_pos`,
`div_le_of_le_mult` and `le_mult_of_div_le`, now in
`Hierarchy/OrderedSquares`), not into `Semidefinite`,
and steps 3–5 into `LinearAlgebra/Rayleigh` (with `matrix_apply_shift`
and `quad_form_shift`), each under 250 lines. Since S11-11's fix
(2026-10-29), `B` is `Eigenvalues`' `eigen_matrix A λ`, read by
`eigen_matrix_apply`, and `symmetric_top_eigen` gives an
`eigenvector_nonzero`. `quad_form_le_trace`
does not square both sides: `2 vᵀAv ≤ |v|² + |Av|²` from
`0 ≤ |v - Av|²` is enough. `LinearAlgebra/` may not import `Numbers/`,
so there is no `linarith`: each inequality is `le_of_sub_nonneg` and a
`cring_paths` identity writing the difference as a sum of non-negative
terms, with `nonneg_of_mult_pos_l` to clear a positive factor.
`rayleigh_sup_identity` pins `rayleigh_sup I = 1`.

**Landed (b), 2026-10-24.** `LinearAlgebra/Householder` is over any
ordered field: `householder_apply` (`H v = v - (2 wᵀv / wᵀw) w`) gives
`householder_involutive`, and `orthogonal_with_col` puts a unit vector
in any column `j`, deciding `u = e` by trichotomy on `|u - e|²`. The
hint's `block_last Q` is `block_corner Q 1` in a file of its own,
`BlockCorner`, over any commutative ring, with `block_corner_of_col`
for the deflated matrix. `SpectralSymmetric` needs only
`sqrt x * sqrt x = x` for `0 ≤ x`, not `0 ≤ sqrt x`;
`orthogonal_diag_eigen` turns `Qᵀ A Q = diag d` into eigenvectors, which
step 7 and `spectral_eigenbasis` both use. Axler's 7.29 checked on
p. 245 (rendered).

**Landed (c), 2026-11-14.** `LinearAlgebra/CourantFischer`, after
`EckartYoung`'s wide-matrix argument rather than a dimension sum:
`orthogonal_in_subspace` finds a non-zero vector of a subspace with a
basis of `k` vectors orthogonal to `c < k` given ones, and
`quad_form_eigen` writes `xᵀ A x` as `Σ d_l (x·q_l)²`. Unit vectors are
replaced by bounds against `d_j |x|²`, and the eigenvectors after `j`
are indexed by `fin_offset`, whose inverse uses `nat_sub`.

**Checked against.** Axler, 4th ed., pp. 233, 243–245 and 249 (text;
p. 245 rendered); Treil, p. 211 (rendered); Axler, *Measure,
Integration & Real Analysis*, pp. 326–329 (text; p. 326 rendered).
Steps 2 and 4 are this hint's argument, not from a text. The statements
typechecked at `05b6a89`.

## The spectral theorem for real symmetric matrices (b2)

**Statements.** Axler, *Linear Algebra Done Right*, 4th ed. (2024),
Exercise 7B.17, p. 249: suppose `F = R` and `E ⊆ L(V)`. There is an
orthonormal basis of `V` with respect to which every element of `E` has a
diagonal matrix if and only if `S` and `T` are commuting self-adjoint
operators for all `S, T ∈ E`. The standing assumptions of chapter 7
(PDF p. 241, an unnumbered page) make `V` a nonzero finite-dimensional
inner product space. The note after 7.29, p. 245, points to this
exercise.

*Departure, for all three forms:* operators are real `n × n` matrices
with the standard inner product of `Rⁿ`, as in `SpectralSymmetric`. An
orthonormal basis is the columns of an orthogonal `Q`, and "diagonal in
that basis" is `Qᵀ A Q = diag d`. `n = 0` is allowed.

- F1. The forward direction for two matrices: symmetric `A`, `B` with
  `AB = BA` have an orthogonal `Q` with `Qᵀ A Q` and `Qᵀ B Q` diagonal.
- F2. The reverse direction for two matrices: if one orthogonal `Q`
  diagonalises `A` and `B`, both are symmetric and `AB = BA`.
- F3. The forward direction for a finite family `A₀, …, A_(k−1)`.
  *Departure:* Axler's `E` is any subset. A `Q` that diagonalises finitely
  many elements of `E` spanning `span E` diagonalises every element of `E`,
  because diagonal matrices form a subspace. This reduction is this hint's
  reasoning, not Axler's text, and is not stated in Rocq.

**Route.** The route follows the structure of `spectral_symmetric`'s
proof: one eigenvector, then deflation by `orthogonal_with_col` and
`block_corner`.

1. Spectral projector (L1–L3, L9). Take `Q`, `d` from `spectral_symmetric`
   and set `P = Q diag(χ) Qᵀ`, where `χ_j = 1` if `d_j = μ` and `0`
   otherwise. `P` is symmetric and idempotent. With `w = Qᵀ v` and
   `Q Qᵀ = I` (`left_inverse_invertible`), `P v = v` holds exactly when
   `w_j = 0` wherever `d_j ≠ μ`, which is exactly `A v = μ v`. If
   `CA = AC`, then `QᵀCQ` commutes with `diag d`, so its entries vanish off
   the level sets of `d` (L1). Hence it commutes with `diag χ` (L3), and
   `C` commutes with `P`.
2. An eigenvector inside a projector (L4, L5). Let `B` be symmetric and
   commute with a symmetric idempotent `P`, and let `Pe = e ≠ 0`. Put
   `M = B + cI` with `c = 2 + tr(BᵀB)`. L4 is `quad_form_le_trace` applied
   to `−B`, and it gives `vᵀ M v ≥ |v|²`. `N = PM = MP` is symmetric.
   `symmetric_top_eigen` gives `N u = ν u` with `u ≠ 0` and
   `ν = rayleigh_sup N`. Testing at `e` gives `ν ≥ 1 > 0`, by
   `quad_form_le_sup`. Then `P u = P N u / ν = N u / ν = u` and
   `M u = M P u = N u = ν u`, so `B u = (ν − c) u`.
3. A common eigenvector of a pair (L10). `P` is `A`'s projector at
   `μ = rayleigh_sup A`, and `e` is `A`'s top eigenvector. `B` commutes
   with `P` by step 1. Step 2 gives `u` with `P u = u`, so `u` is an
   eigenvector of both `A` and `B`.
4. Deflation (L6, L7, F1). Induct on `n`. Normalise `u` with the
   section's `sqrt`, and take `Q₁` from `orthogonal_with_col` with last
   column `u`. Then `Q₁ᵀ A Q₁` and `Q₁ᵀ B Q₁` are symmetric
   (`symmetric_congr`), and their last columns are multiples of the last
   basis vector. So `block_corner_of_col` splits both. They commute (L7),
   so their top blocks commute (L6) and are symmetric (`symmetric_top`).
   The induction gives `Q′`, and `Q = Q₁ · block_corner Q′ 1` works by
   `orthogonal_block_corner`, `orthogonal_mult`, `block_corner_mult` and
   `block_corner_diag`.
5. F2 (L8). `A = Q diag(d) Qᵀ` is symmetric. Diagonal matrices commute,
   and `Qᵀ(AB)Q = diag d · diag e`.
6. Family (L11, L12, F3). Prove L12 by induction on `k`, with `P`
   general. Step 2 on the last matrix gives `u` fixed by `P` with
   eigenvalue `μ`. Let `P′` be `P` times the last matrix's projector at
   `μ`. `P` commutes with that projector by step 1, so `P′` is symmetric
   and idempotent (L11), commutes with every `Aᵢ`, and fixes `u`. Recurse
   on the first `k` matrices with `P′` and `u`. The result `u′` is fixed
   by `P′`, hence by the last projector, so it is also an eigenvector of
   the last matrix. L12 keeps `P u = u` in its conclusion for this reason.
   F3 is step 4 with L12 at `P = I`.

Tested by hand: `A = I` and `B = [[0, 1], [1, 0]]` commute, and `(1, 1)/√2`,
`(1, −1)/√2` diagonalise both. `A = diag(1, 2)` and the same `B` do not
commute (`AB = [[0, 1], [2, 0]]`, `BA = [[0, 2], [1, 0]]`). `A`'s only
eigenvectors are multiples of `e₁` and `e₂`, and neither is an eigenvector
of `B`, as F2 predicts. Step 2's constant for this `B`: `tr(BᵀB) = 2`, so
`c = 4`, and `B + 4I` has eigenvalues 3 and 5, both at least 1.

**Lemmas in build order.** Imports and context. The square root is a
section hypothesis from L9 on, as in `SpectralSymmetric`:

```coq
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc FinNat Operations
  Notations Monoid Ring Field OrderedRing OrderedField CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing
  MatrixTranspose.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace Dual Symmetric
  DotProduct EuclideanNorm Semidefinite TraceBounds Rayleigh Householder BlockCorner
  Eigenvalues SpectralSymmetric SymmetricIdempotent.

Local Open Scope hierarchy_scope.

Section Commuting.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.
```

L1. `C diag(d) = diag(d) C` and `d_i ≠ d_j` give `C_ij = 0`.

```coq
Lemma commute_diag_entry {n : nat} (C : matrix (R := R) n n) (d : fvec (R := R) n)
  (hc : matrix_mult C (matrix_diag d) = matrix_mult (matrix_diag d) C)
  (i j : Fin n) (hij : d i <> d j) : C i j = 0.
Admitted.
```

L2. The indicator `χ_j = [d_j = μ]` of a level set.

```coq
Definition level_indicator {n : nat} (d : fvec (R := R) n) (mu : R) : fvec (R := R) n
  := fun j => if dec_paths (d j) mu then 1 else 0.
```

L3. A matrix commuting with `diag d` commutes with `diag χ`.

```coq
Lemma commute_level_indicator {n : nat} (C : matrix (R := R) n n) (d : fvec (R := R) n)
  (hc : matrix_mult C (matrix_diag d) = matrix_mult (matrix_diag d) C) (mu : R)
  : matrix_mult C (matrix_diag (level_indicator d mu))
    = matrix_mult (matrix_diag (level_indicator d mu)) C.
Admitted.
```

L4. `−(1 + tr(BᵀB)) |v|² ≤ vᵀ B v`.

```coq
Lemma quad_form_ge_neg_trace {n : nat} (B : matrix (R := R) n n) (v : fvec (R := R) n)
  : - ((1 + matrix_trace (gram B)) * dot v v) ≤ quad_form B v.
Admitted.
```

L5. Symmetric `B` and `P`, `P² = P`, `BP = PB` and `Pe = e ≠ 0` give `u ≠ 0`
with `Pu = u` and `Bu = μu`.

```coq
Theorem projector_eigen {n : nat} (B P : matrix (R := R) (S n) (S n))
  (hB : matrix_symmetric B) (hP : matrix_symmetric P) (hi : idempotent P)
  (hc : matrix_mult B P = matrix_mult P B)
  (e : fvec (R := R) (S n)) (he : matrix_apply P e = e) (ne : e <> 0)
  : {u : fvec (R := R) (S n) & {mu : R &
      ((u <> 0) * (matrix_apply P u = u) * is_eigenvector B mu u)%type}}.
Admitted.
```

L6. If the block matrices `[[M, 0], [0, a]]` and `[[N, 0], [0, b]]` commute,
then `MN = NM`.

```coq
Lemma block_corner_commute {n : nat} (M N : matrix (R := R) n n) (a b : R)
  (h : matrix_mult (block_corner M a) (block_corner N b)
       = matrix_mult (block_corner N b) (block_corner M a))
  : matrix_mult M N = matrix_mult N M.
Admitted.
```

L7. `AB = BA` gives `(QᵀAQ)(QᵀBQ) = (QᵀBQ)(QᵀAQ)` for orthogonal `Q`.

```coq
Lemma commute_congr {n : nat} (A B Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
  (h : matrix_mult A B = matrix_mult B A)
  : matrix_mult (matrix_mult (matrix_transpose Q) (matrix_mult A Q))
                (matrix_mult (matrix_transpose Q) (matrix_mult B Q))
    = matrix_mult (matrix_mult (matrix_transpose Q) (matrix_mult B Q))
                  (matrix_mult (matrix_transpose Q) (matrix_mult A Q)).
Admitted.
```

L8. `Qᵀ A Q = diag d` with `Q` orthogonal makes `A` symmetric. This is row
(b1)'s "(b) ⇒ (a)". Whichever row lands first owns it.

```coq
Lemma symmetric_of_orthogonal_diag {n : nat} (A Q : matrix (R := R) n n) (d : fvec (R := R) n)
  (hQ : matrix_orthogonal Q)
  (hd : matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
  : matrix_symmetric A.
Admitted.
```

F2. 7B.17 (⇐) for two matrices.

```coq
Theorem commuting_of_diag {n : nat} (A B Q : matrix (R := R) n n) (d e : fvec (R := R) n)
  (hQ : matrix_orthogonal Q)
  (hd : matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
  (he : matrix_mult (matrix_transpose Q) (matrix_mult B Q) = matrix_diag e)
  : (matrix_symmetric A * matrix_symmetric B * (matrix_mult A B = matrix_mult B A))%type.
Admitted.
```

From here on, the section has `sqrt`:

```coq
Context (sqrt : R -> R) (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x).
```

L9. The spectral projector of `A` at `μ`. Its fixed vectors are the
`μ`-eigenvectors, and it commutes with whatever commutes with `A`.

```coq
Theorem spectral_projector {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
  (mu : R)
  : {P : matrix (R := R) n n &
      (matrix_symmetric P * idempotent P
       * (forall v, matrix_apply P v = v <-> is_eigenvector A mu v)
       * (forall C, matrix_mult C A = matrix_mult A C -> matrix_mult C P = matrix_mult P C))%type}.
Admitted.
```

L10. Commuting symmetric `A`, `B` have a common eigenvector.

```coq
Theorem common_eigen_pair {n : nat} (A B : matrix (R := R) (S n) (S n))
  (hA : matrix_symmetric A) (hB : matrix_symmetric B)
  (hc : matrix_mult A B = matrix_mult B A)
  : {u : fvec (R := R) (S n) & {lam : R & {mu : R &
      ((u <> 0) * is_eigenvector A lam u * is_eigenvector B mu u)%type}}}.
Admitted.
```

F1. 7B.17 (⇒) for two matrices.

```coq
Theorem spectral_commuting {n : nat} (A B : matrix (R := R) n n)
  (hA : matrix_symmetric A) (hB : matrix_symmetric B)
  (hc : matrix_mult A B = matrix_mult B A)
  : {Q : matrix (R := R) n n & {d : fvec (R := R) n & {e : fvec (R := R) n &
      (matrix_orthogonal Q
       * (matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
       * (matrix_mult (matrix_transpose Q) (matrix_mult B Q) = matrix_diag e))%type}}}.
Admitted.
```

L11. `PP′` is a symmetric idempotent for commuting symmetric idempotents
`P`, `P′`.

```coq
Lemma idempotent_mult_commute {n : nat} (P P' : matrix (R := R) n n)
  (hP : matrix_symmetric P) (hP' : matrix_symmetric P') (hi : idempotent P)
  (hi' : idempotent P') (hc : matrix_mult P P' = matrix_mult P' P)
  : (matrix_symmetric (matrix_mult P P') * idempotent (matrix_mult P P'))%type.
Admitted.
```

L12. A commuting symmetric family has a common eigenvector fixed by a
symmetric idempotent `P` that commutes with the family and fixes some
`e ≠ 0`.

```coq
Theorem common_eigen_family {n k : nat} (As : Fin k -> matrix (R := R) (S n) (S n))
  (hs : forall i, matrix_symmetric (As i))
  (hc : forall i j, matrix_mult (As i) (As j) = matrix_mult (As j) (As i))
  (P : matrix (R := R) (S n) (S n)) (hP : matrix_symmetric P) (hi : idempotent P)
  (hPc : forall i, matrix_mult (As i) P = matrix_mult P (As i))
  (e : fvec (R := R) (S n)) (he : matrix_apply P e = e) (ne : e <> 0)
  : {u : fvec (R := R) (S n) & {mus : fvec (R := R) k &
      ((u <> 0) * (matrix_apply P u = u)
       * (forall i, is_eigenvector (As i) (mus i) u))%type}}.
Admitted.
```

F3. 7B.17 (⇒) for a finite family.

```coq
Theorem spectral_commuting_family {n k : nat} (As : Fin k -> matrix (R := R) n n)
  (hs : forall i, matrix_symmetric (As i))
  (hc : forall i j, matrix_mult (As i) (As j) = matrix_mult (As j) (As i))
  : {Q : matrix (R := R) n n & {ds : Fin k -> fvec (R := R) n &
      (matrix_orthogonal Q
       * (forall i, matrix_mult (matrix_transpose Q) (matrix_mult (As i) Q)
                    = matrix_diag (ds i)))%type}}.
Admitted.
```

**Already in Quince.**

- `LinearAlgebra/SpectralSymmetric`: `spectral_symmetric`
  (`{Q & {d & orthogonal Q * Qᵀ A Q = diag d * d ascending}}`, with `sqrt`
  and `sqrt_square` as section hypotheses and `R_decpaths` a local
  instance), `orthogonal_block_corner`, `orthogonal_diag_eigen` (the
  columns of a diagonalising `Q` are eigenvectors), `spectral_eigenbasis`.
- `LinearAlgebra/BlockCorner`: `block_corner`, `block_corner_mult`,
  `block_corner_transpose`, `block_corner_diag`, `block_corner_of_col`
  (a symmetric matrix whose last column is `a eₙ` equals
  `block_corner (matrix_top M) a`), `symmetric_top`.
- `LinearAlgebra/Householder`: `matrix_orthogonal`,
  `orthogonal_with_col` (a unit `u` is column `j` of some orthogonal
  matrix), `orthogonal_mult`.
- `LinearAlgebra/Rayleigh`: `rayleigh_sup`, `quad_form_le_sup`,
  `symmetric_top_eigen` (`eigenvector_nonzero A (rayleigh_sup A)` at size
  `S n`). `LinearAlgebra/TraceBounds`: `quad_form_le_trace`
  (`quad_form A v ≤ (1 + tr(gram A)) |v|²`).
- `LinearAlgebra/Eigenvalues`: `is_eigenvector`, `eigenvector_nonzero`.
  `LinearAlgebra/SymmetricIdempotent`: `idempotent`, `matrix_ext_apply`.
  `LinearAlgebra/Symmetric`: `matrix_symmetric`, `symmetric_congr`
  (`Bᵀ W B` symmetric for symmetric `W`), `gram`.
- `LinearAlgebra/Invertible`: `left_inverse_invertible`.
  `Algebra/MatrixTranspose`: `matrix_diag`, `matrix_trace`.
  `LinearAlgebra/Semidefinite`: `quad_form`. `Reals/Order`: `R_decpaths`.

Quince lacks spectral projectors, any statement about commuting
matrices, and row (b1)'s converse.

**Obstacles.** Nothing classical: the square root is a section hypothesis,
as in `SpectralSymmetric`. L2 decides `d_j = μ` with `R_decpaths`, which
must be a local instance (`#[local] Existing Instance R_decpaths`), as in
`SpectralSymmetric`. Pitfalls: "Notations". A product of propositions
inside `{…}` needs `(… * …)%type`, and `%type` must not reach into a matrix
product. Write `matrix_mult` explicitly, as the statements above do.

**Split.**

- (x1) Projectors: L1–L4, L9. Locator: 7B.17, p. 249, as background; L9
  is a tool for (x2).
- (x2) Pairs: L5–L8, L10, F1, F2; 7B.17, p. 249. Needs (x1). L8 overlaps
  row (b1).
- (x3) Families: L11, L12, F3; 7B.17, p. 249. Needs (x2).

**Faults in the source.** None in the book. The row's Sources cell has
the wrong page. It cites "after 7.29, p. 245 (Exercise 17)", but p. 245
carries only the pointer sentence after 7.29. Exercise 17 is 7B.17 on
p. 249 (PDF 263). Both pages were read rendered. The cell should cite
Exercise 7B.17, p. 249. This is reported, not reworded.

**Checked against.** Axler, *Linear Algebra Done Right*, 4th ed. (2024), pp.
245, 249 (rendered pages), p. 227 (page text). The Quince declarations named
were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## The singular value decomposition (landed: route record)

**Statements.** Axler, 4th ed., sections 7E and 7F:

- 7.64, p. 270: `T*T` is positive, `null T*T = null T`, and
  `range T*T = range T*`.
- 7.65, p. 271: the singular values of `T` are the non-negative square
  roots of the eigenvalues of `T*T`, in decreasing order with
  multiplicity.
- 7.70, p. 273 (singular value decomposition): with positive singular
  values `s₁, …, sₘ` there are orthonormal lists `e₁, …, eₘ` in `V` and
  `f₁, …, fₘ` in `W` with `Tv = s₁⟨v, e₁⟩f₁ + ⋯ + sₘ⟨v, eₘ⟩fₘ`.
- 7.80, p. 277 (matrix version): a `p × n` matrix of rank `m ≥ 1` is
  `B D C*` with `B` (`p × m`) and `C` (`n × m`) having orthonormal
  columns and `D` diagonal and positive.
- 7.85, p. 280: `max {‖Tv‖ : ‖v‖ ≤ 1} = s₁`.
- 7.92, p. 284 (the row's Eckart–Young theorem, in the operator norm):
  for `1 ≤ k < m`, the minimum of `‖T - S‖` over `S` with
  `dim range S ≤ k` is `s_{k+1}`, attained by the truncation `T_k`. The
  Frobenius-norm form (Eckart and Young, 1936) is not in Axler and was
  not read.

**Route.**

1. Apply `spectral_symmetric` to `gram A = Aᵀ A` (`gram_symmetric`):
   `Q` orthogonal, `d` ascending. The columns `eₖ` of `Q` satisfy
   `⟨A eᵢ, A eⱼ⟩ = dᵢ δᵢⱼ` (`gram_eigen_columns`, from
   `Qᵀ (Aᵀ A) Q = diag d` and `dot_matrix_apply`), so `dₖ = |A eₖ|² ≥ 0`.
2. `sₖ = sqrt dₖ`; `fₖ = A eₖ / sₖ` when `sₖ > 0` (decided in `R`),
   and `0` otherwise, when `A eₖ = 0` because `|A eₖ|² = 0`.
3. `v = Σ ⟨v, eₖ⟩ eₖ` (`orthonormal_expand`, from `Q Qᵀ = I`);
   applying `A` gives 7.70's sum. The sum runs over all of `Fin n`,
   with zero singular values included: their terms vanish. That avoids
   counting the rank and reindexing by `Fin r`, which 7.80's thin
   matrix form needs. With `d` ascending, the positive singular values
   are the last `r`.
4. Matrix form: `A = G diag(s) Qᵀ`, `G` the matrix with columns `fₖ`.
5. Eckart–Young (7.92), squared, with `opnorm_sq A` the Rayleigh
   supremum of `Aᵀ A` (7.85 makes it `s_max²`). In the ascending order,
   index `j` holds the `(n - j + 1)`-th largest value of `Fin (S n)`.
   The truncation keeping indices above `j` has rank at most `n - j`
   and error `s_j²`. Conversely, if `rank B ≤ n - j`, the kernel of `B`
   has dimension at least `j + 1` (rank–nullity) and the span of
   `e_j, …, e_n` has dimension `n + 1 - j`, so they meet in some
   `v ≠ 0` (`has_dim_meet`, from `kernel_nonzero_wide`), where
   `|(A - B) v|² = |A v|² ≥ s_j² |v|²`.

**Lemmas in build order.**

```coq
(* over R, in a section over `{Funext} and the square root hypotheses of the
   spectral node, with R_decpaths local; matrix_rank, has_dim, matrix_orthogonal
   and rayleigh_sup from the nodes above *)
Lemma orthogonal_transpose {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
  : matrix_orthogonal (matrix_transpose Q).
Lemma orthonormal_expand {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
  (v : fvec n) : v = sum_fin n (fun k => scalar (dot v (matrix_col Q k)) (matrix_col Q k)).
Lemma gram_eigen_columns {m n : nat} (A : matrix (R := R) m n) (Q : matrix n n) (d : fvec n)
  (hQ : matrix_orthogonal Q)
  (hd : matrix_mult (matrix_transpose Q) (matrix_mult (gram A) Q) = matrix_diag d) (i j : Fin n)
  : dot (matrix_apply A (matrix_col Q i)) (matrix_apply A (matrix_col Q j)) = d i * kronecker n i j.
Lemma gram_eigen_nonneg {m n : nat} (A : matrix (R := R) m n) (Q : matrix n n) (d : fvec n)
  (hQ : matrix_orthogonal Q)
  (hd : matrix_mult (matrix_transpose Q) (matrix_mult (gram A) Q) = matrix_diag d) (i : Fin n)
  : 0 ≤ d i.
(* proposed *)
Definition svd_apply {m n : nat} (e : Fin n -> fvec (R := R) n) (f : Fin n -> fvec (R := R) m)
  (s : fvec n) (v : fvec n) : fvec m
  := sum_fin n (fun k => scalar (s k * dot v (e k)) (f k)).
Definition is_svd {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
  (f : Fin n -> fvec m) (s : fvec n) : Type
  := ((forall i j, dot (e i) (e j) = kronecker n i j)
      * (forall k, 0 ≤ s k)
      * (forall i j, 0 < s i -> 0 < s j -> dot (f i) (f j) = kronecker n i j)
      * (forall v, matrix_apply A v = svd_apply e f s v))%type.
Theorem svd_sum {m n : nat} (A : matrix (R := R) m n)
  : {e : Fin n -> fvec n & {f : Fin n -> fvec m & {s : fvec n & is_svd A e f s}}}.
Corollary svd_matrix {m n : nat} (A : matrix (R := R) m n)
  : {E : matrix n n & {G : matrix m n & {s : fvec n &
      ((matrix_orthogonal E) * (forall k, 0 ≤ s k)
       * (A = matrix_mult G (matrix_mult (matrix_diag s) (matrix_transpose E))))%type}}}.

(* the far target *)
Definition opnorm_sq {m n : nat} (A : matrix (R := R) m (S n)) : R := rayleigh_sup (gram A).
Lemma has_dim_meet {N a b : nat} (P Q : fvec (R := R) N -> Type) (hP : has_dim P a)
  (hQ : has_dim Q b) (h : (N < a + b)%nat)
  : merely {v : fvec N & prod (prod (P v) (Q v)) (v <> 0)}.
Definition svd_truncate {m n : nat} (e : Fin n -> fvec n) (f : Fin n -> fvec m) (s : fvec n)
  (j : nat) : matrix (R := R) m n
  := fun a b => sum_fin n (fun l => if dec (j < fin_to_nat l)%nat then s l * (f l a * e l b) else 0).
Theorem svd_truncate_error {m n : nat} (A : matrix (R := R) m (S n))
  (e : Fin (S n) -> fvec (S n)) (f : Fin (S n) -> fvec m) (s : fvec (S n))
  (h : is_svd A e f s)
  (sorted : forall i j : Fin (S n), (fin_to_nat i <= fin_to_nat j)%nat -> s i ≤ s j)
  (j : Fin (S n))
  : prod (matrix_rank (svd_truncate e f s (fin_to_nat j)) <= n - fin_to_nat j)%nat
      (opnorm_sq (A - svd_truncate e f s (fin_to_nat j)) = s j * s j).
Theorem eckart_young_lower {m n : nat} (A : matrix (R := R) m (S n))
  (e : Fin (S n) -> fvec (S n)) (f : Fin (S n) -> fvec m) (s : fvec (S n))
  (h : is_svd A e f s)
  (sorted : forall i j : Fin (S n), (fin_to_nat i <= fin_to_nat j)%nat -> s i ≤ s j)
  (j : Fin (S n)) (B : matrix m (S n)) (hB : (matrix_rank B <= n - fin_to_nat j)%nat)
  : s j * s j ≤ opnorm_sq (A - B).
```

**Already in Quince.**

- `Symmetric`: `gram`, `gram_symmetric`; `Semidefinite.gram_psd`
  (so `dₖ ≥ 0` also by `quad_form`).
- `VectorSpace.matrix_apply_columns` and
  `Invertible.left_inverse_invertible` for `orthonormal_expand`;
  `DotProduct.dot_matrix_apply`, `dot_fvec_rec_l`.
- `Algebra/MatrixTranspose.matrix_diag`,
  `Semidefinite.matrix_apply_diag`.
- The spectral node's `spectral_symmetric` (with its ascending `d`)
  and `rayleigh_sup`; the dimension node's `kernel_nonzero_wide`,
  `rank_nullity` and `matrix_rank`.

**Obstacles.**

- Ordering. The deflation leaves eigenvalues ascending, and there is
  no reversal of `Fin n` in Quince or the kernel (a `Search` found only
  transpositions), so the statements use the ascending order rather
  than Axler's decreasing one.
- 7.80's thin form needs the rank `r` as a size and the positive
  singular values reindexed by `Fin r`; `svd_sum` carries the zero
  ones instead. `SVDThin` (2026-11-14) gets the decreasing order without
  a reversal of `Fin n`, from the spectral theorem for `-(Aᵀ A)`; the
  positive singular values are then the first `r`, read through
  `fin_offset 0`, and `r` is shown to be the rank afterwards, since the
  columns of `B` are a basis of the image.
- `svd_truncate` uses `dec` on `lt`, whose negative branch is
  `not@{Set}` (`pitfalls.md`, Universes): eta-expand if a rewrite
  fails to match.
- The square root, as in the spectral node.

**Split.** (a) `LinearAlgebra/SVD`: steps 1–4, one batch once the
spectral node has landed; (b) `LinearAlgebra/EckartYoung`: step 5, the
far target, one batch after (a) and the dimension node.

**Landed (a), 2026-10-24.** `LinearAlgebra/SVD`, as steps 1–4 say,
with the section hypotheses `sqrt_nonneg` and `sqrt_square` (the
singular values need `0 ≤ sqrt x`). `matrix_apply_orthonormal`
(`B v = Σ ⟨v, Q_k⟩ B Q_k`) gives both `orthonormal_expand` and the sum
for `A`; `orthogonal_of_col_dot`, the converse of `orthogonal_col_dot`,
is definitional and makes `E` from the `eₖ` in `svd_matrix`. Axler's
7.70 and 7.80 checked on pp. 273 and 277 (rendered).

**Landed (b), 2026-10-24.** `LinearAlgebra/SVDNorm` and `EckartYoung`.
`svd_truncate` is `svd_mat e f (svd_high j s)`, the matrix
`G diag(s) Eᵀ` with the singular values up to `j` set to `0`, rather
than the sum above; `A - svd_truncate` is again an SVD (`is_svd_low`),
so `opnorm_sq_le` and `opnorm_sq_ge` give its error. Ranks are stated
as `rank + j ≤ n`. `has_dim_meet` was not needed: the lower bound takes
a basis of `ker B` (`has_dim_kernel`) and a kernel vector of the wide
matrix of its inner products with `e₀, …, e_{j-1}`, which `fin_offset 0`
indexes. Axler's 7.82–7.85 and 7.92 checked on pp. 280 and 284
(rendered).

**Checked against.** Axler, 4th ed., pp. 270–273, 277, 280 and 284
(text; pp. 273 and 284 rendered); the statements typechecked at
`05b6a89`.
