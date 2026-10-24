(** The Eckart–Young theorem in the operator norm. Let [A] have the
    singular value decomposition [A v = Σ sₖ ⟨v, eₖ⟩ fₖ], the [sₖ]
    ascending over [k = 0, …, n]. The truncation keeping the indices
    above [j] has rank at most [n - j], since it kills the [j + 1]
    orthonormal vectors [e₀, …, e_j], and misses [A] by [s_j²]
    (SVDNorm). No matrix [B] of rank at most [n - j] does better: its
    kernel has dimension at least [j + 1], so it holds a non-zero [v]
    orthogonal to [e₀, …, e_{j-1}], found as a kernel vector of a wide
    matrix; there [|(A - B) v|² = |A v|² ≥ s_j² |v|²]. Ranks are stated as
    [rank + j ≤ n], without subtraction.

    Original, by the route of docs/hints/11-linear-algebra.md (the
    singular value decomposition, step 5). The statement is Axler,
    *Linear Algebra Done Right*, 4th ed. (2024), 7.92 (p. 284), squared,
    for matrices, with the singular values ascending rather than
    decreasing, and the truncation's rank bounded rather than computed.
    Axler finds the vector of the lower bound from the dependence of
    [S e₁, …, S e_{k+1}]; here it comes from a basis of the kernel of
    [B], by rank–nullity, and the rest of the argument is his.

    Contents:
    1. Orthonormal families
    2. The rank of the truncation
    3. The lower bound

    Layer: LinearAlgebra.
    Dependencies: SVDNorm, SVD, TraceBounds, Rayleigh, RankNullity,
    Dimension, KernelNonzero, Invertible, Symmetric, DotProduct, EuclideanNorm,
    VectorSpace; Reals Axioms, Derived, Order; Algebra PairSums, Module,
    FreeModule, FreeModuleRec, Matrix, MatrixRing, MatrixTranspose,
    KernelImage, CRingTactic; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Hierarchy FinSets, FinNat, Operations, Notations,
    Monoid, Ring, Field, OrderedRing, OrderedField, OrderedSquares; HoTT
    Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations
  Monoid Ring Field OrderedRing OrderedField OrderedSquares.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import PairSums Module FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose KernelImage CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct EuclideanNorm Invertible
  KernelNonzero Dimension RankNullity Symmetric TraceBounds Rayleigh SVD SVDNorm.

Local Open Scope hierarchy_scope.

Section EckartYoung.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  (** * 1. Orthonormal families *)

  Lemma orthonormal_lin_indep {n k : nat} (vs : Fin k -> fvec (R := R) n)
    (h : forall i j, dot (vs i) (vs j) = kronecker k i j) : lin_indep (R := R) vs.
  Proof.
    intros c hc. apply path_forall; intro i.
    pose proof (dot_fvec_rec_l k vs c (vs i)) as d.
    rewrite hc, dot_zero_l in d.
    transitivity (sum_fin k (fun j => c j * kronecker k i j)).
    - exact (sum_kronecker k c i)^.
    - refine (_ @ d^). apply sum_fin_ext; intro j. rewrite h, kronecker_symm. reflexivity.
  Qed.

  (** The first [a] indices of [Fin b]. *)
  Definition fin_first {a b : nat} (h : (a <= b)%nat) (r : Fin a) : Fin b
    := fin_of_nat (fin_to_nat r) (leq_trans (is_bounded_fin_to_nat r) h).

  Example fin_first_one : fin_to_nat (fin_first (a := 2) (b := 3) _ (inr tt)) = 1%nat
    := idpath.

  Lemma fin_first_nat {a b : nat} (h : (a <= b)%nat) (r : Fin a)
    : fin_to_nat (fin_first h r) = fin_to_nat r.
  Proof. exact (fin_of_nat_to_nat _ _). Qed.

  Lemma fin_first_kronecker {a b : nat} (h : (a <= b)%nat) (r r' : Fin a)
    : kronecker (R := R) b (fin_first h r) (fin_first h r') = kronecker a r r'.
  Proof.
    destruct (dec_paths r r') as [p | p].
    - destruct p. rewrite !kronecker_refl. reflexivity.
    - rewrite (kronecker_neq _ r r' p). apply kronecker_neq. intro q. apply p.
      apply fin_to_nat_inj. exact ((fin_first_nat h r)^ @ ap fin_to_nat q @ fin_first_nat h r').
  Qed.

  (** * 2. The rank of the truncation *)

  Lemma svd_truncate_kernel {m n : nat} (A : matrix (R := R) m n) (e : Fin n -> fvec n)
    (f : Fin n -> fvec m) (s : fvec n) (h : is_svd A e f s) (j : nat) (l : Fin n)
    (hl : (fin_to_nat l <= j)%nat) : matrix_apply (svd_truncate e f s j) (e l) = 0.
  Proof.
    apply dot_self_zero.
    rewrite (svd_dot _ e f _ (is_svd_high A e f s h j)).
    refine (sum_fin_ext _ _ (fun _ => 0) (fun k => _) @ sum_fin_zero _).
    rewrite (fst (fst (fst h)) l k). destruct (dec_paths l k) as [p | p].
    - destruct p. unfold svd_high. destruct (dec _) as [q | _].
      + elim (lt_irrefl _ (leq_trans q hl)).
      + cring_paths.
    - rewrite (kronecker_neq _ _ _ p). cring_paths.
  Qed.

  (** The truncation keeping the indices above [j] has rank at most [n - j]. *)
  Theorem svd_truncate_rank {m n : nat} (A : matrix (R := R) m (S n))
    (e : Fin (S n) -> fvec (S n)) (f : Fin (S n) -> fvec m) (s : fvec (S n))
    (h : is_svd A e f s) (j : Fin (S n))
    : (matrix_rank (svd_truncate e f s (fin_to_nat j)) + fin_to_nat j <= n)%nat.
  Proof.
    set (T := svd_truncate e f s (fin_to_nat j)).
    assert (hk : (S (fin_to_nat j) <= matrix_nullity T)%nat).
    { pose proof (has_dim_kernel T) as hd. strip_truncations. destruct hd as [ks [_ hks]].
      pose (hj := is_bounded_fin_to_nat j : (S (fin_to_nat j) <= S n)%nat).
      refine (lin_indep_le_span (fun r => e (fin_first hj r)) ks _ _).
      - apply orthonormal_lin_indep. intros r r'.
        rewrite (fst (fst (fst h))). exact (fin_first_kronecker hj r r').
      - intro r. apply (fst (hks _)). apply (svd_truncate_kernel A e f s h).
        rewrite fin_first_nat. exact (leq_reflects_add_l 1 (is_bounded_fin_to_nat r)). }
    apply (leq_reflects_add_l 1). change (S (matrix_rank T + fin_to_nat j) <= S n)%nat.
    rewrite <- nat_add_succ_r, <- (nullity_plus_rank T), (nat_add_comm (matrix_nullity T)).
    exact (nat_add_l_monotone _ hk).
  Qed.

  (** * 3. The lower bound *)

  (** Axler, 7.92, squared: no [B] of rank at most [n - j] comes closer
      to [A] than [s_j²]. *)
  Theorem eckart_young_lower {m n : nat} (A : matrix (R := R) m (S n))
    (e : Fin (S n) -> fvec (S n)) (f : Fin (S n) -> fvec m) (s : fvec (S n))
    (h : is_svd A e f s)
    (sorted : forall i j : Fin (S n), (fin_to_nat i <= fin_to_nat j)%nat -> s i ≤ s j)
    (j : Fin (S n)) (B : matrix m (S n)) (hB : (matrix_rank B + fin_to_nat j <= n)%nat)
    : s j * s j ≤ opnorm_sq (A - B).
  Proof.
    pose proof (fst (fst (fst h))) as he.
    assert (hk : (fin_to_nat j < matrix_nullity B)%nat).
    { apply (leq_reflects_add_r (matrix_rank B)). rewrite (nullity_plus_rank B).
      change (S (fin_to_nat j) + matrix_rank B <= S n)%nat.
      rewrite (nat_add_comm _ (matrix_rank B)), nat_add_succ_r. exact (leq_succ hB). }
    pose proof (has_dim_kernel B) as hd. strip_truncations. destruct hd as [ks [ind hks]].
    pose (hj := leq_trans (leq_succ_r (leq_refl _)) (is_bounded_fin_to_nat j)
                : (fin_to_nat j <= S n)%nat).
    pose (C := (fun r i => dot (ks i) (e (fin_first hj r))) : matrix (fin_to_nat j) _).
    destruct (kernel_nonzero_wide C hk) as [x [hx nx]].
    pose (v := fvec_rec _ ks x).
    assert (hv : matrix_apply B v = 0) by exact (snd (hks v) (tr (x; idpath))).
    assert (nv : v <> 0) by exact (fun z => nx (ind x z)).
    assert (hperp : forall l, (fin_to_nat l < fin_to_nat j)%nat -> dot v (e l) = 0).
    { intros l hl.
      assert (q : fin_first hj (fin_of_nat (fin_to_nat l) hl) = l).
      { apply fin_to_nat_inj. rewrite fin_first_nat. exact (fin_of_nat_to_nat _ _). }
      rewrite <- q. unfold v. rewrite dot_fvec_rec_l.
      refine (_ @ ap (fun y => y (fin_of_nat (fin_to_nat l) hl)) hx).
      rewrite matrix_apply_at. apply sum_fin_ext; intro i. exact (cring_mult_comm _ _). }
    assert (eAB : matrix_apply (A - B) v = matrix_apply A v).
    { rewrite matrix_apply_sub, hv. generalize (matrix_apply A v); intro w.
      apply path_forall; intro a. change (w a - 0 = w a). cring_paths. }
    assert (key : s j * s j * dot v v ≤ opnorm_sq (A - B) * dot v v).
    { refine (Rle_trans _ _ _ _ (quad_form_le_sup (gram (A - B)) v)).
      rewrite quad_form_gram, eAB, (svd_dot A e f s h), (parseval e he v), sum_fin_mult_l.
      apply sum_fin_le; intro k.
      destruct (leq_dichotomy (fin_to_nat j) (fin_to_nat k)) as [q | q].
      - exact (mult_le_r _ _ _ (square_nonneg _)
                 (square_le _ _ (snd (fst (fst h)) j) (sorted j k q))).
      - rewrite (hperp k q), !ring_mult_0_l, !ring_mult_0_r. exact (Rle_refl _). }
    pose proof (dot_self_pos v nv) as pv.
    pose proof (div_le_of_le_mult _ _ _ pv key) as g.
    assert (c : s j * s j * dot v v / dot v v = s j * s j).
    { transitivity (s j * s j * (dot v v / dot v v)); [cring_paths |].
      rewrite (decfield_mult_inv _ (fun z => ne_of_lt _ _ pv z^)).
      exact (monoid_unit_r (op := mult) _). }
    rewrite c in g. exact g.
  Qed.

End EckartYoung.
