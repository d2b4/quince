(** Orthogonal conjugates of diagonal matrices and their ranks. For the
    columns [qⱼ] of an orthogonal [Q], [M qⱼ = wⱼ qⱼ] for every [j] gives
    [M = Q diag(w) Qᵀ] ([conj_diag_of_cols]). A matrix whose image lies in
    the span of [l] vectors has rank at most [l] ([rank_le_span]), so
    [c q qᵀ] has rank at most one, and [Q Dᵢ Qᵀ], with [Dᵢ] the diagonal
    indicator of the [j] with [b j = i], has rank at most the number of
    such [j] ([rank_conj_indicator]); these numbers sum to [n]
    ([sum_fin_fiber_sizes]).

    Original; the rank bound is RankSum's [rank_sum_le] on the rank-one
    pieces [qⱼ qⱼᵀ], for Statistics/CochranBasis.

    Contents:
    1. Sums of naturals
    2. Conjugates and ranks

    Layer: LinearAlgebra.
    Dependencies: RankSum, RankNullity, PivotedBases, Dimension, Semidefinite,
    Householder, Invertible, DotProduct, VectorSpace; Algebra Module,
    Submodule, FreeModule, Matrix, MatrixRing, MatrixTranspose, CRingTactic;
    Combinatorics ListSum, FiniteSum, FiniteSumRing, FinSubsets, Counting;
    Reals Axioms, Derived, Ring, Order; Hierarchy FinSets, Operations,
    Notations, Monoid, Ring, Field, DecField, OrderedRing, OrderedField;
    HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring Field DecField
  OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSubsets Counting.
From Quince.Algebra Require Import Module Submodule FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct Householder Invertible
  Semidefinite PivotedBases RankNullity Dimension RankSum.

Local Open Scope hierarchy_scope.

(** Natural numbers as a commutative monoid under addition, here only;
    Numbers registers the same operations globally, one layer up. *)
#[local] Instance plus_nat_rank_conj : Plus nat := nat_add.
#[local] Instance zero_nat_rank_conj : Zero nat := O.
#[local] Instance one_nat_rank_conj : One nat := 1%nat.
#[local] Instance iscommutativemonoid_nat_rank_conj
  : IsCommutativeMonoid (A := nat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_add_assoc.
    + exact nat_add_zero_l.
    + exact nat_add_zero_r.
  - exact nat_add_comm.
Qed.

(** * 1. Sums of naturals *)

(** Pointwise [f ≤ g] with [Σ g ≤ Σ f] forces [f = g]. *)
Lemma sum_fin_le_eq_nat {k : nat} (f g : Fin k -> nat) (h : forall i, (f i <= g i)%nat)
  (e : (sum_fin k g <= sum_fin k f)%nat) (i : Fin k) : f i = g i.
Proof.
  induction k as [| k IH]; [destruct i |].
  change ((sum_fin k (fun i => g (inl i)) + g (inr tt))
          <= sum_fin k (fun i => f (inl i)) + f (inr tt))%nat in e.
  pose proof (sum_fin_le_nat _ _ _ (fun i => h (inl i))) as hs.
  assert (el : (g (inr tt) <= f (inr tt))%nat).
  { apply (leq_reflects_add_r (sum_fin k (fun i => g (inl i)))).
    rewrite !(nat_add_comm _ (sum_fin k _)).
    exact (leq_trans e (nat_add_monotone hs (leq_refl _))). }
  destruct i as [i | []].
  - refine (IH (fun i => f (inl i)) (fun i => g (inl i)) (fun i => h (inl i)) _ i).
    apply (leq_reflects_add_r (g (inr tt))).
    exact (leq_trans e (nat_add_monotone (leq_refl _) (h (inr tt)))).
  - exact (leq_antisym (h (inr tt)) el).
Qed.

Lemma sum_fin_kronecker_nat {k : nat} (b : Fin k)
  : sum_fin k (fun i => kronecker (R := nat) k b i) = 1%nat.
Proof.
  induction k as [| k IH]; [destruct b |].
  change (sum_fin k (fun i => kronecker (R := nat) k.+1 b (inl i))
          + kronecker (R := nat) k.+1 b (inr tt) = 1)%nat.
  destruct b as [b | []].
  - rewrite kronecker_inl_inr, (sum_fin_ext k _ _ (fun i => kronecker_inl_inl b i)), IH.
    reflexivity.
  - rewrite kronecker_refl, (sum_fin_ext k _ _ (fun i => kronecker_inr_inl i)), sum_fin_zero.
    reflexivity.
Qed.

(** The sizes of the fibres of [b : Fin n -> Fin k] sum to [n]. *)
Lemma sum_fin_fiber_sizes {k n : nat} (b : Fin n -> Fin k)
  : sum_fin k (fun i => sum_fin n (fun j => kronecker (R := nat) k (b j) i)) = n.
Proof.
  refine (sum_fin_swap k n _ @ _).
  refine (sum_fin_ext n _ (fun _ => 1%nat) (fun j => sum_fin_kronecker_nat (b j)) @ _).
  exact (sum_fin_const_nat n 1 @ nat_mul_one_r n).
Qed.

(** * 2. Conjugates and ranks *)

Section Conjugates.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  Lemma orthogonal_col_nonzero {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    (j : Fin n) : ~ (forall u, matrix_col Q j u = 0).
  Proof.
    intro z. apply R1_neq_R0.
    refine ((kronecker_refl n j)^ @ (orthogonal_col_dot Q hQ j j)^ @ _).
    refine (sum_fin_ext n _ (fun _ => 0) (fun u => _) @ sum_fin_zero n).
    rewrite (z u). apply ring_mult_0_l.
  Qed.

  (** [M qⱼ = wⱼ qⱼ] for the columns of an orthogonal [Q] gives
      [M = Q diag(w) Qᵀ]. *)
  Lemma conj_diag_of_cols {n : nat} (Q : matrix (R := R) n n) (hQ : matrix_orthogonal Q)
    (w : fvec n) (M : matrix n n)
    (h : forall u j, matrix_apply M (matrix_col Q j) u = w j * Q u j)
    : M = matrix_mult Q (matrix_mult (matrix_diag w) (matrix_transpose Q)).
  Proof.
    pose proof (fst (left_inverse_invertible Q (matrix_transpose Q) hQ)) as hQ'.
    rewrite matrix_diag_mult_l.
    refine ((matrix_mult_identity_r M)^ @ ap (matrix_mult M) hQ'^ @ matrix_mult_assoc _ _ _ @ _).
    apply path_forall; intro u; apply path_forall; intro v.
    change (sum_fin n (fun m => matrix_apply M (matrix_col Q m) u * Q v m)
            = sum_fin n (fun m => Q u m * (w m * Q v m))).
    apply sum_fin_ext; intro m. rewrite h. cring_paths.
  Qed.

  Lemma rank_le_span {m n l : nat} (B : matrix (R := R) m n) (ws : Fin l -> fvec m)
    (h : forall x, span ws (matrix_apply B x)) : (matrix_rank B <= l)%nat.
  Proof.
    refine (lin_indep_le_span (mb_image _ (bases B)) ws (fst (mb_image_basis _ (bases B))) _).
    intro j. pose proof (snd (snd (mb_image_basis _ (bases B)) _) (span_in _ j)) as s.
    strip_truncations. destruct s as [x e]. destruct e. exact (h x).
  Qed.

  (** [c q qᵀ] has rank at most one, and [0 · q qᵀ] rank zero. *)
  Lemma rank_outer_le_one {n : nat} (c : R) (q : fvec (R := R) n)
    : leq (matrix_rank (fun u v => c * (q u * q v))) 1.
  Proof.
    apply (rank_le_span _ (fun _ : Fin 1 => q)). intro x.
    assert (e : matrix_apply (fun u v => c * (q u * q v)) x
                = scalar (c * dot q x) q).
    { apply path_forall; intro u.
      change (sum_fin n (fun v => c * (q u * q v) * x v) = c * dot q x * q u).
      refine (sum_fin_ext n _ (fun v => (c * (q v * x v)) * q u) (fun v => _) @ _);
        [cring_paths |].
      exact ((sum_fin_mult_r _ _ _)^ @ ap (fun t => t * q u) (sum_fin_mult_l _ _ _)^). }
    rewrite e. apply submodule_scalar; [exact _ |]. exact (span_in (fun _ : Fin 1 => q) (inr tt)).
  Qed.

  Lemma rank_outer_zero {n : nat} (q : fvec (R := R) n)
    : leq (matrix_rank (fun u v => 0 * (q u * q v))) 0.
  Proof.
    apply (rank_le_span _ (fun j : Fin 0 => Empty_rec j)). intro x.
    assert (e : matrix_apply (fun u v => 0 * (q u * q v)) x
                = sum_fin 0 (fun j : Fin 0 => Empty_rec j)).
    { apply path_forall; intro u.
      change (sum_fin n (fun v => 0 * (q u * q v) * x v) = 0).
      refine (sum_fin_ext n _ (fun _ => 0) (fun v => _) @ sum_fin_zero n). cring_paths. }
    rewrite e. apply submodule_sum_fin; [exact _ |]. intros [].
  Qed.

  (** [Q Dᵢ Qᵀ] has rank at most the size of [b⁻¹(i)]. *)
  Lemma rank_conj_indicator {k n : nat} (Q : matrix (R := R) n n) (b : Fin n -> Fin k) (i : Fin k)
    : (matrix_rank (matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                                (matrix_transpose Q)))
       <= sum_fin n (fun j => kronecker (R := nat) k (b j) i))%nat.
  Proof.
    pose (M := fun (j : Fin n) (u v : Fin n) => kronecker (R := R) k (b j) i * (Q u j * Q v j)).
    refine (leq_trans (rank_sum_le _ M _) _).
    - intros u v. rewrite matrix_diag_mult_l. unfold M, matrix_mult, matrix_transpose.
      apply sum_fin_ext; intro j. cring_paths.
    - apply sum_fin_le_nat; intro j. unfold M. destruct (dec_paths (b j) i) as [p | p].
      + rewrite p, !kronecker_refl. exact (rank_outer_le_one 1 (matrix_col Q j)).
      + rewrite !(kronecker_neq _ _ _ p). exact (rank_outer_zero (matrix_col Q j)).
  Qed.

End Conjugates.
