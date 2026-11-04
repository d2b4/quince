(** A common orthonormal eigenbasis for Cochran's matrices: if
    [A₁, …, A_k] are symmetric [n × n] matrices with [Σᵢ Aᵢ = I] and
    [Σᵢ rank Aᵢ = n], there are one orthogonal [Q] and labels
    [b : Fin n -> Fin k] with [Aᵢ = Q Dᵢ Qᵀ] for every [i], [Dᵢ] the
    diagonal matrix with [1] at the [j] with [b j = i] and [0] elsewhere,
    and the number of such [j] is [rank Aᵢ] ([cochran_basis]).

    CochranRank makes the [Aᵢ] idempotent with [AᵢAⱼ = 0]. The weighted
    sum [W = Σᵢ i·Aᵢ] is symmetric, so the spectral theorem gives an
    orthogonal [Q] whose columns [qⱼ] are eigenvectors, [W qⱼ = dⱼ qⱼ].
    Since [Aₗ W = l·Aₗ], [(l - dⱼ) Aₗ qⱼ = 0]: [Aₗ qⱼ = 0] unless
    [dⱼ = l], and as [qⱼ = Σₗ Aₗ qⱼ] is not [0], [dⱼ] is some [l = b j],
    with [A_{b j} qⱼ = qⱼ] ([cochran_label]). Then [Aᵢ Q = Q Dᵢ]. RankConj
    bounds [rank Aᵢ] by the size of [b⁻¹(i)]; the sizes and the ranks
    both sum to [n], so they agree.

    Original; it supplies the common eigenbasis on which the route of
    docs/hints/22-statistics.md proves Cochran's theorem in the form of
    Gentle, *Theory of Statistics* (the author's PDF ©2000–2025),
    Theorem 5.13, p. 432. The route is the hint's.

    Contents:
    1. Distinct weights
    2. Labels from a weighted sum
    3. The common basis
    4. The sizes of the labels

    Layer: Statistics.
    Dependencies: Statistics CochranRank; LinearAlgebra RankConj,
    SpectralSymmetric, RankSum, RankNullity, Eigenvalues, Householder,
    SymmetricIdempotent, Symmetric, VectorSpace; Analysis Sqrt; Algebra
    Module, FreeModule, Matrix, MatrixRing, MatrixTranspose, CRingTactic,
    PairSums; Combinatorics ListSum, FiniteSum, FiniteSumRing, FinSearch;
    Reals Axioms, Derived, Ring, Order; Hierarchy FinSets, Operations,
    Notations, Monoid, Group, Ring, Field, DecField, OrderedRing,
    OrderedField; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring Field
  DecField OrderedRing OrderedField.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FinSearch.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose
  CRingTactic PairSums.
From Quince.LinearAlgebra Require Import VectorSpace Symmetric SymmetricIdempotent Householder
  Eigenvalues SpectralSymmetric RankNullity RankSum RankConj.
From Quince.Statistics Require Import CochranRank.

Local Open Scope hierarchy_scope.

#[local] Instance plus_nat_cochran_basis : Plus nat := nat_add.
#[local] Instance zero_nat_cochran_basis : Zero nat := O.
#[local] Instance one_nat_cochran_basis : One nat := 1%nat.

(** * 1. Distinct weights *)

(** [of_nat] into the reals is injective. *)
Lemma of_nat_inj_R (a b : nat) (e : of_nat (A := R) a = of_nat b) : a = b.
Proof.
  revert b e; induction a as [| a IH]; intros [| b] e.
  - reflexivity.
  - elim (Rlt_irrefl 0 (transport (fun t => 0 < t) e^ (of_nat_pos b))).
  - elim (Rlt_irrefl 0 (transport (fun t => 0 < t) e (of_nat_pos a))).
  - exact (ap S (IH b (group_cancel_l (op := plus) 1 _ _ e))).
Qed.

(** * 2. Labels from a weighted sum *)

Section Labels.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  Context {k n : nat} (A : Fin k -> matrix (R := R) n n) (hi : forall i, idempotent (A i))
    (ho : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0)
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v).

  (** The weight of the [i]-th matrix is [i] itself. *)
  Definition cochran_weight (i : Fin k) : R := of_nat (fin_to_nat i).

  Definition cochran_weighted : matrix (R := R) n n
    := fun u v => sum_fin k (fun i => cochran_weight i * A i u v).

  Lemma cochran_mult_kronecker (l i : Fin k) (u v : Fin n)
    : matrix_mult (A l) (A i) u v = A l u v * kronecker k l i.
  Proof.
    destruct (dec_paths l i) as [p | p].
    - destruct p. rewrite kronecker_refl, Rmult_1_r. exact (ap (fun M => M u v) (hi l)).
    - rewrite (kronecker_neq _ _ _ p), ring_mult_0_r. exact (ho l i p u v).
  Qed.

  (** [Aₗ W = l·Aₗ]. *)
  Lemma cochran_mult_weighted (l : Fin k) (u v : Fin n)
    : matrix_mult (A l) cochran_weighted u v = cochran_weight l * A l u v.
  Proof.
    unfold cochran_weighted, matrix_mult.
    refine (sum_fin_ext n _ (fun m => sum_fin k (fun i => cochran_weight i * (A l u m * A i m v)))
              (fun m => _) @ _).
    { refine (sum_fin_mult_l _ _ _ @ _). apply sum_fin_ext; intro i. cring_paths. }
    refine (sum_fin_swap n k _ @ _).
    refine (sum_fin_ext k _ (fun i => (cochran_weight i * A l u v) * kronecker k l i) (fun i => _)
            @ sum_kronecker k _ l).
    refine ((sum_fin_mult_l _ _ _)^ @ _).
    change (cochran_weight i * matrix_mult (A l) (A i) u v
            = cochran_weight i * A l u v * kronecker k l i).
    rewrite cochran_mult_kronecker. cring_paths.
  Qed.

  (** [l·(Aₗ q) = d·(Aₗ q)] for an eigenvector [q] of [W]. *)
  Lemma cochran_eigen_component (q : fvec n) (d : R)
    (e : matrix_apply cochran_weighted q = scalar d q) (l : Fin k) (u : Fin n)
    : cochran_weight l * matrix_apply (A l) q u = d * matrix_apply (A l) q u.
  Proof.
    refine (_ @ ap (fun x => matrix_apply (A l) x u) e @ _).
    - rewrite <- matrix_apply_mult. unfold matrix_apply.
      refine (sum_fin_mult_l _ _ _ @ sum_fin_ext n _ _ (fun v => _)).
      rewrite cochran_mult_weighted. cring_paths.
    - unfold matrix_apply. refine (_ @ (sum_fin_mult_l _ _ _)^).
      apply sum_fin_ext; intro v. change (A l u v * (d * q v) = d * (A l u v * q v)).
      cring_paths.
  Qed.

  Lemma cochran_sum_apply (q : fvec n) (u : Fin n)
    : sum_fin k (fun l => matrix_apply (A l) q u) = q u.
  Proof.
    refine (_ @ ap (fun x => x u) (matrix_apply_identity q)).
    exact (ap (fun x => x u) (matrix_apply_sum _ A hsum q) @ sum_fin_at _ u)^.
  Qed.

  (** A nonzero eigenvector of [W] is fixed by one [A_l] and killed by
      the others. *)
  Lemma cochran_label (q : fvec n) (d : R) (e : matrix_apply cochran_weighted q = scalar d q)
    (nz : ~ (forall u, q u = 0))
    : {l : Fin k & forall i u, matrix_apply (A i) q u = kronecker k l i * q u}.
  Proof.
    assert (z : forall i u, d <> cochran_weight i -> matrix_apply (A i) q u = 0).
    { intros i u ne. destruct (dec_paths (matrix_apply (A i) q u) 0) as [p | p]; [exact p |].
      pose proof (isintegraldomain_isdecfield (A := R)) as hID.
      elim (ne (intdom_mult_cancel_r _ _ _ p (cochran_eigen_component q d e i u))^). }
    destruct (search_fin (fun l => d = cochran_weight l) (fun l => dec_paths _ _))
      as [[l el] | none].
    - exists l. intros i u. destruct (dec_paths l i) as [p | p].
      + destruct p. rewrite kronecker_refl, Rmult_1_l.
        refine (_ @ cochran_sum_apply q u). symmetry.
        refine (sum_fin_ext k _ (fun l' => matrix_apply (A l') q u * kronecker k l l')
                  (fun l' => _) @ sum_kronecker k _ l).
        destruct (dec_paths l l') as [p | p].
        * destruct p. rewrite kronecker_refl, Rmult_1_r. reflexivity.
        * rewrite (kronecker_neq _ _ _ p), ring_mult_0_r. apply z. intro w.
          exact (p (fin_to_nat_inj _ _ (of_nat_inj_R _ _ (el^ @ w)))).
      + rewrite (kronecker_neq _ _ _ p), ring_mult_0_l. apply z. intro w.
        exact (p (fin_to_nat_inj _ _ (of_nat_inj_R _ _ (el^ @ w)))).
    - elim nz. intro u. refine ((cochran_sum_apply q u)^ @ _).
      exact (sum_fin_ext k _ (fun _ => 0) (fun l => z l u (none l)) @ sum_fin_zero k).
  Qed.

  Lemma cochran_weighted_symmetric (hs : forall i, matrix_symmetric (A i))
    : matrix_symmetric cochran_weighted.
  Proof.
    apply path_forall; intro u; apply path_forall; intro v.
    change (sum_fin k (fun i => cochran_weight i * A i v u)
            = sum_fin k (fun i => cochran_weight i * A i u v)).
    apply sum_fin_ext; intro i. exact (ap (fun M => cochran_weight i * M u v) (hs i)).
  Qed.

End Labels.

(** The last of three matrices has weight [2]. *)
Example cochran_weight_last : cochran_weight (fin_last : Fin 3) = 1 + (1 + 0) := idpath.

(** With one matrix, the weighted sum is [0 · A₀]. *)
Example cochran_weighted_one `{Funext} {n : nat} (A : Fin 1 -> matrix (R := R) n n)
  (u v : Fin n) : cochran_weighted A u v = 0 + of_nat 0 * A (inr tt) u v
  := idpath.

(** * 3. The common basis *)

Section CommonBasis.

  Context `{Funext}.

  #[local] Existing Instance R_decpaths.

  (** Idempotent symmetric [Aᵢ] with [AᵢAⱼ = 0] and [Σ Aᵢ = I] are
      diagonal in one orthonormal basis. *)
  Theorem cochran_common_basis {k n : nat} (A : Fin k -> matrix (R := R) n n)
    (hs : forall i, matrix_symmetric (A i)) (hi : forall i, idempotent (A i))
    (ho : forall i j, i <> j -> forall u v, matrix_mult (A i) (A j) u v = 0)
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
    : {Q : matrix n n & {b : Fin n -> Fin k &
        (matrix_orthogonal Q
         * forall i, A i = matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                                     (matrix_transpose Q)))%type}}.
  Proof.
    destruct (spectral_symmetric sqrt sqrt_sqrt (cochran_weighted A)
                (cochran_weighted_symmetric A hs)) as [Q [d [[hQ hd] _]]].
    pose (lab := fun j => cochran_label A hi ho hsum (matrix_col Q j) (d j)
                            (orthogonal_diag_eigen _ Q d hQ hd j) (orthogonal_col_nonzero Q hQ j)).
    exists Q, (fun j => (lab j).1).
    exact (hQ, fun i => conj_diag_of_cols Q hQ _ (A i) (fun u j => (lab j).2 i u)).
  Qed.

  (** * 4. The sizes of the labels *)

  (** For symmetric [Aᵢ] with [Σ Aᵢ = I] and [Σ rank Aᵢ = n]: one
      orthogonal [Q] and labels [b] with [Aᵢ = Q Dᵢ Qᵀ], [b⁻¹(i)] of size
      [rank Aᵢ]. *)
  Theorem cochran_basis {k n : nat} (A : Fin k -> matrix (R := R) n n)
    (hs : forall i, matrix_symmetric (A i))
    (hsum : forall u v, sum_fin k (fun i => A i u v) = identity_matrix n u v)
    (hr : sum_fin k (fun i => matrix_rank (A i)) = n)
    : {Q : matrix n n & {b : Fin n -> Fin k &
        (matrix_orthogonal Q
         * (forall i, A i = matrix_mult Q (matrix_mult (matrix_diag (fun j => kronecker k (b j) i))
                                                      (matrix_transpose Q)))
         * (forall i, sum_fin n (fun j => kronecker (R := nat) k (b j) i) = matrix_rank (A i)))%type}}.
  Proof.
    destruct (cochran_rank A hs hsum hr) as [hi ho].
    destruct (cochran_common_basis A hs hi ho hsum) as [Q [b [hQ hA]]].
    exists Q, b. refine ((hQ, hA), _).
    pose (c := fun i => sum_fin n (fun j => kronecker (R := nat) k (b j) i)).
    assert (hle : forall i, (matrix_rank (A i) <= c i)%nat).
    { intro i. rewrite (hA i). exact (rank_conj_indicator Q b i). }
    pose proof (sum_fin_fiber_sizes b : sum_fin k c = n) as hc.
    intro i. symmetry. apply (sum_fin_le_eq_nat (fun i => matrix_rank (A i)) c hle).
    rewrite hc, hr. exact (leq_refl _).
  Qed.

End CommonBasis.
