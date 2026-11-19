(** The thin singular value decomposition of a real matrix: [A = B D Cᵀ]
    with [B] and [C] of orthonormal columns, [D = diag(s)] with [s]
    positive and decreasing, and the size of [D] the rank of [A]. The
    spectral theorem for [-(Aᵀ A)] gives the eigenvalues of [Aᵀ A]
    descending ([spectral_symmetric_desc]); the square root is monotone
    on [0 ≤ x] ([sqrt_le]), so the positive singular values come first,
    below some [r] ([fin_lower_split]); the terms after [r] of SVD's sum
    vanish ([sum_fin_vanish_from]), which leaves [r] columns. The columns of
    [B] are then a basis of the image of [A], so [r] is the rank
    ([thin_svd_rank]). The square root is a section hypothesis, as in
    SVD.

    Original. The statement is Axler, *Linear Algebra Done Right*, 4th
    ed. (2024), 7.80 (matrix version of SVD, p. 277), with the order of
    7.65 (singular values, p. 271), both read on the author's PDF.
    Differences: the field is [R], so [C*] is [Cᵀ]; Axler assumes the
    rank [m ≥ 1], and here the rank may be [0], when [B], [D] and [C]
    are empty and [A = 0]. The proof is not Axler's, which takes the
    rank from 3.78 and an SVD of length [m]; here the length comes
    first and the rank from it.

    Contents:
    1. Descending eigenvalues and the square root
    2. Cutting a sum at [r]
    3. The thin decomposition and its size

    Layer: LinearAlgebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinOffset Operations
  Notations Monoid Ring Field OrderedRing OrderedField OrderedSquares
  CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import PairSums Module KernelImage FreeModule
  FreeModuleRec Matrix MatrixRing MatrixTranspose.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.LinearAlgebra Require Import VectorSpace DotProduct Dimension Symmetric
  Semidefinite LeastSquares Householder SpectralSymmetric SVD RankNullity EckartYoung.

Local Open Scope hierarchy_scope.

Section SVDThin.

  Context `{Funext} (sqrt : R -> R) (sqrt_nonneg : forall x, 0 ≤ sqrt x)
    (sqrt_square : forall x, 0 ≤ x -> sqrt x * sqrt x = x).

  #[local] Existing Instance R_decpaths.

  (** * 1. Descending eigenvalues and the square root *)

  Lemma sqrt_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) (hx : 0 ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y.
  Proof.
    destruct (le_lt_dec (sqrt x) (sqrt y)) as [p | p]; [exact p |].
    pose proof (hy := Rle_trans _ _ _ hx hxy).
    pose proof (square_le _ _ (sqrt_nonneg y) (strict_ordered_ring_lt_le _ _ p)) as q.
    rewrite (sqrt_square _ hx), (sqrt_square _ hy) in q.
    destruct (Rle_antisym _ _ hxy q). elim (Rlt_irrefl _ p).
  Qed.

  (** The spectral theorem with the eigenvalues descending, from the
      ascending one for [-A]. *)
  Lemma spectral_symmetric_desc `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (A : matrix (R := R) n n) (hA : matrix_symmetric A)
    : {Q : matrix n n & {d : fvec n & ((matrix_orthogonal Q)
        * (matrix_mult (matrix_transpose Q) (matrix_mult A Q) = matrix_diag d)
        * (forall i j : Fin n, (fin_to_nat i <= fin_to_nat j)%nat -> d j ≤ d i))%type}}.
  Proof.
    pose (A' := fun i j => - A i j : R).
    assert (hA' : matrix_symmetric A').
    { apply path_forall; intro i. apply path_forall; intro j. unfold A'.
      exact (ap neg (ap10 (ap10 hA i) j)). }
    destruct (spectral_symmetric sqrt sqrt_square A' hA') as [Q [d [[hQ hd] hs]]].
    exists Q, (fun k => - d k). refine ((hQ, _), _).
    - apply path_forall; intro i. apply path_forall; intro j.
      pose proof (ap10 (ap10 hd i) j) as e. unfold matrix_diag, matrix_mult in *.
      assert (e' : forall l, sum_fin n (fun p => A' l p * Q p j)
                             = - sum_fin n (fun p => A l p * Q p j)).
      { intro l. rewrite <- sum_fin_neg. apply sum_fin_ext; intro p. unfold A'.
        cring_paths. }
      assert (e'' : sum_fin n (fun l => matrix_transpose Q i l
                                        * sum_fin n (fun p => A' l p * Q p j))
                    = - sum_fin n (fun l => matrix_transpose Q i l
                                            * sum_fin n (fun p => A l p * Q p j))).
      { rewrite <- sum_fin_neg. apply sum_fin_ext; intro l. rewrite e'. cring_paths. }
      rewrite e'' in e. set (X := sum_fin _ _) in *.
      rewrite <- (ring_neg_neg X), e. cring_paths.
    - intros i j q. apply le_of_sub_nonneg.
      assert (e : - d i - - d j = d j - d i) by cring_paths.
      rewrite e. exact (sub_nonneg_of_le _ _ (hs i j q)).
  Qed.

  (** * 2. Cutting a sum at [r] *)

  (** A decidable family on [Fin n] closed downward holds exactly below
      some [r ≤ n]. *)
  Lemma fin_lower_split {n : nat} (P : Fin n -> Type) (dP : forall k, Decidable (P k))
    (down : forall i j, (fin_to_nat i <= fin_to_nat j)%nat -> P j -> P i)
    : {r : nat & ((r <= n)%nat * (forall k, P k -> (fin_to_nat k < r)%nat)
                  * (forall k, (fin_to_nat k < r)%nat -> P k))%type}.
  Proof.
    induction n as [| n IH].
    - exists 0%nat. refine ((leq_refl 0, fun k => Empty_rec k), fun k => Empty_rec k).
    - destruct (IH (fun k => P (inl k)) (fun k => dP (inl k))
                  (fun i j q => down (inl i) (inl j) q)) as [r [[hr h1] h2]].
      destruct (dP (inr tt)) as [p | np].
      + exists (S n). refine ((leq_refl _, fun k _ => is_bounded_fin_to_nat k), _).
        intros k _. exact (down k (inr tt) (leq_pred' (is_bounded_fin_to_nat k)) p).
      + exists r. refine ((leq_succ_r hr, _), _).
        * intros [k | []] q; [exact (h1 k q) | elim (np q)].
        * intros [k | []] q; [exact (h2 k q) | elim (lt_irrefl _ (leq_trans q hr))].
  Qed.

  (** A sum over [Fin n] whose terms vanish from [r] on is the sum of
      its first [r] terms. *)
  Lemma sum_fin_vanish_from {X : Type} `{Plus X} `{Zero X} (hX : IsMonoid (A := X) plus 0)
    {r n : nat} (h : (r <= n)%nat) (g : Fin n -> X)
    (hz : forall k, (r <= fin_to_nat k)%nat -> g k = 0)
    : sum_fin n g = sum_fin r (fun j => g (fin_offset 0 h j)).
  Proof.
    revert r h g hz. induction n as [| n IH]; intros r h g hz.
    - destruct r as [| r]; [reflexivity | elim (not_lt_zero_r _ h)].
    - destruct (leq_dichotomy r n) as [q | q].
      + change (sum_fin n (fun k => g (inl k)) + g (inr tt)
                = sum_fin r (fun j => g (fin_offset 0 h j))).
        rewrite (hz (inr tt) q), (monoid_unit_r (op := plus)).
        refine (IH r q _ (fun k => hz (inl k)) @ _).
        apply sum_fin_ext; intro j. apply ap. apply fin_to_nat_inj.
        exact (fin_offset_nat 0 q j @ (fin_offset_nat 0 h j)^).
      + destruct (leq_antisym q h). apply sum_fin_ext; intro j. apply ap.
        apply fin_to_nat_inj. exact (fin_offset_nat 0 h j)^.
  Qed.

  (** * 3. The thin decomposition and its size *)

  (** [B], [C] with orthonormal columns, [s] positive and decreasing,
      and [A = B diag(s) Cᵀ]. *)
  Definition is_thin_svd {m n r : nat} (A : matrix (R := R) m n) (B : matrix m r)
    (s : fvec r) (C : matrix n r) : Type
    := ((forall i j, dot (matrix_col B i) (matrix_col B j) = kronecker r i j)
        * (forall i j, dot (matrix_col C i) (matrix_col C j) = kronecker r i j)
        * (forall k, 0 < s k)
        * (forall i j : Fin r, (fin_to_nat i <= fin_to_nat j)%nat -> s j ≤ s i)
        * (A = matrix_mult B (matrix_mult (matrix_diag s) (matrix_transpose C))))%type.

  Example is_thin_svd_zero {m n : nat} (B : matrix (R := R) m 0) (s : fvec 0)
    (C : matrix n 0) : is_thin_svd (fun _ _ => 0) B s C.
  Proof.
    refine ((((fun i => Empty_rec i, fun i => Empty_rec i), fun k => Empty_rec k),
              fun i => Empty_rec i), _).
    apply path_forall; intro a. apply path_forall; intro b. reflexivity.
  Qed.

  Theorem svd_thin_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n : nat} (A : matrix (R := R) m n)
    : {r : nat & {B : matrix m r & {s : fvec r & {C : matrix n r & is_thin_svd A B s C}}}}.
  Proof.
    destruct (spectral_symmetric_desc (gram A) (gram_symmetric A)) as [Q [d [[hQ hd] hdesc]]].
    destruct (svd_eigen sqrt sqrt_nonneg sqrt_square A Q d hQ hd) as [f [[[he hs] hf] hA]].
    pose (s := fun k => sqrt (d k)).
    assert (hsdesc : forall i j, (fin_to_nat i <= fin_to_nat j)%nat -> s j ≤ s i)
      by (intros i j q; exact (sqrt_le _ _ (gram_eigen_nonneg A Q d hQ hd j) (hdesc i j q))).
    assert (dpos : forall k, Decidable (0 < s k)).
    { intro k. destruct (le_lt_dec (s k) 0) as [p | p].
      - right. intro q. exact (Rlt_irrefl _ (Rlt_le_trans _ _ _ q p)).
      - left. exact p. }
    destruct (fin_lower_split (fun k => 0 < s k) dpos
                (fun i j q p => Rlt_le_trans _ _ _ p (hsdesc i j q))) as [r [[hr h1] h2]].
    pose (idx := fin_offset 0 hr).
    assert (hidx : forall j, 0 < s (idx j)).
    { intro j. apply h2. unfold idx. rewrite fin_offset_nat. exact (is_bounded_fin_to_nat j). }
    exists r, (fun a j => f (idx j) a), (fun j => s (idx j)), (fun a j => Q a (idx j)).
    refine ((((_, _), hidx), _), _).
    - intros i j. exact (hf (idx i) (idx j) (hidx i) (hidx j) @ fin_offset_kronecker 0 hr i j).
    - intros i j. exact (he (idx i) (idx j) @ fin_offset_kronecker 0 hr i j).
    - intros i j q. apply hsdesc. unfold idx. rewrite !fin_offset_nat. exact q.
    - apply matrix_eq_of_apply; intro v.
      rewrite hA, !matrix_apply_mult, matrix_apply_columns, fvec_rec_at, matrix_apply_diag.
      unfold svd_apply. refine (sum_fin_vanish_from _ hr _ _ @ _).
      2: { apply sum_fin_ext; intro j. rewrite transpose_apply_col, dot_comm. reflexivity. }
      intros k q. destruct (le_lt_dec (s k) 0) as [p | p].
      2: elim (lt_irrefl _ (leq_trans (h1 k p) q)).
      change (sqrt (d k)) with (s k). rewrite (Rle_antisym _ _ p (hs k)), ring_mult_0_l.
      exact (scalar_zero_l _).
  Qed.

  (** The size of a thin decomposition is the rank: the columns of [B]
      are a basis of the image of [A]. *)
  Lemma thin_svd_rank `{lem : ExcludedMiddle} `{ua : Univalence}
      {m n r : nat} (A : matrix (R := R) m n) (B : matrix m r) (s : fvec r)
    (C : matrix n r) (h : is_thin_svd A B s C) : r = matrix_rank A.
  Proof.
    destruct h as [[[[hB hC] hs] _] hA].
    refine (has_dim_unique (image (matrix_apply A)) r (matrix_rank A) _ (has_dim_image A)).
    apply tr. exists (matrix_col B). refine (orthonormal_lin_indep _ hB, _).
    intro w. split; intro hw; strip_truncations; apply tr.
    - destruct hw as [v p].
      exists (matrix_apply (matrix_mult (matrix_diag s) (matrix_transpose C)) v).
      rewrite <- matrix_apply_columns, <- matrix_apply_mult, <- hA. exact p.
    - destruct hw as [c p].
      exists (matrix_apply C (fun j => c j / s j)).
      assert (hCC : matrix_mult (matrix_transpose C) C = identity_matrix r).
      { apply path_forall; intro i. apply path_forall; intro j. exact (hC i j). }
      rewrite hA, !matrix_apply_mult, <- (matrix_apply_mult (matrix_transpose C)), hCC,
        matrix_apply_identity, matrix_apply_diag, matrix_apply_columns, <- p.
      apply ap. apply path_forall; intro j.
      assert (q : s j * (c j / s j) = c j * (s j / s j)) by cring_paths.
      rewrite q, (decfield_mult_inv (s j) (fun z => ne_of_lt _ _ (hs j) z^)).
      exact (monoid_unit_r (op := mult) _).
  Qed.

  (** Axler, 7.80, with 7.65's order: the size is the rank and the
      singular values decrease. *)
  Theorem svd_thin `{lem : ExcludedMiddle} `{ua : Univalence} {m n : nat} (A : matrix (R := R) m n)
    : {B : matrix m (matrix_rank A) & {s : fvec (matrix_rank A) & {C : matrix n (matrix_rank A)
        & is_thin_svd A B s C}}}.
  Proof.
    destruct (svd_thin_exists A) as [r [B [s [C h]]]].
    destruct (thin_svd_rank A B s C h)^. exact (B; s; C; h).
  Qed.

End SVDThin.
