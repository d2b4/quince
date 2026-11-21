(** Convergent sequences of reals: [Un_cv u l] holds when for every
    positive [eps] there is, merely, an index past which every term is
    within [eps] of [l]; a proposition, by the [Funext]
    that [Univalence] gives. Constant sequences
    converge, convergence respects pointwise equality and shifts of the
    index both ways, a point within every positive distance of another
    equals it ([cond_eq]), and a limit is unique ([UL_sequence]).

    Original. The statements follow Rocq Stdlib's Rseries.v and
    SeqProp.v in name where a name exists there, with the truncated
    existential in place of Stdlib's [exists]; nothing is copied, the
    proofs are written against Reals/.

    Contents:
    1. Halves
    2. [Un_cv]; constants, extensionality, shifts (by [k] and by one),
       subsequences
    3. Uniqueness of the limit

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Halves *)

Lemma Rhalf_pos `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) : 0 < eps -> 0 < eps / 2.
Proof. intro. linarith. Qed.

Lemma Rhalf_sum `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R) : eps / 2 + eps / 2 = eps.
Proof.
  refine (_ @ ap (mult eps) (Rinv_l 2 (Rlt_neq 2 Rlt_0_2)) @ Rmult_1_r eps). cring_paths.
Qed.

(** The midpoint of [m] and [l], seen from either end. *)
Lemma Rhalf_mid `{lem : ExcludedMiddle} `{ua : Univalence}
  (l m : R) : m + (l - m) / 2 = l - (l - m) / 2.
Proof.
  transitivity (m + ((l - m) / 2 + (l - m) / 2) - (l - m) / 2).
  - cring_paths.
  - rewrite (Rhalf_sum (l - m)). cring_paths.
Qed.

(** * 2. [Un_cv]; constants, extensionality, shifts *)

Definition Un_cv `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> R) (l : R) : Type
  := forall eps : R, 0 < eps
     -> merely {N : nat & forall n : nat, (N <= n)%nat -> Rdist (u n) l < eps}.

Global Instance ishprop_Un_cv `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : IsHProp (Un_cv u l).
Proof. unfold Un_cv. exact _. Qed.

Lemma Un_cv_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) : Un_cv (fun _ => c) c.
Proof.
  intros eps Heps. apply tr. exists 0%nat. intros n _.
  exact (Rlt_rewrite_l (Rdist_eq c)^ Heps).
Qed.

Example Un_cv_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : Un_cv (fun _ => 0) 0 := Un_cv_const 0.

Lemma Un_cv_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (u v : nat -> R) (l : R) (h : forall n, u n = v n) : Un_cv u l -> Un_cv v l.
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists N. intros n Hn.
  exact (Rlt_rewrite_l (ap (fun w => Rdist w l) (h n)) (HN n Hn)).
Qed.

Lemma Un_cv_shift `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> R) (l : R) (k : nat)
  : Un_cv u l -> Un_cv (fun n => u (n + k)%nat) l.
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists N. intros n Hn.
  exact (HN (n + k)%nat (leq_trans Hn (leq_add_r n k))).
Qed.

Lemma Un_cv_unshift `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> R) (l : R) (k : nat)
  : Un_cv (fun n => u (n + k)%nat) l -> Un_cv u l.
Proof.
  intros Hu eps Heps.
  refine (Trunc_rec _ (Hu eps Heps)). intros [N HN]. apply tr. exists (N + k)%nat. intros n Hn.
  refine (Rlt_rewrite_l (ap (fun i => Rdist (u i) l) _) (HN (n - k)%nat (leq_moveL_nV k Hn))).
  exact (nat_add_sub_l_cancel (leq_trans (leq_add_l k N) Hn)).
Qed.

Definition nat_add_1 (n : nat) : (n + 1)%nat = S n
  := nat_add_succ_r n 0 @ ap S (nat_add_zero_r n).

Lemma Un_cv_shift_S `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : Un_cv u l -> Un_cv (fun n => u (S n)) l.
Proof.
  intro Hu. exact (Un_cv_ext _ _ _ (fun n => ap u (nat_add_1 n)) (Un_cv_shift u l 1 Hu)).
Qed.

Lemma Un_cv_unshift_S `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) : Un_cv (fun n => u (S n)) l -> Un_cv u l.
Proof.
  intro Hu. exact (Un_cv_unshift u l 1 (Un_cv_ext _ _ _ (fun n => ap u (nat_add_1 n)^) Hu)).
Qed.

(** A subsequence along indices with [m ≤ φ m] has the same limit. *)
Lemma Un_cv_subseq `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l : R) (φ : nat -> nat) (hφ : forall m, (m <= φ m)%nat)
  : Un_cv u l -> Un_cv (fun m => u (φ m)) l.
Proof.
  intros hu eps he. refine (Trunc_functor (-1) _ (hu eps he)). intros [N hN].
  exists N. intros m hm. exact (hN _ (leq_trans hm (hφ m))).
Qed.

(** * 3. Uniqueness of the limit *)

Lemma Rle_0_epsilon `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (h : forall eps : R, 0 < eps -> x < eps) : x ≤ 0.
Proof.
  destruct (Rle_lt_dec x 0) as [p | p].
  - exact p.
  - exact (Empty_rec (Rlt_irrefl x (h x p))).
Qed.

Lemma cond_eq `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) (h : forall eps : R, 0 < eps -> Rdist x y < eps) : x = y.
Proof.
  apply (fst (Rdist_refl x y)).
  exact (Rle_antisym _ _ (Rle_0_epsilon _ h) (Rdist_pos x y)).
Qed.

Lemma UL_sequence `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : nat -> R) (l1 l2 : R) : Un_cv u l1 -> Un_cv u l2 -> l1 = l2.
Proof.
  intros H1 H2. apply cond_eq. intros eps Heps.
  refine (Trunc_rec _ (H1 (eps / 2) (Rhalf_pos eps Heps))). intros [N1 HN1].
  refine (Trunc_rec _ (H2 (eps / 2) (Rhalf_pos eps Heps))). intros [N2 HN2].
  refine (Rle_lt_trans _ _ _ (Rdist_tri l1 l2 (u (nat_max N1 N2))) _).
  refine (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ _ _)).
  - exact (Rlt_rewrite_l (Rdist_sym _ _) (HN1 _ (leq_nat_max_l N1 N2))).
  - exact (HN2 _ (leq_nat_max_r N1 N2)).
Qed.
