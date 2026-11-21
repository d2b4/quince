(** The Archimedean property of the reals in the forms the
    limits of Analysis/ use: [INR] is monotone and reflects the order,
    turns products and powers in [nat] into those in [R], the inverse
    reverses the order on positives, and for every positive [eps] the
    terms [/ INR (S n)] are eventually below it.

    Original. The statements follow Rocq Stdlib's RIneq.v and
    Rlimit.v in name where a name exists there; nothing is copied,
    the proofs are written against Axioms.v, whose [archimedes] is
    Reals/Laws', from the Archimedean property of the cuts.

    Contents:
    1. [INR] is monotone, reflects order, and keeps products and powers
    2. The inverse on positives
    3. Archimedean bounds

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
Local Open Scope hierarchy_scope.

(** * 1. [INR] is monotone, reflects order, and keeps products and powers *)

Lemma INR_le `{ua : Univalence} (n m : nat) : (n <= m)%nat -> INR n ≤ INR m.
Proof.
  intro p. induction p as [| m p IH].
  - exact (Rle_refl _).
  - refine (Rle_trans _ _ _ IH _).
    refine (Rle_rewrite_r _ (Rle_plus_nonneg (INR m) 1 (Rlt_le_incl 0 1 Rlt_0_1))).
    cbn. cring_paths.
Qed.

Lemma INR_lt `{ua : Univalence} (n m : nat) : (n < m)%nat -> INR n < INR m.
Proof.
  intro p.
  refine (Rlt_le_trans _ (INR (S n)) _ _ (INR_le (S n) m p)).
  refine (Rlt_rewrite_r _ (Rlt_plus_pos (INR n) 1 Rlt_0_1)). cbn. cring_paths.
Qed.

(** Order in [nat] is reflected by [INR]. *)
Lemma INR_le_inv `{ua : Univalence} (n m : nat) : INR n ≤ INR m -> (n <= m)%nat.
Proof.
  intro h. destruct (leq_dichotomy n m) as [l | l]; [exact l |].
  exact (Empty_rec (Rlt_irrefl _ (Rle_lt_trans _ _ _ h (INR_lt m n l)))).
Qed.

Lemma INR_lt_inv `{ua : Univalence} (n m : nat) (h : INR n < INR m) : (n < m)%nat.
Proof.
  destruct (leq_dichotomy m n) as [l | l]; [destruct (Rlt_not_le _ _ h (INR_le _ _ l)) | exact l].
Qed.

Lemma INR_inj `{ua : Univalence} (n m : nat) (e : INR n = INR m) : n = m.
Proof.
  exact (leq_antisym (INR_le_inv n m (transport (fun t => INR n ≤ t) e (Rle_refl _)))
           (INR_le_inv m n (transport (fun t => t ≤ INR n) e (Rle_refl _)))).
Qed.

Lemma INR_mul_nat `{ua : Univalence} (n m : nat) : INR (n * m) = INR n * INR m.
Proof. rewrite !INR_of_nat. exact (of_nat_mul n m). Qed.

Lemma INR_2 `{ua : Univalence} : INR 2 = 2.
Proof. cbn. cring_paths. Qed.

(** [INR] turns powers in [nat] into powers in [R]. *)
Lemma INR_nat_pow `{ua : Univalence} (b k : nat) : INR (nat_pow b k) = pow (INR b) k.
Proof.
  induction k as [| k IH].
  - cbn. cring_paths.
  - change (INR (b * nat_pow b k) = INR b * pow (INR b) k).
    rewrite INR_mul_nat, IH. reflexivity.
Qed.

(** * 2. The inverse on positives *)

Lemma Rinv_involutive_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 < x -> / / x = x.
Proof.
  intro Hx.
  pose proof (Rinv_l x (Rlt_neq x Hx)) as H1.
  pose proof (Rinv_l (/ x) (Rlt_neq _ (Rinv_pos x Hx))) as H2.
  transitivity (/ / x * (x * / x)). { rewrite H1. cring_paths. }
  transitivity (x * (/ x * / / x)). { cring_paths. }
  rewrite H2. cring_paths.
Qed.

Lemma Rinv_lt_contravar `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> x < y -> / y < / x.
Proof.
  intros Hx Hxy.
  pose proof (Rlt_trans 0 x y Hx Hxy) as Hy.
  apply (Rmult_lt_reg_l (x * y) _ _ (Rmult_lt_0_compat x y Hx Hy)).
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ Hxy)); cfield_lra.
Qed.

Lemma Rinv_le_contravar `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> x ≤ y -> / y ≤ / x.
Proof.
  intros Hx [Hxy | e].
  - left. exact (Rinv_lt_contravar x y Hx Hxy).
  - right. exact (ap Rinv e^).
Qed.

(** * 3. Archimedean bounds *)

(** Some [/ INR (S N)] lies below any positive [eps]. *)
Lemma archimedes_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (eps : R) : 0 < eps -> merely {N : nat & / INR (S N) < eps}.
Proof.
  intro Heps.
  refine (Trunc_rec _ (archimedes (/ eps))). intros [N HN].
  apply tr. exists N.
  refine (Rlt_rewrite_r (Rinv_involutive_pos eps Heps) _).
  refine (Rinv_lt_contravar _ _ (Rinv_pos eps Heps) _).
  exact (Rlt_le_trans _ _ _ HN (INR_le N (S N) (leq_succ_r (leq_refl N)))).
Qed.

(** And so do all the later terms. *)
Lemma Rinv_INR_lt `{lem : ExcludedMiddle} `{ua : Univalence} (eps : R)
  : 0 < eps -> merely {N : nat & forall n : nat, (N <= n)%nat -> / INR (S n) < eps}.
Proof.
  intro Heps.
  refine (Trunc_rec _ (archimedes_inv eps Heps)). intros [N HN].
  apply tr. exists N. intros n Hn.
  refine (Rle_lt_trans _ _ _ _ HN).
  exact (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le (S N) (S n) (leq_succ Hn))).
Qed.
