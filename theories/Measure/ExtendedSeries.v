(** Countable sums in [[0, ∞]]. Addition makes [ennreal] a commutative
    monoid, so its partial sums are [sum_range] of section 1. Under
    [ExcludedMiddle] the sum of a sequence, [esum u], is the supremum
    of its partial sums, which always exists in [[0, ∞]]; no
    convergence is asked. The supremum of the sum of two increasing
    sequences is the sum of their suprema, so [esum] is additive; it is
    monotone, a sequence that vanishes from [N] on sums to its [N]-th
    partial sum, and a sum is its first term plus the sum of the rest. [of_real] sends a real to [[0, ∞]], negative
    reals to [0]; a convergent series of non-negative reals sums under
    [esum] to [of_real] of its limit.

    Original; Folland, *Real Analysis*, chapter 0 (sums of
    non-negative terms), for the statements, with Mathlib's [tsum] on
    [ENNReal] and [ENNReal.ofReal] read for the shapes.

    Contents:
    1. Addition as a commutative monoid; partial sums
    2. Suprema of sums of increasing sequences
    3. Countable sums
    4. Real series

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid RangeSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities Sum.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedReal ExtendedSup.

Local Open Scope hierarchy_scope.

(** * 1. Addition as a commutative monoid; partial sums *)

Global Instance iscommutativemonoid_ennreal_plus `{ua : Univalence}
    : IsCommutativeMonoid (A := ennreal) plus 0.
Proof.
  repeat split.
  - exact _.
  - exact ennreal_plus_assoc.
  - exact ennreal_plus_zero_l.
  - intro a. exact (ennreal_plus_comm a 0 @ ennreal_plus_zero_l a).
  - exact ennreal_plus_comm.
Qed.

Lemma ennreal_plus_le_compat `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b c d : ennreal) (p : a ≤ b) (q : c ≤ d) : a + c ≤ b + d.
Proof. ennreal_solve. Qed.

Example sum_range_ennreal_two `{ua : Univalence} (a b : ennreal) : sum_range (fun n => match n with
                                                           | O => a | _ => b end) 2
                                                = (0 + a) + b
  := idpath.

(** An increasing sequence in [[0, ∞]] is monotone in the index. *)
Lemma increasing_add `{ua : Univalence}
    (u : nat -> ennreal) (inc : forall n, u n ≤ u (S n)) (k n : nat)
  : u n ≤ u (k + n)%nat.
Proof.
  induction k as [| k IH]; [exact (reflexivity _) | exact (transitivity IH (inc _))].
Qed.

Lemma sum_range_increasing `{lem : ExcludedMiddle} `{ua : Univalence} (u : nat -> ennreal) (n : nat)
  : sum_range u n ≤ sum_range u (S n).
Proof. exact (ennreal_le_plus_r _ _). Qed.

Lemma sum_range_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : nat -> ennreal) (h : forall n, u n ≤ v n) (n : nat)
  : sum_range u n ≤ sum_range v n.
Proof.
  induction n as [| n IH]; [exact (reflexivity _) |].
  exact (ennreal_plus_le_compat _ _ _ _ IH (h n)).
Qed.

(** Partial sums of a sequence that vanishes from [N] on are bounded
    by, and reach, the [N]-th. *)
Lemma is_sup_eventually_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : nat -> ennreal) (N : nat)
  (h : forall n, (N <= n)%nat -> u n = 0)
  : is_sup (sum_range u) (sum_range u N).
Proof.
  assert (stable : forall k, sum_range u (k + N)%nat = sum_range u N).
  { intro k. induction k as [| k IH]; [reflexivity |].
    refine (ap011 plus IH (h _ (leq_add_l N k)) @ _).
    exact (ennreal_plus_comm _ _ @ ennreal_plus_zero_l _). }
  split.
  - intro n. refine (transitivity (increasing_add _ (sum_range_increasing u) N n) _).
    exact (transport (fun k => sum_range u k ≤ _) (nat_add_comm n N)
             (transport (fun w => w ≤ _) (stable n)^ (reflexivity _))).
  - intros t ht. exact (ht N).
Qed.

(** Dropping a first term [0] keeps the supremum. *)
Lemma is_sup_shift (f g : nat -> ennreal) (s : ennreal) (h0 : f 0%nat = 0)
  (h : forall n, f (S n) = g n) (c : is_sup f s)
  : is_sup g s.
Proof.
  split.
  - intro n. exact (transport (fun w => w ≤ s) (h n) (fst c (S n))).
  - intros t ht. apply (snd c). intros [| n].
    + exact (transport (fun w => w ≤ t) h0^ (zero_le t)).
    + exact (transport (fun w => w ≤ t) (h n)^ (ht n)).
Qed.

Section Sums.

  (** * 2. Suprema of sums of increasing sequences *)

  Lemma sup_seq_plus_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (b c : ennreal) (h : forall n, u n + b ≤ c)
    : sup_seq u + b ≤ c.
  Proof.
    destruct c as [[z hz] | []]; [| apply le_infty].
    destruct b as [[y hy] | []].
    - pose proof (h 0%nat) as h0. destruct (u 0%nat) as [[x0 hx0] | []]; [| destruct h0].
      assert (hzy : 0 ≤ z - y) by (cbn in h0; linarith).
      refine (transitivity (ennreal_plus_le_compat_r _ (fin (z - y) hzy) _ _) _).
      + apply sup_seq_le. intro n. pose proof (h n) as hn.
        destruct (u n) as [[x hx] | []]; [cbn in *; linarith | destruct hn].
      + cbn. linarith.
    - pose proof (h 0%nat) as h0. destruct (u 0%nat) as [x | []]; destruct h0.
  Qed.

  Theorem sup_seq_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u v : nat -> ennreal) (incu : forall n, u n ≤ u (S n))
    (incv : forall n, v n ≤ v (S n))
    : sup_seq (fun n => u n + v n) = sup_seq u + sup_seq v.
  Proof.
    apply (antisymmetry (≤)).
    - apply sup_seq_le. intro n.
      exact (ennreal_plus_le_compat _ _ _ _ (le_sup_seq u n) (le_sup_seq v n)).
    - apply sup_seq_plus_le. intro n.
      refine (transport (fun w => w ≤ _) (ennreal_plus_comm _ _) _).
      apply sup_seq_plus_le. intro m.
      refine (transitivity _ (le_sup_seq _ (m + n)%nat)).
      refine (transport (fun w => w ≤ _) (ennreal_plus_comm (u n) (v m)) _).
      refine (ennreal_plus_le_compat _ _ _ _ (increasing_add u incu m n) _).
      exact (transport (fun k => v m ≤ v k) (nat_add_comm n m) (increasing_add v incv n m)).
  Qed.

  (** * 3. Countable sums *)

  Definition esum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) : ennreal := sup_seq (sum_range u).

  Lemma le_esum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (n : nat) : sum_range u n ≤ esum u.
  Proof. exact (le_sup_seq _ n). Qed.

  Lemma esum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (t : ennreal) (h : forall n, sum_range u n ≤ t)
    : esum u ≤ t.
  Proof. exact (sup_seq_le _ t h). Qed.

  Lemma esum_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u v : nat -> ennreal) (h : forall n, u n ≤ v n) : esum u ≤ esum v.
  Proof. exact (sup_seq_mono _ _ (sum_range_mono u v h)). Qed.

  Theorem esum_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u v : nat -> ennreal) : esum (fun n => u n + v n) = esum u + esum v.
  Proof.
    unfold esum.
    refine (ap sup_seq (path_forall _ _ (fold_range_op u v)) @ _).
    exact (sup_seq_plus _ _ (sum_range_increasing u) (sum_range_increasing v)).
  Qed.

  (** A sequence that vanishes from [N] on sums to its [N]-th partial sum. *)
  Theorem esum_eventually_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) (N : nat)
    (h : forall n, (N <= n)%nat -> u n = 0)
    : esum u = sum_range u N.
  Proof. exact (sup_seq_of_is_sup _ _ (is_sup_eventually_zero u N h)). Qed.

  Example esum_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} : esum (fun _ => 0) = 0.
  Proof. exact (esum_eventually_zero _ 0 (fun _ _ => idpath)). Qed.

  (** A sum is its first term plus the sum of the rest. *)
  Theorem esum_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (u : nat -> ennreal) : esum u = u 0%nat + esum (fun n => u (S n)).
  Proof.
    apply sup_seq_of_is_sup. split.
    - intros [| n]; [exact (zero_le _) |].
      refine (transport (fun w => w ≤ _) (fold_range_shift u n)^ _).
      exact (ennreal_plus_le_compat _ _ _ _ (reflexivity _) (le_esum _ n)).
    - intros t ht. refine (transport (fun w => w ≤ t) (ennreal_plus_comm _ _) _).
      apply sup_seq_plus_le. intro n.
      exact (transport (fun w => w ≤ t) (fold_range_shift u n @ ennreal_plus_comm _ _) (ht (S n))).
  Qed.

End Sums.

(** * 4. Real series *)

Definition of_real `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : ennreal
  := match Rle_lt_dec x 0 with
     | inl _ => 0
     | inr h => fin x (Rlt_le_incl _ _ h)
     end.

Lemma of_real_fin `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 ≤ x) : of_real x = fin x hx.
Proof.
  unfold of_real. destruct (Rle_lt_dec x 0) as [l | l]; apply path_fin.
  - exact (Rle_antisym _ _ hx l).
  - reflexivity.
Qed.

Lemma of_real_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (p : x ≤ y) : of_real x ≤ of_real y.
Proof.
  unfold of_real. destruct (Rle_lt_dec x 0) as [lx | lx]; [exact (zero_le _) |].
  destruct (Rle_lt_dec y 0) as [ly | ly]; [| exact p].
  apply Empty_rec. exact (Rlt_irrefl 0 (Rlt_le_trans _ _ _ lx (Rle_trans _ _ _ p ly))).
Qed.

Lemma of_real_ne_infty `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : of_real y <> infty.
Proof. unfold of_real. destruct (Rle_lt_dec y 0); exact (inl_ne_inr _ _). Qed.

Example of_real_neg `{lem : ExcludedMiddle} `{ua : Univalence} : of_real (- (1 : R)) = 0.
Proof.
  unfold of_real. destruct (Rle_lt_dec (- (1 : R)) 0) as [l | l]; [reflexivity |].
  apply Empty_rec. linarith.
Qed.

Lemma of_real_plus `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) : of_real (x + y) = of_real x + of_real y.
Proof.
  rewrite (of_real_fin x hx), (of_real_fin y hy).
  exact (of_real_fin _ (Rplus_le_0_compat _ _ hx hy)).
Qed.

Lemma sum_range_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (ha : forall n, 0 ≤ a n) (n : nat)
  : sum_range (fun k => of_real (a k)) n = of_real (sum_range a n).
Proof.
  induction n as [| n IH].
  - exact (of_real_fin 0 (Rle_refl 0))^.
  - refine (ap (fun w => w + _) IH @ _).
    exact (of_real_plus _ _ (sum_range_nonneg a n (fun i _ => ha i)) (ha n))^.
Qed.

(** The partial sums of a convergent series of non-negative reals have
    its limit as supremum. *)
Theorem is_sup_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (ha : forall n, 0 ≤ a n) (l : R)
  (c : Un_cv (sum_f_R0 a) l)
  : is_sup (sum_range (fun n => of_real (a n))) (of_real l).
Proof.
  pose proof (sum_range_of_real a ha) as part.
  assert (grow : forall N k, sum_f_R0 a N ≤ sum_f_R0 a (k + N)%nat).
  { intros N k. induction k as [| k IH]; [exact (Rle_refl _) |].
    refine (Rle_trans _ _ _ IH (transport (fun w => _ ≤ w) (tech5 a (k + N))^ _)).
    pose proof (ha (S (k + N))). linarith. }
  assert (below : forall N, sum_f_R0 a N ≤ l).
  { intro N. refine (Un_cv_ge_const _ l _ (Un_cv_shift _ l N c) _).
    intro k. exact (grow N k). }
  assert (hl : 0 ≤ l) by exact (Rle_trans _ _ _ (cond_pos_sum a 0 ha) (below 0%nat)).
  rewrite (of_real_fin l hl). split.
  - intros [| n]; rewrite part.
    + rewrite (of_real_fin 0 (Rle_refl 0)). exact hl.
    + rewrite (of_real_fin _ (cond_pos_sum a n ha)). exact (below n).
  - intros [[y hy] | []] ht; [| exact tt].
    refine (Un_cv_le_const _ l y c (fun n => _)).
    pose proof (ht (S n)) as hn. rewrite part, (of_real_fin _ (cond_pos_sum a n ha)) in hn.
    exact hn.
Qed.

Corollary esum_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (a : nat -> R) (ha : forall n, 0 ≤ a n)
  (l : R) (c : Un_cv (sum_f_R0 a) l)
  : esum (fun n => of_real (a n)) = of_real l.
Proof. exact (sup_seq_of_is_sup _ _ (is_sup_of_real a ha l c)). Qed.
