(** Riemann sums on equal pieces for a map [f : R -> V] into a complex
    normed space: [Σ_{i < n} h f (a + i h)] ([vec_riemann_sum]). They
    split at any index ([vec_riemann_sum_add]); their norm is at most
    [n h M] when [‖f‖ ≤ M] on the pieces ([vec_riemann_sum_bound]); and
    cutting each of [n] pieces of length [m k] into [m] pieces of
    length [k] moves the sum by at most [n m k e] when [f] varies by at
    most [e] across a piece ([vec_riemann_sum_refine]).

    Written here, following Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.12, p. 49 (rendered), read for
    this file. Shapiro's sum [S(f, P) = Σ_j (x_j − x_{j−1}) f(x_j)] is
    over any partition and takes right endpoints; here the pieces are
    equal and the sum takes left endpoints. The refinement bound is a
    step Shapiro does not write out.

    Contents:
    1. Riemann sums
    2. Bounds in a normed space

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.

Local Open Scope hierarchy_scope.

Section BanachRiemann.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar C V}.

  (** * 1. Riemann sums *)

  (** [Σ_{i < n} h f (a + i h)]. *)
  Fixpoint vec_riemann_sum (f : R -> V) (a h : R) (n : nat) : V
    := match n with
       | O => 0
       | S n => scalar (C_of_R h) (f a) + vec_riemann_sum f (a + h) h n
       end.

  Lemma vec_riemann_sum_add `{ua : Univalence} `{!IsLeftModule C V}
    (f : R -> V) (a h : R) (p q : nat)
    : vec_riemann_sum f a h (p + q)%nat
      = vec_riemann_sum f a h p + vec_riemann_sum f (a + INR p * h) h q.
  Proof.
    revert a. induction p as [| p IH]; intro a.
    - change (INR 0) with (0 : R). cbn.
      assert (e : a + 0 * h = a) by cring_paths.
      rewrite e. exact (monoid_unit_l (op := plus) _)^.
    - change (S p + q)%nat with (S (p + q)%nat). cbn [vec_riemann_sum]. rewrite IH.
      assert (e : a + h + INR p * h = a + INR (S p) * h)
        by (change (INR (S p)) with (1 + INR p); cring_paths).
      rewrite e. exact (sg_assoc (op := plus) _ _ _).
  Qed.

  (** One piece of length [h] gives [h f(a)]. *)
  Example vec_riemann_sum_one (f : R -> V) (a h : R)
    : vec_riemann_sum f a h 1 = scalar (C_of_R h) (f a) + 0
    := idpath.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** A constant [c] sums to [(n h) c]. *)
  Lemma vec_riemann_sum_const `{!IsLeftModule C V}
    (c : V) (a h : R) (n : nat)
    : vec_riemann_sum (fun _ => c) a h n = scalar (C_of_R (INR n * h)) c.
  Proof.
    revert a. induction n as [| n IH]; intro a.
    - change (INR 0) with (0 : R). cbn [vec_riemann_sum].
      assert (e0 : (0 : R) * h = 0) by cring_paths.
      rewrite e0. exact (scalar_zero_l c)^.
    - change (INR (S n)) with (1 + INR n). cbn [vec_riemann_sum]. rewrite IH.
      assert (e1 : (1 + INR n) * h = h + INR n * h) by cring_paths.
      rewrite e1, C_of_R_plus, scalar_plus_l. reflexivity.
  Qed.

  (** * 2. Bounds in a normed space *)

  Context (nrm : V -> R) `{!IsNormedModule V Cmod nrm}.

  (** [‖Σ_{i < n} h f (t + i h)‖ ≤ n h M] when [‖f‖ ≤ M] on the pieces. *)
  Lemma vec_riemann_sum_bound (f : R -> V) (h M : R) (hh : 0 ≤ h) (n : nat) (t : R)
    (hf : forall s, t ≤ s -> s + h ≤ t + INR n * h -> nrm (f s) ≤ M)
    : nrm (vec_riemann_sum f t h n) ≤ INR n * h * M.
  Proof.
    revert t hf. induction n as [| n IH]; intros t hf.
    - change (INR 0) with (0 : R). cbn [vec_riemann_sum]. rewrite (normed_norm_zero Cmod nrm).
      right. cring_paths.
    - change (INR (S n)) with (1 + INR n) in *. cbn [vec_riemann_sum].
      refine (Rle_trans _ _ _ (normed_triangle (abs := Cmod) _ _) _).
      rewrite (normed_scalar (abs := Cmod)), Cmod_C_of_R, (Rabs_pos_eq _ hh).
      pose proof (INR_nonneg n) as hn. pose proof (Rmult_le_pos _ _ hn hh) as hnh.
      assert (a1 : nrm (f t) ≤ M) by (apply hf; [exact (Rle_refl _) | linarith]).
      assert (a2 := IH (t + h) (fun s k1 k2 => hf s ltac:(linarith) ltac:(linarith))).
      pose proof (Rmult_le_compat_l _ _ _ hh a1). linarith.
  Qed.

  (** One piece of length [m h] against its [m] parts: within [m h e]
      of [(m h) c] when [f] is within [e] of [c] on the parts. *)
  Lemma vec_riemann_sum_piece (f : R -> V) (c : V) (h e : R) (hh : 0 ≤ h) (m : nat) (t : R)
    (hf : forall s, t ≤ s -> s + h ≤ t + INR m * h -> nrm (c - f s) ≤ e)
    : nrm (scalar (C_of_R (INR m * h)) c - vec_riemann_sum f t h m) ≤ INR m * h * e.
  Proof.
    revert t hf. induction m as [| m IH]; intros t hf.
    - change (INR 0) with (0 : R). cbn [vec_riemann_sum].
      assert (z : forall x : V, x - 0 = x).
      { intro x.
        exact (ap (plus x) (group_inv_unit (A := V) (op := plus) (unit := 0) (inv := neg))
               @ monoid_unit_r (op := plus) x). }
      rewrite z, (normed_scalar (abs := Cmod)), Cmod_C_of_R.
      assert (e0 : (0 : R) * h = 0) by cring_paths.
      rewrite e0, Rabs_R0. right. cring_paths.
    - change (INR (S m)) with (1 + INR m) in *. cbn [vec_riemann_sum].
      assert (e1 : (1 + INR m) * h = h + INR m * h) by cring_paths.
      rewrite e1, C_of_R_plus, scalar_plus_l, (abgroup_minus_interchange (op := plus)).
      refine (Rle_trans _ _ _ (normed_triangle (abs := Cmod) _ _) _).
      rewrite <- scalar_neg_r, <- scalar_plus_r, (normed_scalar (abs := Cmod)), Cmod_C_of_R,
        (Rabs_pos_eq _ hh).
      pose proof (INR_nonneg m) as hm. pose proof (Rmult_le_pos _ _ hm hh) as hmh.
      assert (a1 : nrm (c - f t) ≤ e) by (apply hf; [exact (Rle_refl _) | linarith]).
      assert (a2 := IH (t + h) (fun s k1 k2 => hf s ltac:(linarith) ltac:(linarith))).
      pose proof (Rmult_le_compat_l _ _ _ hh a1). linarith.
  Qed.

  (** Cutting each of [n] pieces of length [m k] into [m] moves the sum
      by at most [n m k e] when [f] varies by at most [e] within a
      piece. *)
  Theorem vec_riemann_sum_refine (f : R -> V) (k e : R) (hk : 0 ≤ k) (m n : nat) (a : R)
    (hf : forall t s, a ≤ t -> t ≤ s -> s ≤ t + INR m * k
          -> t + INR m * k ≤ a + INR n * (INR m * k) -> nrm (f t - f s) ≤ e)
    : nrm (vec_riemann_sum f a (INR m * k) n - vec_riemann_sum f a k (n * m)%nat)
      ≤ INR n * (INR m * k) * e.
  Proof.
    revert a hf. induction n as [| n IH]; intros a hf.
    - change (INR 0) with (0 : R). change ((0 * m)%nat) with 0%nat. cbn [vec_riemann_sum].
      rewrite (group_inv_r (A := V) (op := plus) (unit := 0) (inv := neg)),
        (normed_norm_zero Cmod nrm).
      right. cring_paths.
    - change (S n * m)%nat with (m + n * m)%nat. cbn [vec_riemann_sum].
      rewrite vec_riemann_sum_add, (abgroup_minus_interchange (op := plus)).
      refine (Rle_trans _ _ _ (normed_triangle (abs := Cmod) _ _) _).
      change (INR (S n)) with (1 + INR n) in *.
      pose proof (INR_nonneg m) as hm. pose proof (INR_nonneg n) as hn.
      pose proof (Rmult_le_pos _ _ hm hk) as hmk. pose proof (Rmult_le_pos _ _ hn hmk).
      assert (a1 := vec_riemann_sum_piece f (f a) k e hk m a
        (fun s k1 k2 => hf a s (Rle_refl _) k1 ltac:(linarith) ltac:(linarith))).
      assert (a2 := IH (a + INR m * k)
        (fun t s k1 k2 k3 k4 => hf t s ltac:(linarith) k2 k3 ltac:(linarith))).
      linarith.
  Qed.

End BanachRiemann.
