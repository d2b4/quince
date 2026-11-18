(** Left Riemann sums on equal pieces, [Σ_{i < n} h f (a + i h)]
    ([riemann_sum]), as Darboux sums: if [f] rises by at most [e] across
    each piece of length [h], the Riemann sum plus [n h e] is an upper
    sum ([riemann_upper]), and if it falls by at most [e], the Riemann
    sum less [n h e] is a lower sum ([riemann_lower]). So a Riemann sum is
    within [n h e] of every number between the lower and upper sums, the
    integral among them, without the integral having to exist. Used by
    Statistics/TruncationBound to exchange an integral with an
    expectation.

    Original; the argument is that of [equal_pieces] in
    Analysis/IntegralContinuous, with the Riemann sum kept.

    Contents:
    1. Riemann sums
    2. Upper and lower sums
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import DarbouxSums.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Riemann sums *)

(** [Σ_{i < n} h f (a + i h)]. *)
Fixpoint riemann_sum (f : R -> R) (a h : R) (n : nat) : R
  := match n with
     | O => 0
     | S n => h * f a + riemann_sum f (a + h) h n
     end.

Lemma riemann_sum_S (f : R -> R) (a h : R) (n : nat)
  : riemann_sum f a h (S n) = h * f a + riemann_sum f (a + h) h n.
Proof. reflexivity. Qed.

Lemma riemann_sum_nonneg (f : R -> R) (a h : R) (hh : 0 ≤ h) (hf : forall t, 0 ≤ f t)
  : forall n, 0 ≤ riemann_sum f a h n.
Proof.
  intro n. revert a. induction n as [| n IH]; intro a.
  - exact (Rle_refl 0).
  - rewrite riemann_sum_S. pose proof (Rmult_le_pos _ _ hh (hf a)). pose proof (IH (a + h)).
    linarith.
Qed.

Lemma riemann_sum_one_minus (g : R -> R) (a h : R) (n : nat)
  : riemann_sum (fun t => 1 - g t) a h n = INR n * h - riemann_sum g a h n.
Proof.
  revert a. induction n as [| n IH]; intro a.
  - change (INR 0) with (0 : R). cbn. cring_paths.
  - rewrite !riemann_sum_S, IH. change (INR (S n)) with (1 + INR n). cring_paths.
Qed.

(** * 2. Upper and lower sums *)

(** If [f] rises by at most [e] across a piece, the Riemann sum plus
    [n h e] is an upper sum. *)
Lemma riemann_upper (f : R -> R) (e h hi : R) (hh : 0 ≤ h)
  (hf : forall y z, z ≤ y -> y ≤ z + h -> z + h ≤ hi -> f y ≤ f z + e)
  : forall (n : nat) (a b : R), b = a + INR n * h -> b ≤ hi
    -> upper_sum f a b (riemann_sum f a h n + INR n * h * e).
Proof.
  intro n. induction n as [| n IH]; intros a b p bh.
  - assert (q : b = a) by (rewrite p; change (INR 0) with (0 : R); cring_paths).
    destruct q^. refine (upper_sum_eq f a a 0 _ _ (upper_nil a)).
    change (INR 0) with (0 : R). cbn. cring_paths.
  - change (INR (S n)) with (1 + INR n) in p.
    assert (ha : a ≤ a + h) by exact (Rle_plus_nonneg _ _ hh).
    assert (hb : a + h ≤ b).
    { refine (Rle_rewrite_r p^ (Rle_rewrite_r (y := a + h + INR n * h) _ _)); [cring_paths |].
      exact (Rle_plus_nonneg _ _ (Rmult_le_pos _ _ (INR_nonneg n) hh)). }
    refine (upper_sum_eq f a b _ _ _
              (upper_cons a (a + h) b (f a + e) _ ha
                 (fun y h1 h2 => hf y a h1 h2 (Rle_trans _ _ _ hb bh))
                 (IH (a + h) b ltac:(rewrite p; cring_paths) bh))).
    rewrite riemann_sum_S. change (INR (S n)) with (1 + INR n). cring_paths.
Qed.

(** If [f] falls by at most [e] across a piece, the Riemann sum less
    [n h e] is a lower sum. *)
Lemma riemann_lower (f : R -> R) (e h hi : R) (hh : 0 ≤ h)
  (hf : forall y z, z ≤ y -> y ≤ z + h -> z + h ≤ hi -> f z - e ≤ f y)
  : forall (n : nat) (a b : R), b = a + INR n * h -> b ≤ hi
    -> lower_sum f a b (riemann_sum f a h n - INR n * h * e).
Proof.
  intro n. induction n as [| n IH]; intros a b p bh.
  - assert (q : b = a) by (rewrite p; change (INR 0) with (0 : R); cring_paths).
    destruct q^. refine (lower_sum_eq f a a 0 _ _ (lower_nil a)).
    change (INR 0) with (0 : R). cbn. cring_paths.
  - change (INR (S n)) with (1 + INR n) in p.
    assert (ha : a ≤ a + h) by exact (Rle_plus_nonneg _ _ hh).
    assert (hb : a + h ≤ b).
    { refine (Rle_rewrite_r p^ (Rle_rewrite_r (y := a + h + INR n * h) _ _)); [cring_paths |].
      exact (Rle_plus_nonneg _ _ (Rmult_le_pos _ _ (INR_nonneg n) hh)). }
    refine (lower_sum_eq f a b _ _ _
              (lower_cons a (a + h) b (f a - e) _ ha
                 (fun y h1 h2 => hf y a h1 h2 (Rle_trans _ _ _ hb bh))
                 (IH (a + h) b ltac:(rewrite p; cring_paths) bh))).
    rewrite riemann_sum_S. change (INR (S n)) with (1 + INR n). cring_paths.
Qed.

(** * 3. Examples *)

(** [0 · 1 + 1 · 1 = 1]: the left sum of [t] on two unit pieces from [0]. *)
Example riemann_sum_id : riemann_sum (fun t => t) 0 1 2 = 1.
Proof. cbn. cring_paths. Qed.

End Classical.
