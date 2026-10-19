(** Scaling suprema in the extended non-negative reals. Multiplication
    by a finite [c] commutes with suprema of sequences: for [c = 0] both
    sides vanish, and for [c > 0] a bound [t] on [c u n] gives the bound
    [t / c] on [u n]. A value [a] whose products with the fractions
    [m / (m + 1)] all stay below [s] is itself below [s], since
    [a - m / (m + 1) a = a / (m + 1)] tends to [0] for finite [a] and
    the products are [∞] for [a = ∞].

    Original; Folland, *Real Analysis*, section 0.5 (arithmetic in the
    extended reals), for the statements.

    Contents:
    1. Scaling suprema
    2. Fractions below one

    Layer: Measure.
    Dependencies: ExtendedReal, ExtendedSup, RealGrid; Numbers Linarith;
    Reals Axioms, Ring, Order, Inequalities, Archimedean; Hierarchy
    Operations, Notations, Orders, OrderedRing; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedReal ExtendedSup RealGrid.

Local Open Scope hierarchy_scope.

(** * 1. Scaling suprema *)

Lemma ennreal_mult_le_compat_l (a b c : ennreal) (p : b ≤ c) : a * b ≤ a * c.
Proof. rewrite !(ennreal_mult_comm a). exact (ennreal_mult_le_compat_r _ _ _ p). Qed.

Section Scaling.

  Context `{Funext} `{ExcludedMiddle}.

  Lemma sup_seq_const (a : ennreal) : sup_seq (fun _ => a) = a.
  Proof. exact (sup_seq_of_is_sup _ a (fun _ => reflexivity _, fun t h => h 0%nat)). Qed.

  Lemma Rinv_mult_cancel (c y : R) (pc : 0 < c) : c * y * / c = y.
  Proof.
    pose proof (Rinv_l c (fun e => Rlt_irrefl 0 (transport (fun w => 0 < w) e pc))) as e.
    refine (_ @ ap (fun t => y * t) e @ _); ring_paths.
  Qed.

  Lemma sup_seq_mult_l (c : nonneg_real) (u : nat -> ennreal)
    : sup_seq (fun n => inl c * u n) = inl c * sup_seq u.
  Proof.
    apply sup_seq_of_is_sup. split.
    - intros n. exact (ennreal_mult_le_compat_l _ _ _ (le_sup_seq u n)).
    - intros t ht. destruct c as [c hc]. destruct (Rle_lt_dec c 0) as [c0 | cp].
      + assert (e : fin c hc = 0) by exact (path_fin _ _ _ _ (Rle_antisym _ _ c0 hc)).
        change (fin c hc * sup_seq u ≤ t). rewrite e, ennreal_mult_zero_l. exact (zero_le _).
      + destruct t as [t | []]; [| exact (le_infty _)].
        pose (q := (t.1 * / c; Rmult_le_pos _ _ t.2 (Rlt_le_incl _ _ (Rinv_pos _ cp)))
                   : nonneg_real).
        assert (b : forall n, u n ≤ inl q).
        { intros n. pose proof (ht n) as h. destruct (u n) as [y | []].
          - change (c * y.1 ≤ t.1) in h. change (y.1 ≤ t.1 * / c).
            rewrite <- (Rinv_mult_cancel c y.1 cp).
            exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ cp)) h).
          - change (scale_infty (c; hc) ≤ inl t) in h. unfold scale_infty in h. cbn in h.
            destruct (Rle_lt_dec c 0) as [l | l]; [exact (Rlt_not_le _ _ cp l) | exact h]. }
        pose proof (sup_seq_le u _ b) as s.
        destruct (sup_seq u) as [z | []]; [| destruct s].
        change (z.1 ≤ t.1 * / c) in s. change (c * z.1 ≤ t.1).
        rewrite <- (Rinv_mult_cancel c t.1 cp).
        assert (e : c * t.1 * / c = c * (t.1 * / c)) by ring_paths. rewrite e.
        exact (Rmult_le_compat_l _ _ _ hc s).
  Qed.

  (** * 2. Fractions below one *)

  (** The fractions [m / (m + 1)], below [1] and tending to it. *)
  Definition frac (m : nat) : nonneg_real
    := (INR m * / INR (S m);
        Rmult_le_pos _ _ (INR_nonneg m) (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m)))).

  Example frac_at (m : nat) : (frac m).1 = INR m * / INR (S m) := idpath.

  Lemma frac_eq (m : nat) : (frac m).1 = 1 - / INR (S m).
  Proof.
    pose proof (Rinv_INR_S_mult m) as e.
    change ((frac m).1) with (INR m * / INR (S m)).
    pose (w := / INR (S m)). change (INR m * w = 1 - w). change (INR (S m) * w = 1) in e.
    change (INR (S m)) with (1 + INR m) in e.
    assert (d : (1 + INR m) * w = w + INR m * w) by ring_paths.
    rewrite d in e. pose (p := INR m * w). change (w + p = 1) in e. change (p = 1 - w).
    rewrite <- e. ring_paths.
  Qed.

  (** What [frac m] times [a] stays below, [a] does. *)
  Lemma le_of_frac (a s : ennreal) (h : forall m, inl (frac m) * a ≤ s) : a ≤ s.
  Proof.
    destruct s as [s | []]; [| exact (le_infty _)].
    destruct a as [i | []].
    - change (i.1 ≤ s.1). destruct (Rle_lt_dec i.1 s.1) as [l | l]; [exact l |].
      apply Empty_rec.
      assert (pi : 0 < i.1) by exact (Rle_lt_trans _ _ _ s.2 l).
      assert (pe : 0 < (i.1 - s.1) * / i.1).
      { refine (Rmult_lt_0_compat _ _ _ (Rinv_pos _ pi)). linarith. }
      pose proof (archimedes_inv _ pe) as an. strip_truncations. destruct an as [m hm].
      pose proof (h m) as hs. change ((frac m).1 * i.1 ≤ s.1) in hs. rewrite frac_eq in hs.
      pose proof (Rmult_lt_compat_r _ _ _ pi hm) as w.
      assert (e : (i.1 - s.1) * / i.1 * i.1 = i.1 - s.1).
      { refine (_ @ Rinv_mult_cancel i.1 (i.1 - s.1) pi). ring_paths. }
      rewrite e in w.
      assert (d : (1 - / INR (S m)) * i.1 = i.1 - / INR (S m) * i.1) by ring_paths.
      rewrite d in hs. clear e d pe hm h.
      generalize dependent (/ INR m.+1 * i.1). intros p w hs. linarith.
    - pose proof (h 1%nat) as hs. change (scale_infty (frac 1) ≤ inl s) in hs.
      unfold scale_infty in hs.
      destruct (Rle_lt_dec (frac 1).1 0) as [l | l]; [| exact hs].
      elim (Rlt_not_le _ _ (Rmult_lt_0_compat _ _ (INR_S_pos 0) (Rinv_pos _ (INR_S_pos 1))) l).
  Qed.

End Scaling.
