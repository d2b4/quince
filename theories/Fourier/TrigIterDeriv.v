(** The derivatives of every order of the trigonometric functions of
    [Fourier/TrigFunctions]. [trig_iter_deriv n k] is the [k]-th derivative of [trig n]:
    [trig n] at [k = 0], [trig_deriv n] at [k = 1], and [−ν² ·] the function two orders
    lower after that, [ν = trig_freq n], since [(trig n)'' = −ν² trig n]. Each is the
    derivative of the one before, continuous and [2π]-periodic, and bounded by
    [(1 + ν^{2k})/√π].

    Written here, over [Fourier/TrigDerivative], for the smoothing property of the heat
    equation of section 28. The bound is the cost of differentiating a Fourier series
    [k] times, as in J. Lebl, Basic Analysis II (version 6.3, 2026), p. 196: the proof
    of Proposition 11.8.5 differentiates [c_n e^{inx}] to [in c_n e^{inx}], and the
    paragraph after it iterates this for [k] derivatives.

    Contents:
    1. The derivatives
    2. Differentiability, continuity, periodicity
    3. The bound

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import TrigDerivative.
From Quince.Fourier Require Import Periodic.

Local Open Scope hierarchy_scope.

(** * 1. The derivatives *)

(** The [k]-th derivative of [trig n]. *)
Fixpoint trig_iter_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n k : nat) (x : R) : R
  := match k with
     | O => trig n x
     | S O => trig_deriv n x
     | S (S k) => - pow (INR (trig_freq n)) 2 * trig_iter_deriv n k x
     end.

(** The constant function [trig 0] has every derivative of positive order zero. *)
Example trig_iter_deriv_freq_zero `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : trig_iter_deriv 0 2 x = 0.
Proof. cbn. cring_paths. Qed.

(** * 2. Differentiability, continuity, periodicity *)

Lemma derivable_pt_lim_trig_iter_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (n k : nat) (x : R)
  : derivable_pt_lim (trig_iter_deriv n k) x (trig_iter_deriv n k.+1 x).
Proof.
  revert x.
  enough (h : forall k, (forall x, derivable_pt_lim (trig_iter_deriv n k) x
                                     (trig_iter_deriv n k.+1 x))
                        * (forall x, derivable_pt_lim (trig_iter_deriv n k.+1) x
                                       (trig_iter_deriv n k.+2 x))) by exact (fst (h k)).
  intros j. induction j as [| j IH].
  - exact (derivable_pt_lim_trig n, trig_second_deriv n).
  - refine (snd IH, _). intros x.
    exact (derivable_pt_lim_scal _ (trig_iter_deriv n j) x _ (fst IH x)).
Qed.

Lemma continuity_pt_trig_iter_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (n k : nat) (x : R)
  : continuity_pt (trig_iter_deriv n k) x.
Proof. exact (derivable_continuous_pt _ _ _ (derivable_pt_lim_trig_iter_deriv n k x)). Qed.

Lemma periodic_trig_iter_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n k : nat)
  : periodic (trig_iter_deriv n k).
Proof.
  enough (h : forall k, periodic (trig_iter_deriv n k) * periodic (trig_iter_deriv n k.+1))
    by exact (fst (h k)).
  intros j. induction j as [| j IH].
  - exact (periodic_trig n, periodic_trig_deriv n).
  - refine (snd IH, _). intros x. cbn. exact (ap _ (fst IH x)).
Qed.

(** * 3. The bound *)

(** For [s = ν²], [s (1 + s^k) ≤ 1 + s^{k+2}]: [ν] is [0] or at least [1]. *)
Lemma trig_freq_sq_step `{lem : ExcludedMiddle} `{ua : Univalence} (n k : nat)
  : pow (INR (trig_freq n)) 2 * (1 + pow (pow (INR (trig_freq n)) 2) k)
    ≤ 1 + pow (pow (INR (trig_freq n)) 2) k.+2.
Proof.
  destruct (trig_freq n) as [| m].
  - assert (z : pow (INR 0) 2 = 0) by (cbn; cring_paths). rewrite z.
    assert (z2 : pow 0 k.+2 = 0) by (cbn; cring_paths). rewrite z2.
    assert (e : 0 * (1 + pow 0 k) = 0) by cring_paths. rewrite e. linarith.
  - set (s := pow (INR m.+1) 2).
    assert (h1 : 1 ≤ INR m.+1) by (pose proof (INR_nonneg m); cbn [INR]; linarith).
    assert (hs : 1 ≤ s) by exact (pow_R1_Rle _ 2 h1).
    pose proof (pow_R1_Rle s k.+1 hs) as hp.
    assert (q : 0 ≤ (s - 1) * (pow s k.+1 - 1)) by (apply Rmult_le_pos; linarith).
    assert (e : 1 + pow s k.+2 - s * (1 + pow s k) = (s - 1) * (pow s k.+1 - 1)).
    { rewrite !pow_S. cring_paths. }
    linarith.
Qed.

Lemma trig_iter_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence} (n k : nat) (x : R)
  : Rabs (trig_iter_deriv n k x)
    ≤ (1 + pow (pow (INR (trig_freq n)) 2) k) * / sqrt pi.
Proof.
  assert (hp : 0 ≤ / sqrt pi) by exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)).
  set (s := pow (INR (trig_freq n)) 2). assert (hs : 0 ≤ s) by (unfold s; positivity).
  revert x.
  enough (h : forall k,
             (forall x, Rabs (trig_iter_deriv n k x) ≤ (1 + pow s k) * / sqrt pi)
             * (forall x, Rabs (trig_iter_deriv n k.+1 x) ≤ (1 + pow s k.+1) * / sqrt pi))
    by exact (fst (h k)).
  intros j. induction j as [| j IH].
  - split; intros x.
    + pose proof (trig_bound n x). cbn [pow trig_iter_deriv].
      assert (0 ≤ 1 * / sqrt pi) by positivity.
      assert (e : (1 + 1) * / sqrt pi = / sqrt pi + 1 * / sqrt pi) by cring_paths.
      rewrite e. linarith.
    + refine (Rle_trans _ _ _ (trig_deriv_bound n x) (Rmult_le_compat_r _ _ _ hp _)).
      set (v := INR (trig_freq n)) in *.
      assert (h0 : 0 ≤ (v - 1) * (v - 1)) by exact (Rle_0_sqr _).
      assert (e : 1 + pow s 1 - v = (v - 1) * (v - 1) + v)
        by (unfold s; rewrite pow_1, pow_two; cring_paths).
      assert (0 ≤ v) by (unfold v; exact (INR_nonneg _)).
      linarith.
  - refine (snd IH, _). intros x. cbn [trig_iter_deriv].
    rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ hs).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hs (fst IH x)) _).
    pose proof (trig_freq_sq_step n j) as st. fold s in st.
    assert (e : s * ((1 + pow s j) * / sqrt pi) = s * (1 + pow s j) * / sqrt pi)
      by cring_paths.
    rewrite e. exact (Rmult_le_compat_r _ _ _ hp st).
Qed.
