(** The series of [(1 − w a)⁻¹] near [0], read through a bounded
    functional, and the bound of its norm on a circle. For [|w| ‖a‖ < 1],
    [φ ((1 − w a)⁻¹) = Σ φ(aⁿ) wⁿ] ([disc_inverse_series]): the partial
    sums [s] of [Σ (w a)ⁿ] satisfy [(1 − w a) s = 1 − (w a)ᴺ⁺¹]
    ([partial_inverse]), so the remainder is [(1 − w a)⁻¹ (w a)ᴺ⁺¹], of
    norm at most [‖(1 − w a)⁻¹‖ (|w| ‖a‖)ᴺ⁺¹]. The norm
    [w ↦ ‖(1 − w a)⁻¹‖] is continuous where [1 − w a] is invertible
    ([disc_inverse_norm_continuous]), so it is bounded on a circle along
    which [1 − w a] stays invertible ([disc_inverse_circle_bound]).

    Original. This is the expansion of the resolvent,
    [φ(z) = −Σ z⁻ⁿ⁻¹ aⁿ] for [|z| > ‖a‖] in Shapiro's notation, in the
    proof of Lemma 6.25 of Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), p. 54 (rendered), read for this file, in the
    variable [w = 1/z] and through a functional; Shapiro sums the series
    in the algebra, here only scalar series are summed. The bound on the
    circle is the one Shapiro marks "bounded" under the supremum on
    p. 54, which he does not prove; here it comes from the continuity of
    the norm.

    Contents:
    1. Partial sums
    2. The series near [0]
    3. Continuity of the norm, and a bound on a circle

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Power.
From Quince.Hierarchy Require Import RangeSum.
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Analysis Require Import ComplexSeries.
From Quince.Analysis Require Import ComplexPowerSeries.
From Quince.Analysis Require Import Pi.
From Quince.Complex Require Import CLimit.
From Quince.Complex Require Import CCircle.
From Quince.Complex Require Import CAnalytic.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import Resolvent.
From Quince.Functional Require Import SpectrumPow.
From Quince.Functional Require Import DiscInverse.

Local Open Scope hierarchy_scope.

Section DiscInverseSeries.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  Context (a : A).

  Local Notation G := (disc_inverse nrm a).

  (** * 1. Partial sums *)

  (** [(w x)ⁿ = wⁿ xⁿ]. *)
  Lemma npow_scalar (w : C) (x : A) (n : nat) : npow (scalar w x) n = scalar (npow w n) (npow x n).
  Proof.
    induction n as [| n IH].
    - rewrite !npow_zero. exact (scalar_one _)^.
    - rewrite !npow_succ, IH, <- (algebra_scalar_mult_l (R := C)),
        <- (algebra_scalar_mult_r (R := C)), scalar_mult.
      reflexivity.
  Qed.

  (** [‖xⁿ‖ ≤ ‖x‖ⁿ]. *)
  Lemma balg_npow_le (x : A) (n : nat) : nrm (npow x n) ≤ pow (nrm x) n.
  Proof.
    induction n as [| n IH].
    - rewrite npow_zero, pow_0, (balg_norm_one Cmod nrm). exact (Rle_refl _).
    - rewrite npow_succ, pow_S. refine (Rle_trans _ _ _ (balg_submult Cmod nrm _ _) _).
      exact (Rmult_le_compat_l _ _ _ (normed_nonneg (abs := Cmod) x) IH).
  Qed.

  Section Functional.

    Context (phi : A -> C) `{!IsModuleHom (R := C) phi}
      (hphi : forall x, Cmod (phi x) ≤ nrm x).

    Local Notation b := (fun n => phi (npow a n)).

    Lemma partial_inverse (w : C) (N : nat)
      : {s : A & prod (phi s = Csum (C_ps_term b w) N)
                      ((1 - scalar w a) * s = 1 - npow (scalar w a) (S N))}.
    Proof.
      induction N as [| N [s [p q]]].
      - exists 1. split.
        + unfold Csum, C_ps_term. rewrite sum_range_succ. change (sum_range ?f 0) with (0 : C).
          rewrite !npow_zero. cring_paths.
        + rewrite (monoid_unit_r (op := mult)), npow_succ, npow_zero, (monoid_unit_r (op := mult)).
          reflexivity.
      - exists (s + npow (scalar w a) (S N)). split.
        + rewrite (modulehom_plus phi), p, npow_scalar, (modulehom_scalar phi).
          unfold Csum. rewrite (sum_range_succ _ (S N)). unfold C_ps_term at 3.
          change (scalar (npow w (S N)) ?x) with (npow w (S N) * x). cring_paths.
        + rewrite ring_distr_l, q, (balg_mult_minus_r Cmod nrm), (monoid_unit_l (op := mult)),
            <- (npow_succ (scalar w a) (S N)).
          exact (minus_plus_minus nrm _ _ _).
    Qed.

    (** * 2. The series near [0] *)

    (** [φ ((1 − w a)⁻¹) = Σ φ(aⁿ) wⁿ] for [|w| ‖a‖ < 1]. *)
    Theorem disc_inverse_series (w : C) (hw : Cmod w * nrm a < 1)
      : C_infinite_sum (C_ps_term b (w - 0)) (phi (G w)).
    Proof.
      assert (e0 : w - 0 = w) by cring_paths. rewrite e0.
      assert (hi : balg_invertible (1 - scalar w a)).
      { apply (neumann_invertible Cmod nrm).
        rewrite (one_minus_one_minus Cmod nrm), (normed_scalar (abs := Cmod)). exact hw. }
      destruct (disc_inverse_spec nrm a w hi) as [l r].
      refine (C_infinite_sum_of_bound _ _ (nrm (G w)) (Cmod w * nrm a)
                (normed_nonneg (abs := Cmod) _)
                (Rmult_le_pos _ _ (Cmod_nonneg w) (normed_nonneg (abs := Cmod) a)) hw _).
      intros n. destruct (partial_inverse w n) as [s [p q]]. rewrite <- p, <- (modulehom_minus phi).
      assert (e : G w - s = G w * npow (scalar w a) (S n)).
      { assert (es : s = G w * (1 - npow (scalar w a) (S n))).
        { rewrite <- q, (sg_assoc (op := mult)), r, (monoid_unit_l (op := mult)). reflexivity. }
        rewrite es, (balg_mult_minus_l Cmod nrm), (monoid_unit_r (op := mult)).
        exact (balg_minus_minus nrm _ _). }
      rewrite e. refine (Rle_trans _ _ _ (hphi _) _).
      refine (Rle_trans _ _ _ (balg_submult Cmod nrm _ _) _).
      refine (Rmult_le_compat_l _ _ _ (normed_nonneg (abs := Cmod) _) _).
      refine (Rle_trans _ _ _ (balg_npow_le _ _) _).
      rewrite (normed_scalar (abs := Cmod)). exact (Rle_refl _).
    Qed.

  End Functional.

  (** * 3. Continuity of the norm, and a bound on a circle *)

  Lemma disc_inverse_norm_continuous (v : C) (hv : balg_invertible (1 - scalar v a))
    : C_continuous_at (fun w => C_of_R (nrm (G w))) v.
  Proof.
    intros eps he.
    set (r := nrm (G v)).
    pose proof (normed_nonneg (abs := Cmod) (G v)) as r0. fold r in r0.
    pose proof (normed_nonneg (abs := Cmod) a) as a0.
    set (s := nrm a * r).
    assert (s0 : 0 ≤ s) by (unfold s; positivity).
    set (K := 2 * r * s).
    assert (K0 : 0 ≤ K) by (unfold K; positivity).
    assert (p1 : 0 < 2 * s + 2) by linarith.
    assert (p2 : 0 < K + 1) by linarith.
    set (d := Rmin (/ (2 * s + 2)) (eps / (K + 1))).
    assert (d0 : 0 < d) by (apply Rmin_pos; [exact (Rinv_pos _ p1) | positivity]).
    apply tr. exists d. split; [exact d0 |]. intros w _ hd.
    pose proof (Rlt_le_trans _ _ _ hd (Rmin_l _ _)) as d1.
    pose proof (Rlt_le_trans _ _ _ hd (Rmin_r _ _)) as d2.
    pose proof (Cmod_nonneg (w - v)) as h0.
    pose proof (Rmult_lt_compat_r _ _ _ p1 d1) as m1.
    assert (i1 : / (2 * s + 2) * (2 * s + 2) = 1).
    { apply decfield_inv_l. intros e'. rewrite e' in p1. linarith. }
    rewrite i1 in m1.
    assert (near : 2 * (Cmod (w - v) * (nrm a * nrm (G v))) ≤ 1).
    { fold r s.
      assert (q : Cmod (w - v) * (2 * s + 2) = 2 * (Cmod (w - v) * s) + 2 * Cmod (w - v))
        by cring_paths.
      linarith. }
    destruct (disc_inverse_near nrm a v w hv near) as [hw nb]. fold r in nb.
    rewrite <- C_of_R_neg, <- C_of_R_plus, Cmod_C_of_R.
    pose proof (disc_inverse_identity nrm a v w hv hw) as I.
    pose proof (ap nrm I) as nI. rewrite (normed_scalar (abs := Cmod)) in nI.
    pose proof (balg_submult Cmod nrm a (G v)) as sa. fold r s in sa.
    pose proof (balg_submult Cmod nrm (G w) (a * G v)) as sb.
    pose proof (normed_nonneg (abs := Cmod) (G w)) as w0.
    pose proof (Rmult_le_compat_l _ _ _ w0 sa) as sc.
    pose proof (Rmult_le_compat_r _ _ _ s0 nb) as nb'.
    pose proof (Rmult_le_compat_l _ _ _ h0 (Rle_trans _ _ _ (Rle_trans _ _ _ sb sc) nb')) as D.
    rewrite <- nI in D.
    pose proof (normed_triangle (abs := Cmod) (G w - G v) (G v)) as t1.
    rewrite (balg_minus_plus nrm) in t1.
    pose proof (normed_minus_sym Cmod nrm (G w) (G v)) as sym.
    pose proof (normed_triangle (abs := Cmod) (G v - G w) (G w)) as t2.
    rewrite (balg_minus_plus nrm) in t2.
    pose proof (Rmult_lt_compat_r _ _ _ p2 d2) as m2.
    assert (i2 : eps / (K + 1) * (K + 1) = eps).
    { cfield_paths. intros e'. rewrite e' in p2. linarith. }
    rewrite i2 in m2.
    assert (q1 : Cmod (w - v) * (2 * r * s) = Cmod (w - v) * K) by (unfold K; cring_paths).
    assert (q2 : Cmod (w - v) * (K + 1) = Cmod (w - v) * K + Cmod (w - v)) by cring_paths.
    change (nrm (G v)) with r in D, t1, t2, sym.
    refine (Rle_lt_trans _ (Cmod (w - v) * K) _ (Rabs_le _ _ _ _) _); linarith.
  Qed.

  (** Along a circle where [1 − w a] stays invertible, [‖G w‖] is bounded. *)
  Lemma disc_inverse_circle_bound (rho : R) (hrho : 0 < rho)
    (hinv : forall t, 0 ≤ t -> t ≤ 2 * pi -> balg_invertible (1 - scalar (Ccircle 0 rho t) a))
    : merely {M : R & prod (0 ≤ M)
                (forall t, 0 ≤ t -> t ≤ 2 * pi -> nrm (G (Ccircle 0 rho t)) ≤ M)}.
  Proof.
    pose proof (Ccircle_bounded (fun w => C_of_R (nrm (G w))) 0 rho hrho
                  (fun t h0 h1 => disc_inverse_norm_continuous _ (hinv t h0 h1))) as m.
    strip_truncations. destruct m as [M [M0 hM]]. apply tr. exists M. split; [exact M0 |].
    intros t h0 h1. pose proof (hM t h0 h1) as k. cbn beta in k. rewrite Cmod_C_of_R in k.
    exact (Rle_trans _ _ _ (Rle_abs _) k).
  Qed.

End DiscInverseSeries.
