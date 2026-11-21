(** The spectrum of an element of a complex Banach algebra, bounded and
    with an open complement. For [a] in a Banach algebra over [C], the
    spectrum [σ(a)] is the set of [z] with [a − z 1] not invertible
    ([spectrum]). It lies in the closed disc of radius [‖a‖]
    ([spectrum_bounded]): for [|z| > ‖a‖], [a − z 1] is within
    [1 / ‖(−z 1)⁻¹‖ = |z|] of the invertible [−z 1]. Its complement, the
    resolvent set, is open ([resolvent_open]): if [a − z 1] has inverse
    [b], then [a − w 1] is invertible for [|w − z| < 1 / (‖b‖ + 1)].

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Definition 6.21 (p. 51) and the first two steps
    of the proof of Theorem 6.23 (pp. 51–52), read for this file: the
    resolvent set is open, and [r(a) ≤ ‖a‖]. The differences: both steps
    go through the openness of the invertible elements, Shapiro's
    Claim 6.6, rather than the continuity of [z ↦ a − z 1] and the
    series of Lemma 6.5; the closedness of [σ(a)] is stated as the
    openness of its complement, with an explicit radius; that [σ(a)] is
    nonempty, the rest of Theorem 6.23, is not proved here.

    Contents:
    1. The spectrum
    2. The spectrum is bounded
    3. The resolvent set is open
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Field.
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.

Local Open Scope hierarchy_scope.

Section Spectrum.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  (** * 1. The spectrum *)

  (** Shapiro's Definition 6.21: [z ∈ σ(a)] when [a − z 1] is not
      invertible. *)
  Definition spectrum (a : A) (z : C) : HProp
    := Build_HProp (~ balg_invertible (a - scalar z 1)).

  (** A nonzero multiple of an invertible element is invertible. *)
  Lemma balg_invertible_scalar (c : C) (hc : c <> 0) (x : A) (hx : balg_invertible x)
    : balg_invertible (scalar c x).
  Proof.
    destruct hx as [b [p q]]. exists (scalar (/ c) b). split.
    - rewrite <- (algebra_scalar_mult_l (R := C)), <- (algebra_scalar_mult_r (R := C)).
      rewrite <- scalar_mult, (decfield_mult_inv c hc), p. exact (scalar_one 1).
    - rewrite <- (algebra_scalar_mult_l (R := C)), <- (algebra_scalar_mult_r (R := C)).
      rewrite <- scalar_mult, (decfield_inv_l c hc), q. exact (scalar_one 1).
  Qed.

  (** [(a − w) − (− w) = a]. *)
  Lemma minus_minus_neg (a w : A) : (a - w) - (- w) = a.
  Proof.
    rewrite ring_neg_neg. exact (group_inv_op_cancel_r (op := plus) (unit := zero) (inv := neg) _ _).
  Qed.

  (** * 2. The spectrum is bounded *)

  (** [r(a) ≤ ‖a‖]: every [z ∈ σ(a)] has [|z| ≤ ‖a‖]. *)
  Theorem spectrum_bounded (a : A) (z : C) (hz : spectrum a z) : Cmod z ≤ nrm a.
  Proof.
    destruct (Rle_lt_dec (Cmod z) (nrm a)) as [l | g]; [exact l |]. apply Empty_rec, hz.
    pose proof (normed_nonneg (abs := Cmod) a) as n0.
    assert (nz : - z <> 0).
    { intros e. pose proof (ap Cmod e) as e'. rewrite Cmod_neg, Cmod_0 in e'. linarith. }
    destruct (balg_invertible_scalar (- z) nz 1 (balg_invertible_one (A := A))) as [t [p q]].
    refine (balg_invertible_open Cmod nrm _ t _ p q _).
    rewrite (scalar_neg_l z 1), minus_minus_neg.
    assert (et : t = scalar (/ (- z)) 1).
    { refine (balg_inverse_unique Cmod nrm (scalar (- z) 1) _ _ q _).
      rewrite <- (algebra_scalar_mult_l (R := C)), <- (algebra_scalar_mult_r (R := C)).
      rewrite <- scalar_mult, (decfield_mult_inv (- z) nz), (monoid_unit_l (op := mult)).
      exact (scalar_one 1). }
    rewrite et, (normed_scalar (abs := Cmod)), (balg_norm_one Cmod nrm), (Cmod_inv _ nz), Cmod_neg.
    assert (nz0 : z <> 0) by (intros e; rewrite e, Cmod_0 in g; linarith).
    pose proof (Cmod_pos z nz0) as zp.
    pose proof (Rmult_lt_compat_r (/ Cmod z) _ _ (Rinv_pos _ zp) g) as m.
    assert (e1 : Cmod z * / Cmod z = 1).
    { apply decfield_mult_inv. intros e. rewrite e in zp. linarith. }
    assert (e2 : / Cmod z * 1 * nrm a = nrm a * / Cmod z) by cring_paths.
    rewrite e2. rewrite e1 in m. exact m.
  Qed.

  (** * 3. The resolvent set is open *)

  (** [(a − w 1) − (a − z 1) = (z − w) 1]. *)
  Lemma resolvent_diff (a : A) (z w : C)
    : (a - scalar w 1) - (a - scalar z 1) = scalar (z - w) 1.
  Proof.
    rewrite (abgroup_minus_interchange (op := plus) (unit := zero) (inv := neg) a _ a _).
    rewrite (group_inv_r (op := plus) (unit := zero) (inv := neg) a),
      (monoid_unit_l (op := plus) (unit := zero)), ring_neg_neg.
    rewrite (abgroup_comm (op := plus)), <- (scalar_neg_l w 1), <- scalar_plus_l. reflexivity.
  Qed.

  (** If [z ∉ σ(a)], a disc around [z] misses [σ(a)]. *)
  Theorem resolvent_open (a : A) (z : C) (hz : ~ spectrum a z)
    : merely {r : R & prod (0 < r) (forall w, Cmod (w - z) < r -> ~ spectrum a w)}.
  Proof.
    destruct (LEM (merely (balg_invertible (a - scalar z 1))) _) as [m | n];
      [| destruct (hz (fun i => n (tr i)))].
    strip_truncations. destruct m as [b [p q]]. apply tr.
    pose proof (normed_nonneg (abs := Cmod) b) as b0.
    assert (bp : 0 < nrm b + 1) by linarith.
    exists (/ (nrm b + 1)). split; [exact (Rinv_pos _ bp) |].
    intros w hw sw. apply sw.
    refine (balg_invertible_open Cmod nrm _ b _ p q _).
    rewrite resolvent_diff, (normed_scalar (abs := Cmod)), (balg_norm_one Cmod nrm).
    assert (e : z - w = - (w - z)) by cring_paths. rewrite e, Cmod_neg.
    pose proof (Cmod_nonneg (w - z)) as c0.
    pose proof (Rmult_lt_compat_r (nrm b + 1) _ _ bp hw) as m.
    assert (e1 : / (nrm b + 1) * (nrm b + 1) = 1).
    { apply decfield_inv_l. intros e'. rewrite e' in bp. linarith. }
    rewrite e1 in m.
    assert (e2 : nrm b * (Cmod (w - z) * 1) = nrm b * Cmod (w - z)) by cring_paths. rewrite e2.
    pose proof (Rmult_le_compat_l (Cmod (w - z)) (nrm b) (nrm b + 1) c0 ltac:(linarith)) as k.
    assert (e3 : Cmod (w - z) * nrm b = nrm b * Cmod (w - z)) by cring_paths.
    rewrite e3 in k. linarith.
  Qed.

  (** * 4. Examples *)

  (** [z ∈ σ(z 1)]: [0] is not invertible, since [‖0‖ = 0 ≠ 1 = ‖1‖]. *)
  Example spectrum_scalar_one (z : C) : spectrum (scalar z 1) z.
  Proof.
    intros [b [p _]].
    rewrite (group_inv_r (op := plus) (unit := zero) (inv := neg)), ring_mult_0_l in p.
    pose proof (ap nrm p) as e. rewrite (normed_norm_zero Cmod nrm), (balg_norm_one Cmod nrm) in e.
    pose proof (Rlt_0_1). linarith.
  Qed.

End Spectrum.
