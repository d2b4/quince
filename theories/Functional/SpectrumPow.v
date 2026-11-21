(** Powers in the spectrum of an element of a complex Banach algebra:
    if [z ∈ σ(a)] then [zⁿ ∈ σ(aⁿ)] for [n ≥ 1] ([spectrum_pow]). For
    central [c], [aⁿ − cⁿ = (a − c) q = q (a − c)] for some [q]
    ([pow_minus_factor]), and if [x q = q x] is invertible then so is
    [x] ([invertible_of_factor]); with [c = z 1], an inverse of
    [aⁿ − zⁿ 1] would give one of [a − z 1].

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), a step of the proof of Lemma 6.25 (Gelfand's
    formula, p. 54, rendered), read for this file: [zⁿ 1 − aⁿ] factors
    as [(z 1 − a)(zⁿ⁻¹ 1 + ⋯ + aⁿ⁻¹)], so [zⁿ ∈ σ(aⁿ)]. The
    difference: the factor is built by induction on [n] for any central
    [c], and the two-sided inverse is assembled from the left and right
    ones.

    Contents:
    1. Scalar multiples of the unit
    2. Powers in the spectrum

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Power.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import BanachSpectrum.
From Quince.Functional Require Import Resolvent.

Local Open Scope hierarchy_scope.

Section SpectrumPow.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  (** * 1. Scalar multiples of the unit *)

  (** [(z 1) (w 1) = (z w) 1], and [z 1] commutes with every element. *)
  Lemma scalar_one_mult (z w : C) : scalar z (1 : A) * scalar w 1 = scalar (z * w) 1.
  Proof.
    rewrite <- (algebra_scalar_mult_l (R := C)), (monoid_unit_l (op := mult)), scalar_mult.
    reflexivity.
  Qed.

  Lemma scalar_one_central (z : C) (x : A) : scalar z 1 * x = x * scalar z 1.
  Proof.
    rewrite <- (algebra_scalar_mult_l (R := C)), <- (algebra_scalar_mult_r (R := C)),
      (monoid_unit_l (op := mult)), (monoid_unit_r (op := mult)).
    reflexivity.
  Qed.

  Lemma npow_scalar_one (z : C) (n : nat) : npow (scalar z (1 : A)) n = scalar (npow z n) 1.
  Proof.
    induction n as [| n IH].
    - rewrite !npow_zero. exact (scalar_one (R := C) _)^.
    - rewrite !npow_succ, IH. exact (scalar_one_mult _ _).
  Qed.

  (** * 2. Powers in the spectrum *)

  (** [(u − v) + (v − w) = u − w]. *)
  Lemma minus_plus_minus (u v w : A) : (u - v) + (v - w) = u - w.
  Proof.
    rewrite (sg_assoc (op := plus)). exact (ap (fun x => x - w) (balg_minus_plus nrm u v)).
  Qed.

  (** For central [c], [aⁿ − cⁿ = (a − c) q = q (a − c)] for some [q]. *)
  Lemma pow_minus_factor (a c : A) (hc : forall x, c * x = x * c) (n : nat)
    : {q : A & prod ((a - c) * q = npow a n - npow c n) (q * (a - c) = npow a n - npow c n)}.
  Proof.
    induction n as [| n [q [p p']]].
    - exists 0. rewrite ring_mult_0_r, ring_mult_0_l, !npow_zero,
        (group_inv_r (op := plus) (unit := zero) (inv := neg)).
      split; reflexivity.
    - exists (a * q + npow c n). rewrite !npow_succ. split.
      + rewrite ring_distr_l, (sg_assoc (op := mult)), (balg_mult_minus_r Cmod nrm), (hc a),
          <- (balg_mult_minus_l Cmod nrm), <- (sg_assoc (op := mult)), p,
          (balg_mult_minus_l Cmod nrm), (balg_mult_minus_r Cmod nrm).
        exact (minus_plus_minus _ _ _).
      + rewrite ring_distr_r, <- (sg_assoc (op := mult)), p', !(balg_mult_minus_l Cmod nrm),
          (commute_pow_r a c (hc a)^ n), <- (npow_succ_r c n), <- (npow_succ c n).
        exact (minus_plus_minus _ _ _).
  Qed.

  (** If [x q = q x] is invertible, so is [x]. *)
  Lemma invertible_of_factor (x q p : A) (h1 : x * q = p) (h2 : q * x = p)
    (hp : balg_invertible p) : balg_invertible x.
  Proof.
    destruct hp as [b [e1 e2]].
    assert (l : (b * q) * x = 1).
    { rewrite <- (sg_assoc (op := mult)), h2. exact e2. }
    assert (r : x * (q * b) = 1).
    { rewrite (sg_assoc (op := mult)), h1. exact e1. }
    exists (q * b). split; [exact r |].
    rewrite <- (balg_inverse_unique Cmod nrm x _ _ l r). exact l.
  Qed.

  (** [z ∈ σ(a)] gives [zⁿ ∈ σ(aⁿ)], for [n ≥ 1]. *)
  Theorem spectrum_pow (a : A) (z : C) (n : nat) (hz : spectrum a z)
    : spectrum (npow a (S n)) (npow z (S n)).
  Proof.
    intros hi. apply hz.
    destruct (pow_minus_factor a (scalar z 1) (scalar_one_central z) (S n)) as [q [p p']].
    rewrite npow_scalar_one in p, p'.
    exact (invertible_of_factor _ q _ p p' hi).
  Qed.

End SpectrumPow.
