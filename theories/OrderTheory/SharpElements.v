(** Sharp elements of a DCPO: [x] is sharp when for every [y ≪ z],
    either [y ≪ x] or [z] is not below [x].  On the sharp elements of
    a continuous DCPO the intrinsic apartness is tight and
    cotransitive, which fails for arbitrary elements constructively.

    Translated from UniMath.OrderTheory.DCPOs.Elements.Sharp
    (Niels van der Weide) into the Coq-HoTT foundation.

    Contents:
    1. Sharp elements [is_sharp]
    2. Characterisation in a continuous DCPO through non-specialisation
    3. Tightness of the apartness on sharp elements
    4. Cotransitivity of the apartness on sharp elements

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, WayBelow, ScottTopology,
    IntrinsicApartness, ContinuousDCPO, ContinuousInterpolation, HoTT
    Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs WayBelow ScottTopology IntrinsicApartness ContinuousDCPO
  ContinuousInterpolation.

Local Open Scope dcpo_scope.

(** * 1. Sharp elements *)

Definition is_sharp `{Funext} {X : DCPO} (x : X) : Type :=
  forall y z : X, y ≪ z -> hor (y ≪ x) (~ (z ⊑ x)).

Global Instance ishprop_is_sharp `{Funext} {X : DCPO} (x : X) : IsHProp (is_sharp x).
Proof.
  unfold is_sharp. exact _.
Qed.

Section Sharp.

  Context `{Funext} {X : DCPO} (CX : continuous_dcpo_struct X).

  (** * 2. Characterisation in a continuous DCPO *)

  Lemma is_sharp_to_not_specializes {x : X} (Hx : is_sharp x) {y z : X} (p : y ≪ z)
    : hor (y ≪ x) (not_specializes z x).
  Proof.
    refine (Trunc_rec _ (unary_interpolation CX p)). intros [u [q1 q2]].
    refine (Trunc_rec _ (unary_interpolation CX q2)). intros [v [r1 r2]].
    refine (Trunc_rec _ (Hx u v r1)). intros [s | s].
    - exact (tr (inl (trans_way_below q1 s))).
    - exact (tr (inr (approximant_to_not_specializes CX (tr (v; (r2, s)))))).
  Qed.

  Lemma not_specializes_to_is_sharp {x : X}
      (Hx : forall y z : X, y ≪ z -> hor (y ≪ x) (not_specializes z x))
    : is_sharp x.
  Proof.
    intros y z p. refine (Trunc_rec _ (Hx y z p)). intros [q | q].
    - exact (tr (inl q)).
    - exact (tr (inr (not_specializes_le q))).
  Qed.

  Definition is_sharp_iff (x : X)
    : is_sharp x <~> (forall y z : X, y ≪ z -> hor (y ≪ x) (not_specializes z x)) :=
    equiv_iff_hprop (fun Hx y z p => is_sharp_to_not_specializes Hx p)
      not_specializes_to_is_sharp.

  (** * 3. Tightness *)

  Lemma is_sharp_to_le {x y : X} (Hy : is_sharp y) (p : ~ not_specializes x y)
    : x ⊑ y.
  Proof.
    apply (continuous_le_via_approximation_from CX). intros z q.
    refine (Trunc_rec _ (unary_interpolation CX q)). intros [u [r1 r2]].
    refine (Trunc_rec _ (Hy z u r1)). intros [s | s].
    - exact s.
    - destruct (p (approximant_to_not_specializes CX (tr (u; (r2, s))))).
  Qed.

  Lemma is_sharp_tight_apart {x y : X} (Hx : is_sharp x) (Hy : is_sharp y)
      (p : ~ apart x y)
    : x = y.
  Proof.
    apply (dcpo_antisymm X).
    - apply (is_sharp_to_le Hy). intro q. exact (p (tr (inl q))).
    - apply (is_sharp_to_le Hx). intro q. exact (p (tr (inr q))).
  Qed.

  (** * 4. Cotransitivity *)

  Lemma is_sharp_cotransitive_not_specializes {x y z : X} (Hz : is_sharp z)
      (p : not_specializes x y)
    : hor (apart x z) (apart y z).
  Proof.
    refine (Trunc_rec _ (not_specializes_to_approximant CX p)). intros [u [q1 q2]].
    refine (Trunc_rec _ (unary_interpolation CX q1)). intros [v [r1 r2]].
    refine (Trunc_rec _ (Hz u v r1)). intros [s | s].
    - exact (tr (inr (tr (inr (approximant_to_not_specializes CX (tr (u; (s, q2)))))))).
    - exact (tr (inl (tr (inl (approximant_to_not_specializes CX (tr (v; (r2, s)))))))).
  Qed.

  Lemma is_sharp_cotransitive_apart {x y z : X} (Hz : is_sharp z) (p : apart x y)
    : hor (apart x z) (apart y z).
  Proof.
    revert p. refine (Trunc_rec _). intros [p | p].
    - exact (is_sharp_cotransitive_not_specializes Hz p).
    - refine (Trunc_rec _ (is_sharp_cotransitive_not_specializes Hz p)).
      intros [q | q].
      + exact (tr (inr q)).
      + exact (tr (inl q)).
  Qed.

End Sharp.
