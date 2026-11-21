(** Interpolation in a continuous DCPO: below every element there is
    an approximant (nullary), between [x ≪ y] there is an interpolant
    [x ≪ z ≪ y] (unary), and two elements way-below [y] have a common
    interpolant (binary).

    Translated from UniMath.OrderTheory.DCPOs.Basis.Continuous
    (Niels van der Weide), sections 5 to 7, into the Coq-HoTT
    foundation.  Split from ContinuousDCPO.v for the file-size budget.

    Contents:
    1. Nullary interpolation
    2. Unary interpolation, through the directed set of approximants of
       approximants
    3. Binary interpolation

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Basis.Continuous
    (sections 5-7); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 541
    upstream lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.OrderTheory Require Import DirectedSets DCPOs WayBelow ContinuousDCPO.

Local Open Scope dcpo_scope.

Section Interpolation.

  Context `{Funext} {X : DCPO} (CX : continuous_dcpo_struct X).

  (** * 1. Nullary interpolation *)

  Lemma nullary_interpolation (x : X) : merely { y : X & y ≪ x }.
  Proof.
    refine (Trunc_rec _ (ds_inhabited (approximating_family CX x))). intro i.
    exact (tr (ds_map (approximating_family CX x) i;
               approximating_family_way_below CX x i)).
  Qed.

  (** * 2. Unary interpolation *)

  Section UnaryInterpolation.

    Context {x y : X} (p : x ≪ y).

    Let D : DirectedSet (dcpo_rel X) := approximating_family CX y.
    Let Da (i : ds_index D) : DirectedSet (dcpo_rel X) :=
      approximating_family CX (ds_map D i).

    Lemma unary_interpolation_cofinal {i1 i2 : ds_index D}
        (q : ds_map D i1 ⊑ ds_map D i2) (j1 : ds_index (Da i1))
      : merely { j2 : ds_index (Da i2) & ds_map (Da i1) j1 ⊑ ds_map (Da i2) j2 }.
    Proof.
      apply (approximating_family_way_below CX (ds_map D i1) j1 (Da i2)).
      exact (transitivity q (le_approximating_family_lub CX _)).
    Qed.

    (** The approximants of the approximants of [y] form a directed set. *)
    Lemma is_directed_unary_interpolation
      : is_directed (dcpo_rel X)
          (fun ij : { i : ds_index D & ds_index (Da i) } => ds_map (Da ij.1) ij.2).
    Proof.
      split.
      - refine (Trunc_rec _ (ds_inhabited D)). intro i.
        refine (Trunc_rec _ (ds_inhabited (Da i))). intro j.
        exact (tr (i; j)).
      - intros [i1 j1] [i2 j2].
        refine (Trunc_rec _ (ds_upper D i1 i2)). intros [k [q1 q2]].
        refine (Trunc_rec _ (unary_interpolation_cofinal q1 j1)). intros [l1 r1].
        refine (Trunc_rec _ (unary_interpolation_cofinal q2 j2)). intros [l2 r2].
        refine (Trunc_rec _ (ds_upper (Da k) l1 l2)). intros [m [s1 s2]].
        apply tr. exists (k; m).
        exact (transitivity r1 s1, transitivity r2 s2).
    Qed.

    Definition unary_interpolation_directed_set : DirectedSet (dcpo_rel X) :=
      Build_DirectedSet _ _ is_directed_unary_interpolation.

    Lemma unary_interpolation : merely { z : X & (x ≪ z) * (z ≪ y) }.
    Proof.
      assert (s : y ⊑ dcpo_lub unary_interpolation_directed_set).
      { apply (continuous_approx_le_to_le CX). intro i.
        apply (continuous_approx_le_to_le CX). intro j.
        exact (le_dcpo_lub unary_interpolation_directed_set (i; j)). }
      refine (Trunc_rec _ (p _ s)). intros [[i j] r].
      apply tr. exists (ds_map D i). split.
      - exact (trans_le_way_below r (approximating_family_way_below CX _ j)).
      - exact (approximating_family_way_below CX y i).
    Qed.

  End UnaryInterpolation.

  (** * 3. Binary interpolation *)

  Lemma binary_interpolation {x1 x2 y : X} (p1 : x1 ≪ y) (p2 : x2 ≪ y)
    : merely { z : X & ((x1 ≪ z) * (x2 ≪ z)) * (z ≪ y) }.
  Proof.
    pose (D := approximating_family CX y).
    pose (s := le_approximating_family_lub CX y : y ⊑ dcpo_lub D).
    refine (Trunc_rec _ (unary_interpolation p1)). intros [z1 [q1 r1]].
    refine (Trunc_rec _ (r1 D s)). intros [i1 H1].
    refine (Trunc_rec _ (unary_interpolation p2)). intros [z2 [q2 r2]].
    refine (Trunc_rec _ (r2 D s)). intros [i2 H2].
    refine (Trunc_rec _ (ds_upper D i1 i2)). intros [k [w1 w2]].
    apply tr. exists (ds_map D k). refine ((_, _), _).
    - exact (trans_way_below_le q1 (transitivity H1 w1)).
    - exact (trans_way_below_le q2 (transitivity H2 w2)).
    - exact (approximating_family_way_below CX y k).
  Qed.

End Interpolation.
