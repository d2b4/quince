(** Continuous DCPOs: every element is the supremum of a directed family
    of elements way-below it.  Both as a structure (a chosen such
    family for every element) and as a property (the truncation), with
    the characterisations of the order and of the way-below relation
    through approximants, and the canonical structure recovered from the
    property.  Interpolation is in ContinuousInterpolation.v.

    Translated from UniMath.OrderTheory.DCPOs.Basis.Continuous
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream's
    equivalences of propositions are stated as pairs of implications
    with the equivalence derived by [equiv_iff_hprop].

    Contents:
    1. Continuous DCPOs as structure [continuous_dcpo_struct] and as
       property [is_continuous_dcpo]; the approximating family
    2. The order through approximants
    3. The way-below relation through approximants
    4. Continuity structure from the property

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Basis.Continuous
    (sections 1-4, 8); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 541
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs WayBelow.

Local Open Scope dcpo_scope.

(** * 1. Continuous DCPOs *)

Definition continuous_dcpo_struct `{Funext} (X : DCPO) : Type :=
  forall x : X,
    { D : DirectedSet (dcpo_rel X) &
      (forall i : ds_index D, ds_map D i ≪ x) *
      is_least_upperbound (dcpo_rel X) (ds_map D) x }.

Definition is_continuous_dcpo `{Funext} (X : DCPO) : HProp :=
  merely (continuous_dcpo_struct X).

Section ContinuousDCPOAccessors.

  Context `{Funext} {X : DCPO} (CX : continuous_dcpo_struct X).

  Definition approximating_family (x : X) : DirectedSet (dcpo_rel X) :=
    (CX x).1.

  Definition approximating_family_way_below (x : X)
      (i : ds_index (approximating_family x))
    : ds_map (approximating_family x) i ≪ x := fst (CX x).2 i.

  Definition approximating_family_is_lub (x : X)
    : is_least_upperbound (dcpo_rel X) (ds_map (approximating_family x)) x :=
    snd (CX x).2.

  Lemma approximating_family_lub (x : X)
    : dcpo_lub (approximating_family x) = x.
  Proof.
    exact (eq_lub (dcpo_rel X) (dcpo_antisymm X) _
             (dcpo_lub_is_least_ub _) (approximating_family_is_lub x)).
  Qed.

  Definition le_approximating_family_lub (x : X)
    : x ⊑ dcpo_lub (approximating_family x) :=
    eq_to_le_dcpo (approximating_family_lub x)^.

  (** * 2. The order through approximants *)

  Definition continuous_le_to_way_below {x y : X} (p : x ⊑ y)
      (i : ds_index (approximating_family x))
    : ds_map (approximating_family x) i ≪ y :=
    trans_way_below_le (approximating_family_way_below x i) p.

  Lemma continuous_approx_le_to_le {x y : X}
      (p : forall i, ds_map (approximating_family x) i ⊑ y)
    : x ⊑ y.
  Proof.
    exact (transitivity (le_approximating_family_lub x) (dcpo_lub_le _ p)).
  Qed.

  Definition continuous_le_iff_approx_le (x y : X)
    : (x ⊑ y) <~> (forall i, ds_map (approximating_family x) i ⊑ y) :=
    equiv_iff_hprop
      (fun p i => way_below_le (continuous_le_to_way_below p i))
      continuous_approx_le_to_le.

  Definition continuous_le_iff_approx_way_below (x y : X)
    : (x ⊑ y) <~> (forall i, ds_map (approximating_family x) i ≪ y) :=
    equiv_iff_hprop
      continuous_le_to_way_below
      (fun p => continuous_approx_le_to_le (fun i => way_below_le (p i))).

  Lemma continuous_le_via_approximation_from {x y : X}
      (p : forall z : X, z ≪ x -> z ≪ y)
    : x ⊑ y.
  Proof.
    apply continuous_approx_le_to_le. intro i.
    exact (way_below_le (p _ (approximating_family_way_below x i))).
  Qed.

  (** [x ⊑ y] exactly when every approximant of [x] approximates [y]. *)
  Definition continuous_le_via_approximation (x y : X)
    : (x ⊑ y) <~> (forall z : X, z ≪ x -> z ≪ y) :=
    equiv_iff_hprop
      (fun p z q => trans_way_below_le q p)
      continuous_le_via_approximation_from.

  (** * 3. The way-below relation through approximants *)

  Definition continuous_way_below_to_approx {x y : X} (p : x ≪ y)
    : merely { i : ds_index (approximating_family y) &
               x ⊑ ds_map (approximating_family y) i } :=
    p (approximating_family y) (le_approximating_family_lub y).

  Lemma continuous_approx_to_way_below {x y : X}
      (p : merely { i : ds_index (approximating_family y) &
                    x ⊑ ds_map (approximating_family y) i })
    : x ≪ y.
  Proof.
    revert p. refine (Trunc_rec _). intros [i q].
    exact (trans_le_way_below q (approximating_family_way_below y i)).
  Qed.

  Definition continuous_way_below_iff (x y : X)
    : (x ≪ y) <~> merely { i : ds_index (approximating_family y) &
                           x ⊑ ds_map (approximating_family y) i } :=
    equiv_iff_hprop continuous_way_below_to_approx continuous_approx_to_way_below.

End ContinuousDCPOAccessors.

(** * 4. Continuity structure from the property *)

Section ContinuityFromProperty.

  Context `{Funext} {X : DCPO}.

  (** When the DCPO is merely continuous, the elements way-below [x]
      form a directed family with least upper bound [x]: both are
      propositions, so the mere existence of a structure suffices.
      Upstream takes the supremum of this family in [X]; here the
      family is one universe above the index universe of [X], so the
      proofs avoid [dcpo_lub] and the structure built from it has its
      approximating families in that larger universe. *)
  Lemma is_directed_way_below_principal (CX : is_continuous_dcpo X) (x : X)
    : is_directed (dcpo_rel X) (way_below_principal_incl x).
  Proof.
    revert CX. refine (Trunc_rec _). intro C.
    pose (D := approximating_family C x).
    pose (q := le_approximating_family_lub C x : x ⊑ dcpo_lub D).
    split.
    - refine (Trunc_rec _ (ds_inhabited D)). intro d.
      exact (tr (ds_map D d; approximating_family_way_below C x d)).
    - intros [b1 p1] [b2 p2].
      refine (Trunc_rec _ (p1 D q)). intros [c1 r1].
      refine (Trunc_rec _ (p2 D q)). intros [c2 r2].
      refine (Trunc_rec _ (ds_upper D c1 c2)). intros [k [s1 s2]].
      apply tr. exists (ds_map D k; approximating_family_way_below C x k).
      exact (transitivity r1 s1, transitivity r2 s2).
  Qed.

  Lemma is_lub_way_below_principal (CX : is_continuous_dcpo X) (x : X)
    : is_least_upperbound (dcpo_rel X) (way_below_principal_incl x) x.
  Proof.
    split.
    - intros [b p]. exact (way_below_le p).
    - intros y Hy. revert CX. refine (Trunc_rec _). intro C.
      apply (continuous_approx_le_to_le C). intro i.
      exact (Hy (ds_map (approximating_family C x) i;
                 approximating_family_way_below C x i)).
  Qed.

  Definition way_below_principal_directed_set (CX : is_continuous_dcpo X) (x : X)
    : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet _ _ (is_directed_way_below_principal CX x).

  Definition is_continuous_to_continuous_struct (CX : is_continuous_dcpo X)
    : continuous_dcpo_struct X :=
    fun x => (way_below_principal_directed_set CX x;
              (fun i => i.2, is_lub_way_below_principal CX x)).

  Example is_continuous_to_continuous_struct_family (CX : is_continuous_dcpo X) (x : X)
    : approximating_family (is_continuous_to_continuous_struct CX) x
      = way_below_principal_directed_set CX x := idpath.

End ContinuityFromProperty.
