(** Algebraic DCPOs: every element is the directed supremum of compact
    elements, where an element is compact when it is way-below itself.
    As a structure and as a property; algebraic DCPOs are continuous.

    Translated from UniMath.OrderTheory.DCPOs.Basis.Algebraic
    (Niels van der Weide) into the Coq-HoTT foundation.  As in
    ContinuousDCPO.v, the structure recovered from the property has its
    approximating families one universe above the index universe of the
    DCPO, so its proofs avoid [dcpo_lub].

    Contents:
    1. Compact elements [is_compact_el], [compact_elements]
    2. Algebraic DCPOs as structure [algebraic_dcpo_struct] and as
       property [is_algebraic_dcpo]; the compact approximating family
    3. Algebraic DCPOs are continuous
    4. Structure from the property

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Basis.Algebraic;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 250 upstream lines;
    adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs WayBelow ContinuousDCPO.

Local Open Scope dcpo_scope.

(** * 1. Compact elements *)

Section Compact.

  Context `{Funext} {X : DCPO}.

  Definition is_compact_el (x : X) : Type := x ≪ x.

  Global Instance ishprop_is_compact_el (x : X) : IsHProp (is_compact_el x).
  Proof.
    unfold is_compact_el. exact _.
  Qed.

  Definition compact_el_way_below_le {x y : X} (p : is_compact_el x) (q : x ⊑ y)
    : x ≪ y := trans_way_below_le p q.

End Compact.

Definition is_compact_bot `{Funext} (X : PointedDCPO)
  : is_compact_el (pdcpo_bottom X) := bot_way_below _.

Definition compact_elements `{Funext} (X : DCPO) : Type :=
  { x : X & is_compact_el x }.

Definition compact_elements_incl `{Funext} {X : DCPO}
  : compact_elements X -> X := pr1.

(** * 2. Algebraic DCPOs *)

Definition algebraic_dcpo_struct `{Funext} (X : DCPO) : Type :=
  forall x : X,
    { D : DirectedSet (dcpo_rel X) &
      (forall i : ds_index D, is_compact_el (ds_map D i)) *
      is_least_upperbound (dcpo_rel X) (ds_map D) x }.

Definition is_algebraic_dcpo `{Funext} (X : DCPO) : HProp :=
  merely (algebraic_dcpo_struct X).

Section AlgebraicDCPOAccessors.

  Context `{Funext} {X : DCPO} (AX : algebraic_dcpo_struct X).

  Definition compact_approximating_family (x : X) : DirectedSet (dcpo_rel X) :=
    (AX x).1.

  Definition is_compact_approximating_family (x : X)
      (i : ds_index (compact_approximating_family x))
    : is_compact_el (ds_map (compact_approximating_family x) i) :=
    fst (AX x).2 i.

  Definition compact_approximating_family_is_lub (x : X)
    : is_least_upperbound (dcpo_rel X) (ds_map (compact_approximating_family x)) x :=
    snd (AX x).2.

  Lemma compact_approximating_family_lub (x : X)
    : dcpo_lub (compact_approximating_family x) = x.
  Proof.
    exact (eq_lub (dcpo_rel X) (dcpo_antisymm X) _
             (dcpo_lub_is_least_ub _) (compact_approximating_family_is_lub x)).
  Qed.

  Definition compact_approximating_family_way_below (x : X)
      (i : ds_index (compact_approximating_family x))
    : ds_map (compact_approximating_family x) i ≪ x :=
    compact_el_way_below_le (is_compact_approximating_family x i)
      (lub_is_ub (compact_approximating_family_is_lub x) i).

  (** * 3. Algebraic DCPOs are continuous *)

  Definition algebraic_dcpo_struct_to_continuous : continuous_dcpo_struct X :=
    fun x => (compact_approximating_family x;
              (compact_approximating_family_way_below x,
               compact_approximating_family_is_lub x)).

  Example algebraic_approximating_family (x : X)
    : approximating_family algebraic_dcpo_struct_to_continuous x
      = compact_approximating_family x := idpath.

End AlgebraicDCPOAccessors.

(** * 4. Structure from the property *)

Section AlgebraicFromProperty.

  Context `{Funext} {X : DCPO}.

  (** The compact elements below [x]. *)
  Definition compact_below (x : X) : Type :=
    { b : X & is_compact_el b * (b ≪ x) }.

  Definition compact_below_incl (x : X) : compact_below x -> X := pr1.

  Lemma is_directed_compact_below (AX : is_algebraic_dcpo X) (x : X)
    : is_directed (dcpo_rel X) (compact_below_incl x).
  Proof.
    revert AX. refine (Trunc_rec _). intro A.
    pose (D := compact_approximating_family A x).
    pose (q := eq_to_le_dcpo (compact_approximating_family_lub A x)^
               : x ⊑ dcpo_lub D).
    split.
    - refine (Trunc_rec _ (ds_inhabited D)). intro d.
      exact (tr (ds_map D d; (is_compact_approximating_family A x d,
                              compact_approximating_family_way_below A x d))).
    - intros [b1 [c1 p1]] [b2 [c2 p2]].
      refine (Trunc_rec _ (p1 D q)). intros [i1 r1].
      refine (Trunc_rec _ (p2 D q)). intros [i2 r2].
      refine (Trunc_rec _ (ds_upper D i1 i2)). intros [k [s1 s2]].
      apply tr.
      exists (ds_map D k; (is_compact_approximating_family A x k,
                           compact_approximating_family_way_below A x k)).
      exact (transitivity r1 s1, transitivity r2 s2).
  Qed.

  Lemma is_lub_compact_below (AX : is_algebraic_dcpo X) (x : X)
    : is_least_upperbound (dcpo_rel X) (compact_below_incl x) x.
  Proof.
    split.
    - intros [b [c p]]. exact (way_below_le p).
    - intros y Hy. revert AX. refine (Trunc_rec _). intro A.
      refine (transitivity (eq_to_le_dcpo (compact_approximating_family_lub A x)^) _).
      apply dcpo_lub_le. intro i.
      exact (Hy (ds_map (compact_approximating_family A x) i;
                 (is_compact_approximating_family A x i,
                  compact_approximating_family_way_below A x i))).
  Qed.

  Definition compact_below_directed_set (AX : is_algebraic_dcpo X) (x : X)
    : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet _ _ (is_directed_compact_below AX x).

  Definition is_algebraic_to_algebraic_struct (AX : is_algebraic_dcpo X)
    : algebraic_dcpo_struct X :=
    fun x => (compact_below_directed_set AX x;
              (fun i => fst i.2, is_lub_compact_below AX x)).

End AlgebraicFromProperty.
