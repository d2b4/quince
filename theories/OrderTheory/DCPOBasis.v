(** Bases of a DCPO: a type of basis elements with a map into the DCPO
    such that every element is the directed supremum of the basis
    elements way-below it.  A basis gives a continuity structure, the
    order is characterised by way-below from basis elements, and
    interpolants can be taken in the basis.

    Translated from UniMath.OrderTheory.DCPOs.Basis.Basis
    (Niels van der Weide), sections 1 to 5, into the Coq-HoTT
    foundation.  Upstream turns off universe checking: the type of
    basis elements way-below [x] is one universe above the index
    universe of the DCPO, because the way-below relation quantifies
    over directed sets, and upstream still takes its supremum.  Here,
    following de Jong's thesis (arXiv:2301.12405v8, Definition 4.7.1
    (ii), p. 93), the basis data carries a small relation [basis_wb]
    equivalent to way-below, so the below-sets are small and have
    suprema.  For the same reason a continuity structure yields a basis
    only together with a small copy of the way-below relation
    [basis_from_continuous_struct].  Records replace the upstream sigma
    types.  Sections 6 to 8 (maps via bases) are in DCPOBasisMaps.v.
    Sections 3 to 5 prove the thesis's Lemmas 4.7.3, 4.7.4 and 4.7.6
    to 4.7.8 (pp. 94-95); the rest of its Section 4.7 is not ported.

    Contents:
    1. Basis data and basis laws [dcpo_basis_data], [dcpo_basis]
    2. Accessors: the directed set of basis elements below [x]
    3. Bases versus continuity structures
    4. The order through basis approximants
    5. Interpolation in the basis

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Basis.Basis
    (sections 1-5); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 620
    upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs WayBelow ContinuousDCPO
  ContinuousInterpolation.

Local Open Scope dcpo_scope.

(** * 1. Basis data and basis laws *)

(** A type of basis elements, a map into the DCPO, and a small
    relation that is equivalent to way-below from basis elements. *)
Record dcpo_basis_data `{Funext} (X : DCPO) := {
  basis_type :> Type ;
  basis_map :> basis_type -> X ;
  basis_wb : basis_type -> X -> Type ;
  basis_wb_equiv : forall b x, basis_wb b x <~> (basis_map b ≪ x)
}.

Arguments basis_type {_ _} _.
Arguments basis_map {_ _} _ _.
Arguments basis_wb {_ _} _ _ _.
Arguments basis_wb_equiv {_ _} _ _ _.
Arguments Build_dcpo_basis_data {_ _} _ _ _ _.

Section BasisLaws.

  Context `{Funext} {X : DCPO}.

  Definition basis_wb_to {B : dcpo_basis_data X} {b : B} {x : X}
    : basis_wb B b x -> B b ≪ x := basis_wb_equiv B b x.

  Definition basis_wb_from {B : dcpo_basis_data X} {b : B} {x : X}
    : B b ≪ x -> basis_wb B b x := (basis_wb_equiv B b x)^-1.

  Global Instance ishprop_basis_wb (B : dcpo_basis_data X) (b : B) (x : X)
    : IsHProp (basis_wb B b x) :=
    istrunc_equiv_istrunc _ (basis_wb_equiv B b x)^-1.

  (** The basis elements way-below [x]. *)
  Definition basis_below_element (B : dcpo_basis_data X) (x : X) : Type :=
    { b : B & basis_wb B b x }.

  Definition basis_below_map (B : dcpo_basis_data X) (x : X)
    : basis_below_element B x -> X := fun b => B b.1.

  Definition basis_below_way_below {B : dcpo_basis_data X} {x : X}
      (b : basis_below_element B x)
    : basis_below_map B x b ≪ x := basis_wb_to b.2.

  Definition dcpo_basis_laws (B : dcpo_basis_data X) : Type :=
    forall x : X,
      is_directed (dcpo_rel X) (basis_below_map B x) *
      is_least_upperbound (dcpo_rel X) (basis_below_map B x) x.

  Global Instance ishprop_dcpo_basis_laws (B : dcpo_basis_data X)
    : IsHProp (dcpo_basis_laws B).
  Proof.
    unfold dcpo_basis_laws. exact _.
  Qed.

End BasisLaws.

Record dcpo_basis `{Funext} (X : DCPO) := {
  basis_data :> dcpo_basis_data X ;
  basis_laws : dcpo_basis_laws basis_data
}.

Arguments basis_data {_ _} _.
Arguments basis_laws {_ _} _.
Arguments Build_dcpo_basis {_ _} _ _.

(** * 2. Accessors *)

Section BasisAccessors.

  Context `{Funext} {X : DCPO} (B : dcpo_basis X).

  Definition is_directed_basis (x : X)
    : is_directed (dcpo_rel X) (basis_below_map B x) := fst (basis_laws B x).

  Definition directed_set_from_basis (x : X) : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet _ _ (is_directed_basis x).

  Definition is_least_upperbound_basis (x : X)
    : is_least_upperbound (dcpo_rel X) (basis_below_map B x) x :=
    snd (basis_laws B x).

  Lemma approximating_basis_lub (x : X)
    : dcpo_lub (directed_set_from_basis x) = x.
  Proof.
    exact (eq_lub (dcpo_rel X) (dcpo_antisymm X) (basis_below_map B x)
             (dcpo_lub_is_least_ub (directed_set_from_basis x))
             (is_least_upperbound_basis x)).
  Qed.

  Definition le_approximating_basis_lub (x : X)
    : x ⊑ dcpo_lub (directed_set_from_basis x) :=
    eq_to_le_dcpo (approximating_basis_lub x)^.

  Example basis_below_map_le (x : X) (b : basis_below_element B x)
    : basis_below_map B x b ⊑ x := way_below_le (basis_below_way_below b).

End BasisAccessors.

(** * 3. Bases versus continuity structures *)

Section BasisContinuity.

  Context `{Funext} {X : DCPO}.

  Definition continuous_struct_from_basis (B : dcpo_basis X)
    : continuous_dcpo_struct X :=
    fun x => (directed_set_from_basis B x;
              (fun i => basis_below_way_below i, is_least_upperbound_basis B x)).

  (** Every element of a continuous DCPO is a basis element, given a
      small copy [wb] of the way-below relation. *)
  Definition basis_data_from_continuous_struct (CX : continuous_dcpo_struct X)
      (wb : X -> X -> Type) (e : forall x y, wb x y <~> (x ≪ y))
    : dcpo_basis_data X :=
    Build_dcpo_basis_data X idmap wb e.

  Lemma basis_laws_from_continuous_struct (CX : continuous_dcpo_struct X)
      (wb : X -> X -> Type) (e : forall x y, wb x y <~> (x ≪ y))
    : dcpo_basis_laws (basis_data_from_continuous_struct CX wb e).
  Proof.
    intro x. split.
    - split.
      + refine (Trunc_rec _ (nullary_interpolation CX x)). intros [y p].
        exact (tr (y; (e y x)^-1 p)).
      + intros [i p] [j q].
        refine (Trunc_rec _ (binary_interpolation CX (e i x p) (e j x q))).
        intros [z [[p1 p2] p3]].
        exact (tr ((z; (e z x)^-1 p3); (way_below_le p1, way_below_le p2))).
    - split.
      + intros [i p]. exact (way_below_le (e i x p)).
      + intros y Hy.
        apply (continuous_approx_le_to_le CX). intro i.
        exact (Hy (ds_map (approximating_family CX x) i;
                   (e _ x)^-1 (approximating_family_way_below CX x i))).
  Qed.

  Definition basis_from_continuous_struct (CX : continuous_dcpo_struct X)
      (wb : X -> X -> Type) (e : forall x y, wb x y <~> (x ≪ y))
    : dcpo_basis X :=
    Build_dcpo_basis _ (basis_laws_from_continuous_struct CX wb e).

End BasisContinuity.

Section BasisProperties.

  Context `{Funext} {X : DCPO} (B : dcpo_basis X).

  Let CX : continuous_dcpo_struct X := continuous_struct_from_basis B.

  (** * 4. The order through basis approximants *)

  Lemma dcpo_basis_le_via_approximation_from {x y : X}
      (p : forall z : B, B z ≪ x -> B z ≪ y)
    : x ⊑ y.
  Proof.
    refine (transitivity (le_approximating_basis_lub B x) _).
    apply dcpo_lub_le. intros [i q]. exact (way_below_le (p i (basis_wb_to q))).
  Qed.

  Definition dcpo_basis_le_via_approximation (x y : X)
    : (x ⊑ y) <~> (forall z : B, B z ≪ x -> B z ≪ y) :=
    equiv_iff_hprop
      (fun p z q => trans_way_below_le q p)
      dcpo_basis_le_via_approximation_from.

  (** * 5. Interpolation in the basis *)

  Lemma basis_nullary_interpolation (x : X) : merely { i : B & B i ≪ x }.
  Proof.
    refine (Trunc_rec _ (nullary_interpolation CX x)). intros [y p].
    refine (Trunc_rec _ (ds_inhabited (directed_set_from_basis B y))). intros [i q].
    exact (tr (i; trans_way_below (basis_wb_to q) p)).
  Qed.

  Lemma basis_unary_interpolation {x y : X} (p : x ≪ y)
    : merely { i : B & (x ≪ B i) * (B i ≪ y) }.
  Proof.
    refine (Trunc_rec _ (unary_interpolation CX p)). intros [z [q1 q2]].
    refine (Trunc_rec _ (q2 (directed_set_from_basis B y)
                            (le_approximating_basis_lub B y))).
    intros [[i s1] s2].
    exact (tr (i; (trans_way_below_le q1 s2, basis_wb_to s1))).
  Qed.

  Lemma basis_binary_interpolation {x1 x2 y : X} (p1 : x1 ≪ y) (p2 : x2 ≪ y)
    : merely { i : B & ((x1 ≪ B i) * (x2 ≪ B i)) * (B i ≪ y) }.
  Proof.
    refine (Trunc_rec _ (binary_interpolation CX p1 p2)). intros [z [[q1 q2] q3]].
    refine (Trunc_rec _ (basis_unary_interpolation q3)). intros [i [r1 r2]].
    exact (tr (i; ((trans_way_below q1 r1, trans_way_below q2 r1), r2))).
  Qed.

End BasisProperties.
