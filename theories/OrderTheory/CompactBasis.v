(** Compact bases: bases all of whose elements are compact.  A compact
    basis is a basis, a basis of compact elements is a compact basis,
    compact bases correspond to algebraic structures, and a map on a
    compact basis extends uniquely to a Scott-continuous map.

    Translated from UniMath.OrderTheory.DCPOs.Basis.CompactBasis
    (Niels van der Weide) into the Coq-HoTT foundation.  A compact
    basis is a record over a type and a map, with the order as the
    small copy of way-below required by DCPOBasis.v; this makes the
    basis laws of the induced basis definitionally the compact basis
    laws.  The compact basis of an algebraic DCPO needs a small copy of
    compactness, for the same universe reason.

    Contents:
    1. Compact bases [compact_basis] and accessors
    2. Every compact basis is a basis
    3. A basis of compact elements is a compact basis
    4. Compact bases versus algebraic structures
    5. Unique extension of maps from a compact basis

    Layer: OrderTheory.
    Dependencies: DirectedSets, DCPOs, WayBelow, ScottContinuous,
    ScottContinuousMaps, ContinuousDCPO, AlgebraicDCPO, DCPOBasis,
    DCPOBasisMaps, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs WayBelow ScottContinuous
  ScottContinuousMaps ContinuousDCPO AlgebraicDCPO DCPOBasis DCPOBasisMaps.

Local Open Scope dcpo_scope.

(** * 1. Compact bases *)

(** The elements of a family below [x]. *)
Definition compact_basis_le_element `{Funext} {X : DCPO} {B : Type}
    (f : B -> X) (x : X) : Type := { b : B & f b ⊑ x }.

Definition compact_basis_le_map `{Funext} {X : DCPO} {B : Type}
    (f : B -> X) (x : X) : compact_basis_le_element f x -> X := fun b => f b.1.

Record compact_basis `{Funext} (X : DCPO) := {
  cbasis_type :> Type ;
  cbasis_map :> cbasis_type -> X ;
  cbasis_compact : forall b, is_compact_el (cbasis_map b) ;
  cbasis_directed : forall x, is_directed (dcpo_rel X) (compact_basis_le_map cbasis_map x) ;
  cbasis_lub : forall x, is_least_upperbound (dcpo_rel X) (compact_basis_le_map cbasis_map x) x
}.

Arguments cbasis_type {_ _} _.
Arguments cbasis_map {_ _} _ _.
Arguments cbasis_compact {_ _} _ _.
Arguments cbasis_directed {_ _} _ _.
Arguments cbasis_lub {_ _} _ _.
Arguments Build_compact_basis {_ _} _ _ _ _ _.

Section CompactBasisAccessors.

  Context `{Funext} {X : DCPO} (B : compact_basis X).

  Definition directed_set_from_compact_basis (x : X) : DirectedSet (dcpo_rel X) :=
    Build_DirectedSet _ _ (cbasis_directed B x).

  Lemma approximating_compact_basis_lub (x : X)
    : dcpo_lub (directed_set_from_compact_basis x) = x.
  Proof.
    exact (eq_lub (dcpo_rel X) (dcpo_antisymm X) (compact_basis_le_map B x)
             (dcpo_lub_is_least_ub (directed_set_from_compact_basis x))
             (cbasis_lub B x)).
  Qed.

  (** Below a compact element, the order is the way-below relation. *)
  Definition compact_basis_wb_equiv (b : B) (x : X) : (B b ⊑ x) <~> (B b ≪ x) :=
    equiv_iff_hprop (compact_el_way_below_le (cbasis_compact B b)) way_below_le.

  (** * 2. Every compact basis is a basis *)

  Definition compact_basis_to_dcpo_basis_data : dcpo_basis_data X :=
    Build_dcpo_basis_data (cbasis_type B) (cbasis_map B)
      (fun b x => B b ⊑ x) compact_basis_wb_equiv.

  Definition compact_basis_to_dcpo_basis_laws
    : dcpo_basis_laws compact_basis_to_dcpo_basis_data :=
    fun x => (cbasis_directed B x, cbasis_lub B x).

  Definition compact_basis_to_dcpo_basis : dcpo_basis X :=
    Build_dcpo_basis _ compact_basis_to_dcpo_basis_laws.

  (** * 4. Compact bases versus algebraic structures *)

  Definition algebraic_struct_from_compact_basis : algebraic_dcpo_struct X :=
    fun x => (directed_set_from_compact_basis x;
              (fun i => cbasis_compact B i.1, cbasis_lub B x)).

End CompactBasisAccessors.

(** * 3. A basis of compact elements is a compact basis *)

Section BasisToCompact.

  Context `{Funext} {X : DCPO} (B : dcpo_basis X)
    (HB : forall b : B, is_compact_el (B b)).

  Lemma is_directed_compact_le (x : X)
    : is_directed (dcpo_rel X) (compact_basis_le_map B x).
  Proof.
    split.
    - refine (Trunc_rec _ (ds_inhabited (directed_set_from_basis B x))).
      intros [b p]. exact (tr (b; way_below_le (basis_wb_to p))).
    - intros [b1 p1] [b2 p2].
      refine (Trunc_rec _ (ds_upper (directed_set_from_basis B x)
                (b1; basis_wb_from (compact_el_way_below_le (HB b1) p1))
                (b2; basis_wb_from (compact_el_way_below_le (HB b2) p2)))).
      intros [[t r1] [r2 r3]].
      exact (tr ((t; way_below_le (basis_wb_to r1)); (r2, r3))).
  Qed.

  Lemma is_lub_compact_le (x : X)
    : is_least_upperbound (dcpo_rel X) (compact_basis_le_map B x) x.
  Proof.
    split.
    - intros [b p]. exact p.
    - intros y Hy. apply (lub_is_least (is_least_upperbound_basis B x)).
      intros [b p]. exact (Hy (b; way_below_le (basis_wb_to p))).
  Qed.

  Definition dcpo_basis_with_compact_to_compact_basis : compact_basis X :=
    Build_compact_basis B B HB is_directed_compact_le is_lub_compact_le.

End BasisToCompact.

(** The compact basis of an algebraic DCPO: all compact elements, given
    a small copy [cmp] of compactness. *)
Section CompactBasisFromAlgebraic.

  Context `{Funext} {X : DCPO} (AX : algebraic_dcpo_struct X)
    (cmp : X -> Type) (e : forall x, cmp x <~> is_compact_el x).

  Let D (x : X) : DirectedSet (dcpo_rel X) := compact_approximating_family AX x.
  Let s (x : X) : x ⊑ dcpo_lub (D x) :=
    eq_to_le_dcpo (compact_approximating_family_lub AX x)^.
  Let el (x : X) (i : ds_index (D x)) : compact_basis_le_element (pr1 : { y : X & cmp y } -> X) x :=
    ((ds_map (D x) i; (e _)^-1 (is_compact_approximating_family AX x i));
     lub_is_ub (compact_approximating_family_is_lub AX x) i).

  Lemma is_directed_compact_elements_le (x : X)
    : is_directed (dcpo_rel X) (compact_basis_le_map (pr1 : { y : X & cmp y } -> X) x).
  Proof.
    split.
    - refine (Trunc_rec _ (ds_inhabited (D x))). intro i. exact (tr (el x i)).
    - intros [[y Hy] p] [[z Hz] q].
      refine (Trunc_rec _ (e y Hy (D x) (transitivity p (s x)))). intros [i ri].
      refine (Trunc_rec _ (e z Hz (D x) (transitivity q (s x)))). intros [j rj].
      refine (Trunc_rec _ (ds_upper (D x) i j)). intros [k [s1 s2]].
      exact (tr (el x k; (transitivity ri s1, transitivity rj s2))).
  Qed.

  Lemma is_lub_compact_elements_le (x : X)
    : is_least_upperbound (dcpo_rel X)
        (compact_basis_le_map (pr1 : { y : X & cmp y } -> X) x) x.
  Proof.
    split.
    - intros [b p]. exact p.
    - intros y Hy. refine (transitivity (s x) _).
      apply dcpo_lub_le. intro i. exact (Hy (el x i)).
  Qed.

  Definition compact_basis_from_algebraic_struct : compact_basis X :=
    Build_compact_basis { y : X & cmp y } pr1 (fun b => e b.1 b.2)
      is_directed_compact_elements_le is_lub_compact_elements_le.

End CompactBasisFromAlgebraic.

(** * 5. Unique extension of maps from a compact basis *)

Section MapsFromCompactBasis.

  Context `{Funext} {X : DCPO} (B : compact_basis X) {Y : DCPO}
    (f : B -> Y) (Hf : forall i1 i2 : B, B i1 ≪ B i2 -> f i1 ⊑ f i2).

  Let CB : dcpo_basis X := compact_basis_to_dcpo_basis B.

  (** On a compact basis the extension restricts to the given map,
      not only up to inequality. *)
  Lemma scm_from_compact_basis_eq (i : B) : scm_from_basis CB f Hf (B i) = f i.
  Proof.
    apply (dcpo_antisymm Y).
    - apply scm_from_basis_le.
    - exact (le_dcpo_lub (map_directed_set_from_basis CB f Hf (B i))
               (i; (reflexivity (B i) : B i ⊑ B i))).
  Qed.

  Lemma scm_from_compact_basis_ump
    : Contr { g : ScottContinuousMap X Y & forall i : B, g (B i) = f i }.
  Proof.
    apply (Build_Contr _ (scm_from_basis CB f Hf; scm_from_compact_basis_eq)).
    intros [g Hg]. apply path_sigma_hprop.
    apply (scm_eq_on_basis CB). intro i.
    exact (scm_from_compact_basis_eq i @ (Hg i)^).
  Qed.

End MapsFromCompactBasis.
