(** The rounded ideal completion of an abstract basis: its ideals,
    ordered by inclusion, form a continuous DCPO whose basis is the
    principal ideals.

    Translated from UniMath.OrderTheory.DCPOs.Examples.IdealCompletion
    (Niels van der Weide), section 4, into the Coq-HoTT foundation.
    Upstream resizes: its ideals are predicates into the lowest
    universe of propositions.  Here an ideal is a predicate
    [B -> HProp], one universe above [B], with no resizing: the
    completion is the sub-DCPO of [DepProductDCPO]'s [subtype_pdcpo B],
    whose directed suprema are unions indexed in any universe, as de
    Jong's thesis (Section 4.10) builds it.  A [dcpo_basis] here
    carries a small relation equivalent to way-below
    ([DCPOBasis.v]); for the principal ideals it is
    [ideal_basis_wb], read off [way_below_ideal_iff], which is
    upstream's characterisation of way-below.

    Contents:
    1. Directed unions of ideals are ideals; the DCPO
       [ideal_completion]; principal ideals
    2. Every ideal the supremum of the principal ideals below it
    3. Way-below in the completion [way_below_ideal_iff]
    4. The basis of principal ideals; the completion is continuous

    Layer: OrderTheory.
    Dependencies: AbstractBasis, Preorders, DirectedSets, DCPOs,
    WayBelow, SubDCPO, DepProductDCPO, HPropDCPO, DCPOBasis,
    ContinuousDCPO, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import Preorders DirectedSets DCPOs WayBelow SubDCPO
  DepProductDCPO HPropDCPO DCPOBasis ContinuousDCPO AbstractBasis.

Local Open Scope dcpo_scope.

Section IdealCompletion.

  Context `{Univalence} {B : Type} (R : Relation B) `{!IsAbstractBasis R}.

  (** * 1. The DCPO of ideals *)

  (** Membership in a directed union is mere membership in one of the
      family's sets, by conversion. *)
  Lemma isideal_dcpo_lub (D : DirectedSet (dcpo_rel (subtype_pdcpo B)))
      (HD : forall i, is_ideal R (ds_map D i))
    : is_ideal R (dcpo_lub D).
  Proof.
    constructor.
    - refine (Trunc_rec _ (ds_inhabited D)). intro i.
      refine (Trunc_functor _ _ (ideal_inhabited (HD i))). intros [b p].
      exact (b; tr (i; p)).
    - intros a1 a2. refine (Trunc_rec _). intros [i1 p1].
      refine (Trunc_rec _). intros [i2 p2].
      refine (Trunc_rec _ (ds_upper D i1 i2)). intros [k [q1 q2]].
      refine (Trunc_functor _ _ (ideal_directed (HD k) (q1 a1 p1) (q2 a2 p2))).
      intros [b [[Pb r1] r2]]. exact (b; ((tr (k; Pb), r1), r2)).
    - intros a b. refine (Trunc_rec _). intros [i p] q.
      exact (tr (i; ideal_lower (HD i) p q)).
  Qed.

  Definition ideal_completion : DCPO :=
    sub_dcpo (subtype_pdcpo B) (is_ideal R) isideal_dcpo_lub.

  Definition in_ideal (b : B) (I : ideal_completion) : HProp := I.1 b.

  Definition ideal_isideal (I : ideal_completion) : IsBasisIdeal R I.1 := I.2.

  (** The order is inclusion. *)
  Example ideal_completion_le (I J : ideal_completion)
    : (I ⊑ J) = (forall b : B, in_ideal b I -> in_ideal b J).
  Proof.
    reflexivity.
  Qed.

  Definition principal_ideal (b : B) : ideal_completion :=
    (principal_subset R b; isideal_principal_subset R b).

  Example in_principal_ideal (a b : B)
    : in_ideal a (principal_ideal b) = Build_HProp (R a b).
  Proof.
    reflexivity.
  Qed.

  Definition principal_ideal_monotone {b1 b2 : B} (p : R b1 b2)
    : principal_ideal b1 ⊑ principal_ideal b2
    := fun a q => transitivity q p.

  (** The principal ideal of an element of [I] is below [I]. *)
  Definition principal_ideal_le {I : ideal_completion} {b : B} (Hb : in_ideal b I)
    : principal_ideal b ⊑ I
    := fun a q => ideal_lower (ideal_isideal I) Hb q.

  (** * 2. Every ideal is the supremum of the principal ideals below it *)

  Lemma is_directed_below_ideal (I : ideal_completion)
    : is_directed (dcpo_rel ideal_completion)
        (fun b : { b : B & in_ideal b I } => principal_ideal b.1).
  Proof.
    split.
    - exact (ideal_inhabited (ideal_isideal I)).
    - intros [b1 p1] [b2 p2].
      refine (Trunc_functor _ _ (ideal_directed (ideal_isideal I) p1 p2)).
      intros [t [[Pt r1] r2]].
      exact ((t; Pt); (principal_ideal_monotone r1, principal_ideal_monotone r2)).
  Qed.

  Definition below_ideal_directed_set (I : ideal_completion)
    : DirectedSet (dcpo_rel ideal_completion)
    := Build_DirectedSet _ _ (is_directed_below_ideal I).

  Lemma ideal_le_lub_below (I : ideal_completion)
    : I ⊑ dcpo_lub (below_ideal_directed_set I).
  Proof.
    intros a Ha.
    refine (Trunc_functor _ _ (ideal_rounded R (ideal_isideal I) Ha)).
    intros [b [p Pb]]. exact ((b; Pb); p).
  Qed.

  Lemma lub_below_le_ideal (I : ideal_completion)
    : dcpo_lub (below_ideal_directed_set I) ⊑ I.
  Proof.
    apply dcpo_lub_le. intros [b Pb]. exact (principal_ideal_le Pb).
  Qed.

  Lemma ideal_eq_lub_below (I : ideal_completion)
    : I = dcpo_lub (below_ideal_directed_set I).
  Proof.
    exact (dcpo_antisymm _ _ _ (ideal_le_lub_below I) (lub_below_le_ideal I)).
  Qed.

  (** * 3. Way-below in the completion *)

  Lemma principal_ideal_way_below {I : ideal_completion} {b : B} (Hb : in_ideal b I)
    : principal_ideal b ≪ I.
  Proof.
    intros D HD.
    refine (Trunc_functor _ _ (HD b Hb)). intros [i p].
    exact (i; fun a q => ideal_lower (ideal_isideal (ds_map D i)) p q).
  Qed.

  Lemma from_way_below_ideal {I J : ideal_completion} (p : I ≪ J)
    : merely { c : B & in_ideal c J * (I ⊑ principal_ideal c) }.
  Proof.
    refine (Trunc_functor _ _ (p (below_ideal_directed_set J) (ideal_le_lub_below J))).
    intros [[c Pc] q]. exact (c; (Pc, q)).
  Qed.

  Lemma to_way_below_ideal {I J : ideal_completion} {c : B}
      (Pc : in_ideal c J) (q : I ⊑ principal_ideal c)
    : I ≪ J.
  Proof.
    exact (trans_le_way_below q (principal_ideal_way_below Pc)).
  Qed.

  (** [I] is way-below [J] exactly when it lies inside a principal
      ideal of an element of [J]. *)
  Theorem way_below_ideal_iff (I J : ideal_completion)
    : I ≪ J <~> merely { c : B & in_ideal c J * (I ⊑ principal_ideal c) }.
  Proof.
    apply equiv_iff_hprop.
    - exact from_way_below_ideal.
    - refine (Trunc_rec _). intros [c [Pc q]]. exact (to_way_below_ideal Pc q).
  Qed.

  (** * 4. The basis of principal ideals *)

  (** The small relation equivalent to [principal_ideal b ≪ I]. *)
  Definition ideal_basis_wb (b : B) (I : ideal_completion) : Type :=
    merely { c : B & in_ideal c I * (principal_ideal b ⊑ principal_ideal c) }.

  (** An element of [I] is way-below it in the basis, through itself. *)
  Definition ideal_basis_wb_in {b : B} {I : ideal_completion} (Pb : in_ideal b I)
    : ideal_basis_wb b I
    := tr (b; (Pb, fun a q => q)).

  Definition ideal_completion_basis_data : dcpo_basis_data ideal_completion :=
    Build_dcpo_basis_data B principal_ideal ideal_basis_wb
      (fun b I => equiv_inverse (way_below_ideal_iff (principal_ideal b) I)).

  Example ideal_completion_basis_map (b : B)
    : ideal_completion_basis_data b = principal_ideal b.
  Proof.
    reflexivity.
  Qed.

  (** [ideal_basis_wb b I] puts [principal_ideal b] below [I]. *)
  Lemma ideal_basis_wb_le {b : B} {I : ideal_completion} (w : ideal_basis_wb b I)
    : principal_ideal b ⊑ I.
  Proof.
    intros a q. revert w. refine (Trunc_rec _). intros [c [Pc r]].
    exact (principal_ideal_le Pc a (r a q)).
  Qed.

  Lemma ideal_completion_basis_laws
    : dcpo_basis_laws ideal_completion_basis_data.
  Proof.
    intro I. split; [split | split].
    - refine (Trunc_functor _ _ (ideal_inhabited (ideal_isideal I))).
      intros [b Pb]. exact (b; ideal_basis_wb_in Pb).
    - intros [b1 w1] [b2 w2]. refine (Trunc_rec _ w1). intros [c1 [P1 r1]].
      refine (Trunc_rec _ w2). intros [c2 [P2 r2]].
      refine (Trunc_functor _ _ (ideal_directed (ideal_isideal I) P1 P2)).
      intros [t [[Pt s1] s2]].
      exists (t; ideal_basis_wb_in Pt). split.
      + exact (fun a q => principal_ideal_monotone s1 a (r1 a q)).
      + exact (fun a q => principal_ideal_monotone s2 a (r2 a q)).
    - intros [b w]. exact (ideal_basis_wb_le w).
    - intros J HJ a Pa.
      refine (Trunc_rec _ (ideal_rounded R (ideal_isideal I) Pa)). intros [t [p Pt]].
      exact (HJ (t; ideal_basis_wb_in Pt) a p).
  Qed.

  Definition ideal_completion_basis : dcpo_basis ideal_completion :=
    Build_dcpo_basis ideal_completion_basis_data ideal_completion_basis_laws.

  Definition ideal_completion_continuous_struct
    : continuous_dcpo_struct ideal_completion
    := continuous_struct_from_basis ideal_completion_basis.

  (** The rounded ideal completion is a continuous DCPO. *)
  Theorem ideal_completion_is_continuous : is_continuous_dcpo ideal_completion.
  Proof.
    exact (tr ideal_completion_continuous_struct).
  Qed.

End IdealCompletion.
