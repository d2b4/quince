(** Isomorphic subobjects are equivalent in the preorder. An
    isomorphism [i] between the domains of two subobjects [S] and [T]
    of [c] with [i ; T = S] gives [S ≤ T] (by [i]) and [T ≤ S] (by its
    inverse). With [sub_equiv_iso] of [Logic/Subobject], which goes the
    other way, the pair [S ≤ T], [T ≤ S] is equivalent to such an
    isomorphism ([sub_equiv_iso_equiv], and as a logical equivalence
    [sub_equiv_iff_iso]); both sides are propositions, since a
    factorisation through a monic is unique.

    Original, after UniMath CategoryTheory.Subobjects
    ([make_z_iso_in_Subobjectscategory]), by Tomi Pannila and Anders
    Mörtberg, at commit 5ed6c6b707c5: there an isomorphism of domains
    commuting with the monics gives an isomorphism in the category of
    subobjects. Here subobjects form a preorder ([subobject_preorder]),
    so the isomorphism in it is the pair of inequalities.

    Contents:
    1. An isomorphism of domains gives both inequalities
    2. The equivalence

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Iso.
From Quince.Logic Require Import Subobject.
Local Open Scope hierarchy_scope.

Section SubIso.

  Context {C : PreCategory} {c : C}.

  (** An isomorphism of domains commuting with the monics. *)
  Definition SubIso (S T : Subobject c) : Type
    := {i : Iso (sub_dom S) (sub_dom T) & cat_comp (iso_mor i) (sub_mor T) = sub_mor S}.

  (** * 1. An isomorphism of domains gives both inequalities *)

  Definition sub_le_of_iso {S T : Subobject c} (i : SubIso S T) : S ≤ T
    := (iso_mor i.1; i.2).

  Definition sub_ge_of_iso {S T : Subobject c} (i : SubIso S T) : T ≤ S.
  Proof.
    refine (iso_inv (iso_is_iso i.1); _).
    refine (ap (cat_comp _) i.2^ @ assoc _ _ _ @ _).
    exact (ap (fun k => cat_comp k (sub_mor T)) (iso_retr (iso_is_iso i.1)) @ id_left _).
  Defined. (* data: the factorisation is the inverse, computed with *)

  (** * 2. The equivalence *)

  Global Instance ishprop_subiso (S T : Subobject c) : IsHProp (SubIso S T).
  Proof.
    apply hprop_allpath. intros [i p] [j q].
    srapply path_sigma_hprop. apply path_iso. apply (sub_monic T). exact (p @ q^).
  Qed.

  Definition sub_equiv_iso_equiv (S T : Subobject c) : (S ≤ T) * (T ≤ S) <~> SubIso S T
    := equiv_iff_hprop (fun st => sub_equiv_iso (fst st) (snd st))
         (fun i => (sub_le_of_iso i, sub_ge_of_iso i)).

  (** Two subobjects below each other are exactly those with
      isomorphic domains (after [make_z_iso_in_Subobjectscategory]). *)
  Theorem sub_equiv_iff_iso (S T : Subobject c) : (S ≤ T) * (T ≤ S) <-> SubIso S T.
  Proof. exact (equiv_fun (sub_equiv_iso_equiv S T), (sub_equiv_iso_equiv S T)^-1). Qed.

End SubIso.

Example sub_le_of_iso_mor {C : PreCategory} {c : C} {S T : Subobject c} (i : SubIso S T)
  : (sub_le_of_iso i).1 = iso_mor i.1
  := idpath.

Example sub_ge_of_iso_mor {C : PreCategory} {c : C} {S T : Subobject c} (i : SubIso S T)
  : (sub_ge_of_iso i).1 = iso_inv (iso_is_iso i.1)
  := idpath.

(** The isomorphism of domains is recovered from the two inequalities. *)
Example sub_equiv_iso_of_iso {C : PreCategory} {c : C} {S T : Subobject c} (i : SubIso S T)
  : iso_mor (sub_equiv_iso (sub_le_of_iso i) (sub_ge_of_iso i)).1 = iso_mor i.1
  := idpath.

(** The identity is an isomorphism of a subobject with itself. *)
Example subiso_refl {C : PreCategory} {c : C} (S : Subobject c) : SubIso S S
  := (iso_id (sub_dom S); id_left _).

Example sub_equiv_iso_equiv_mor {C : PreCategory} {c : C} {S T : Subobject c}
  (st : S ≤ T) (ts : T ≤ S)
  : iso_mor (sub_equiv_iso_equiv S T (st, ts)).1 = st.1
  := idpath.
