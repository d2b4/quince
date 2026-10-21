(** K-finite subtypes: a subtype of [X] is an [HProp]-valued
    predicate, and it is K-finite when its carrier is. Singletons are
    K-finite; the union of a family of K-finite subtypes indexed by a
    K-finite structure, or merely indexed by a finite type, is
    K-finite; so is a binary union; the K-finite subtypes are bundled
    as the record [KFiniteSubtype], closed under finite unions and
    containing the singletons.

    Translated from UniMath.Combinatorics.KFiniteSubtypes (Michael
    Lindgren) into the Coq-HoTT foundation. Differences: subtypes are
    written as predicates [X -> HProp] with their carrier the sigma
    type, where upstream uses MoreFoundations.Subtypes, since this
    layer may not import OrderTheory's [hsubtype], and unions are the
    suprema and joins of Hierarchy/Subsets; finite choice over
    [Fin n] is proved here, where upstream uses [ischoicebasefiniteset];
    the bundled subtype is a record with named projections.

    Contents:
    1. Subtypes: carriers, singletons, unions
    2. Finite choice
    3. Singletons and unions are K-finite
    4. The record [KFiniteSubtype]
    5. Examples

    Layer: Combinatorics.
    Dependencies: KFiniteTypes; Hierarchy Operations, HPropLattice,
    CompleteLattice, Subsets (unions, since 2026-10-18); HoTT Basics,
    Types, Truncations, Spaces.Nat, Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations HPropLattice CompleteLattice Subsets.
From Quince.Combinatorics Require Import KFiniteTypes.
Local Open Scope nat_scope.

(** * 1. Subtypes *)

Definition sub_carrier {X : Type} (A : X -> HProp) : Type := { x : X & A x }.

Definition path_sub_carrier {X : Type} {A : X -> HProp} (u v : sub_carrier A)
  (p : u.1 = v.1) : u = v
  := @path_sigma_hprop X (fun x => A x) _ u v p.

Definition sub_singleton {X : Type} (x : X) : X -> HProp
  := fun y => Build_HProp (merely (x = y)).

(** Unions are the suprema and joins of Hierarchy/Subsets. *)

Example sup_subset_kfin {X I : Type} (index : I -> X -> HProp) (x : X)
  : sup index x = Build_HProp (merely { i : I & index i x }) := idpath.

(** * 2. Finite choice *)

Definition fin_choice (n : nat)
  : forall P : Fin n -> Type, (forall k, merely (P k)) -> merely (forall k, P k).
Proof.
  induction n as [| n IH]; intros P h.
  - exact (tr (fun k => Empty_rec k)).
  - pose proof (IH (fun k => P (inl k)) (fun k => h (inl k))) as g.
    pose proof (h (inr tt)) as p. strip_truncations.
    exact (tr (fun k => match k with inl k => g k | inr tt => p end)).
Defined. (* data: its value is computed with *)

Definition finite_choice_merely {I : Type} `{Finite I} (P : I -> Type)
  (h : forall i, merely (P i)) : merely (forall i, P i).
Proof.
  pose proof (merely_equiv_fin I) as e. strip_truncations.
  pose proof (fin_choice _ (fun k => P (e^-1 k)) (fun k => h (e^-1 k))) as g.
  strip_truncations.
  exact (tr (fun i => eissect e i # g (e i))).
Defined. (* data: its value is computed with *)

(** * 3. Singletons and unions are K-finite *)

Definition kfin_singleton {X : Type} (x : X) : KFinStruct (sub_carrier (sub_singleton x)).
Proof.
  refine (Build_KFinStruct 1 (fun _ => (x; tr idpath)) (kfin_surj := _)).
  apply BuildIsSurjection. intros [y h].
  strip_truncations. exact (tr (inr tt; path_sub_carrier (A := sub_singleton x) (x; tr idpath) (y; tr h) h)).
Defined. (* data: its value is computed with *)

Definition iskfinite_singleton {X : Type} (x : X)
  : IsKFinite (sub_carrier (sub_singleton x))
  := tr (kfin_singleton x).

Definition indexed_carrier_to_union {X I : Type} (index : I -> X -> HProp)
  (s : { i : I & sub_carrier (index i) }) : sub_carrier (sup index)
  := (s.2.1; tr (s.1; s.2.2)).

Global Instance issurj_indexed_carrier_to_union {X I : Type} (index : I -> X -> HProp)
  : IsSurjection (indexed_carrier_to_union index).
Proof.
  apply BuildIsSurjection. intros [x h]. strip_truncations. destruct h as [i hi].
  refine (tr ((i; (x; hi)); _)). apply path_sub_carrier. reflexivity.
Qed.

Definition reindex_carrier_union {X I J : Type} (index : I -> X -> HProp) (g : J -> I)
  (s : sub_carrier (sup (fun j => index (g j)))) : sub_carrier (sup index)
  := (s.1; Trunc_functor (-1)
             (fun t : { j : J & index (g j) s.1 } => (g t.1; t.2) : { i : I & index i s.1 })
             s.2).

Global Instance issurj_reindex_carrier_union {X I J : Type} (index : I -> X -> HProp)
  (g : J -> I) `{IsSurjection g} : IsSurjection (reindex_carrier_union index g).
Proof.
  apply BuildIsSurjection. intros [x h]. strip_truncations. destruct h as [i hi].
  pose proof (surj_hfiber g i) as t. strip_truncations. destruct t as [j p].
  refine (tr ((x; tr (j; transport (fun i => index i x) p^ hi)); _)).
  apply path_sub_carrier. reflexivity.
Qed.

(** The union of a family indexed by a K-structure. *)
Definition kfin_union {X I : Type} (index : I -> X -> HProp) (g : KFinStruct I)
  (index_finite : forall i, KFinStruct (sub_carrier (index i)))
  : KFinStruct (sub_carrier (sup index))
  := kfin_from_surjection (reindex_carrier_union index (kfin_map g))
       (kfin_from_surjection (indexed_carrier_to_union (fun k => index (kfin_map g k)))
          (kfin_sigma_fin _ (fun k => index_finite (kfin_map g k)))).

(** The union of finitely many K-finite subtypes. *)
Definition iskfinite_union {X I : Type} `{Finite I} (index : I -> X -> HProp)
  (index_finite : forall i, IsKFinite (sub_carrier (index i)))
  : IsKFinite (sub_carrier (sup index)).
Proof.
  pose proof (finite_choice_merely _ index_finite) as h.
  pose proof (iskfinite_finite I) as g. strip_truncations.
  exact (tr (kfin_union index g h)).
Defined. (* data: its value is computed with *)

Definition sum_carrier_to_binary_union {X : Type} (A B : X -> HProp)
  (s : sub_carrier A + sub_carrier B) : sub_carrier (join A B)
  := match s with
     | inl a => (a.1; tr (inl a.2))
     | inr b => (b.1; tr (inr b.2))
     end.

Global Instance issurj_sum_carrier_to_binary_union {X : Type} (A B : X -> HProp)
  : IsSurjection (sum_carrier_to_binary_union A B).
Proof.
  apply BuildIsSurjection. intros [x h]. strip_truncations. destruct h as [a | b].
  - refine (tr (inl (x; a); _)). apply path_sub_carrier. reflexivity.
  - refine (tr (inr (x; b); _)). apply path_sub_carrier. reflexivity.
Qed.

Definition kfin_binary_union {X : Type} (A B : X -> HProp)
  (fA : KFinStruct (sub_carrier A)) (fB : KFinStruct (sub_carrier B))
  : KFinStruct (sub_carrier (join A B))
  := kfin_from_surjection (sum_carrier_to_binary_union A B) (kfin_sum fA fB).

Definition iskfinite_binary_union {X : Type} (A B : X -> HProp)
  (hA : IsKFinite (sub_carrier A)) (hB : IsKFinite (sub_carrier B))
  : IsKFinite (sub_carrier (join A B))
  := iskfinite_from_surjection (sum_carrier_to_binary_union A B) (iskfinite_sum hA hB).

(** * 4. The record [KFiniteSubtype] *)

Record KFiniteSubtype (X : Type) := Build_KFiniteSubtype {
  kfs_pred :> X -> HProp ;
  kfs_finite : IsKFinite (sub_carrier kfs_pred) }.

Arguments Build_KFiniteSubtype {X} kfs_pred kfs_finite.
Arguments kfs_pred {X} _ _.
Arguments kfs_finite {X} _.

Definition kfinite_subtype_union {X I : Type} `{Finite I} (index : I -> KFiniteSubtype X)
  : KFiniteSubtype X
  := Build_KFiniteSubtype (sup (fun i => kfs_pred (index i)))
       (iskfinite_union (fun i => kfs_pred (index i)) (fun i => kfs_finite (index i))).

Definition kfinite_subtype_singleton {X : Type} (x : X) : KFiniteSubtype X
  := Build_KFiniteSubtype (sub_singleton x) (iskfinite_singleton x).

(** * 5. Examples *)

Example kfin_singleton_card (x : Bool) : kfin_card (kfin_singleton x) = 1 := idpath.

Example kfin_singleton_map (x : Bool) : (kfin_map (kfin_singleton x) fin_last).1 = x
  := idpath.

Example kfinite_subtype_singleton_mem : kfinite_subtype_singleton true true
  := tr idpath.

(** The binary union of the two singletons of [Bool] is counted by two. *)
Example kfin_binary_union_card
  : kfin_card (kfin_binary_union _ _ (kfin_singleton true) (kfin_singleton false)) = 2
  := idpath.

Example kfin_union_card
  : kfin_card (kfin_union (I := Bool) sub_singleton kfin_bool kfin_singleton) = 2
  := idpath.

Example fin_choice_unit : merely (forall k : Fin 2, Unit)
  := fin_choice 2 (fun _ => Unit) (fun _ => tr tt).
