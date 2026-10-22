(** Subsets of a type as predicates [X -> HProp], with the operations
    of the lattice of propositions taken pointwise: meet, join, top,
    bottom and suprema of type-indexed families. Inclusion is the
    pointwise implication [subset], [preimage f V] is the subset of
    points that [f] sends into [V], under Funext [complement U] is
    the subset of points not in [U], and [subset_carrier U] is the type
    of points of [U], two of them equal when their points are. Under
    Univalence two subsets with the same members are equal, so a
    statement about one subset transports to any subset with the same
    members.

    The suprema are of families indexed by a type, as for [HProp] in
    CompleteLattice; the union of a predicate on subsets would be one
    universe up and need propositional resizing.

    Original over HPropLattice and CompleteLattice; UniMath
    Topology.Prelim ([union], [union_or], [union_hfalse]) for the
    statement list only.

    Contents:
    1. The pointwise operations and inclusion
    2. Inclusion and suprema
    3. Extensionality
    4. Examples

    Layer: Hierarchy.
    Dependencies: Operations, Notations, HPropLattice, CompleteLattice;
    HoTT Basics, Types, Truncations, Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice.

Local Open Scope hierarchy_scope.

(** * 1. The pointwise operations and inclusion *)

Section Operations.

  Context {X : Type}.

  Global Instance meet_subset : Meet (X -> HProp) := fun U V x => U x ⊓ V x.
  Global Instance join_subset : Join (X -> HProp) := fun U V x => U x ⊔ V x.
  Global Instance top_subset : Top (X -> HProp) := fun _ => ⊤.
  Global Instance bot_subset : Bot (X -> HProp) := fun _ => ⊥.
  Global Instance sup_subset : Sup (X -> HProp) := fun I U x => sup (fun i => U i x).

  Definition subset (U V : X -> HProp) : Type := forall x, U x -> V x.

  Definition preimage {Y : Type} (f : X -> Y) (V : Y -> HProp) : X -> HProp
    := fun x => V (f x).

  Definition complement `{Funext} (U : X -> HProp) : X -> HProp
    := fun x => Build_HProp (~ U x).

  (** The carrier of a subset: the points with their membership proofs. *)
  Definition subset_carrier (U : X -> HProp) : Type := { x : X & U x }.

  Definition path_subset_carrier {U : X -> HProp} (u v : subset_carrier U)
    (p : u.1 = v.1) : u = v
    := @path_sigma_hprop X (fun x => U x) _ u v p.

  Example meet_subset_at (U V : X -> HProp) (x : X) : (U ⊓ V) x = Build_HProp (U x * V x)
    := idpath.

  Example sup_subset_at {I : Type} (U : I -> X -> HProp) (x : X)
    : sup U x = Build_HProp (merely {i : I & U i x}) := idpath.

  Example subset_at (U V : X -> HProp) : subset U V = forall x, U x -> V x := idpath.

  Example preimage_at {Y : Type} (f : X -> Y) (V : Y -> HProp) (x : X)
    : preimage f V x = V (f x) := idpath.

  Example complement_at `{Funext} (U : X -> HProp) (x : X)
    : complement U x = Build_HProp (~ U x) := idpath.

  Example subset_carrier_pr1 (U : X -> HProp) (x : X) (u : U x)
    : ((x; u) : subset_carrier U).1 = x := idpath.

  (** * 2. Inclusion and suprema *)

  Definition subset_refl (U : X -> HProp) : subset U U := fun _ u => u.

  Definition subset_trans (U V W : X -> HProp) (p : subset U V) (q : subset V W)
    : subset U W
    := fun x u => q x (p x u).

  Definition subset_meet_l (U V : X -> HProp) : subset (U ⊓ V) U := fun _ => fst.
  Definition subset_meet_r (U V : X -> HProp) : subset (U ⊓ V) V := fun _ => snd.

  Definition subset_meet (U V W : X -> HProp) (p : subset W U) (q : subset W V)
    : subset W (U ⊓ V)
    := fun x w => (p x w, q x w).

  Definition subset_sup_in {I : Type} (U : I -> X -> HProp) (i : I) : subset (U i) (sup U)
    := fun x u => tr (i; u).

  Lemma subset_sup_least {I : Type} (U : I -> X -> HProp) (V : X -> HProp)
    (h : forall i, subset (U i) V)
    : subset (sup U) V.
  Proof.
    intros x s. strip_truncations. destruct s as [i u]. exact (h i x u).
  Qed.

  (** * 3. Extensionality *)

  Lemma path_subset `{Univalence} (U V : X -> HProp) (p : subset U V) (q : subset V U)
    : U = V.
  Proof.
    apply path_forall; intro x. exact (path_iff_hprop (p x) (q x)).
  Qed.

  Lemma path_sup_bool `{Univalence} (U V : X -> HProp)
    : sup (fun b : Bool => if b then U else V) = U ⊔ V.
  Proof.
    apply path_subset.
    - apply subset_sup_least; intros [|] x u; [exact (tr (inl u)) | exact (tr (inr u))].
    - intros x s. strip_truncations. destruct s as [u | v].
      + exact (tr (true; u)).
      + exact (tr (false; v)).
  Qed.

  Lemma path_sup_empty `{Univalence} (U : Empty -> X -> HProp) : sup U = ⊥.
  Proof.
    apply path_subset.
    - apply subset_sup_least; intros [].
    - intros x [].
  Qed.

End Operations.

(** * 4. Examples

    On [Bool], the subset [{true}] is the join of itself with the empty
    subset, and lies in the top subset. *)

Example subset_top_bool : subset (fun b : Bool => Build_HProp (b = true)) ⊤
  := fun _ _ => tt.

Example join_subset_bool : ((fun b : Bool => Build_HProp (b = true)) ⊔ ⊥) true
  := tr (inl idpath).
