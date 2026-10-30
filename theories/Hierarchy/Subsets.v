(** Subsets of a type as predicates [X -> HProp], with the operations
    of the lattice of propositions taken pointwise: meet, join, top,
    bottom, suprema of type-indexed families, and the finite union
    [union_upto U n] of a sequence up to [n]. Inclusion is the
    pointwise implication [subset], [preimage f V] is the subset of
    points that [f] sends into [V], under Funext [complement U] is
    the subset of points not in [U], [singleton x] is the subset
    [{y | x = y}] of a set, and [subset_carrier U] is the type
    of points of [U], two of them equal when their points are. Under
    Univalence two subsets with the same members are equal, so a
    statement about one subset transports to any subset with the same
    members, and the subsets form a distributive complete lattice, each
    law holding pointwise; its order is inclusion, and meet distributes
    over suprema.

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
    4. The lattice of subsets
    5. Examples

    Layer: Hierarchy.
    Dependencies: Operations, Notations, Lattice, LatticeOrder,
    BoundedLattice, DistributiveLattice, HPropLattice, CompleteLattice;
    HoTT Basics, Types, Truncations, Universes.TruncType,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Lattice LatticeOrder BoundedLattice
  DistributiveLattice HPropLattice CompleteLattice.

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

  (** The singleton [{y | x = y}] of a point of a set. *)
  Definition singleton `{IsHSet X} (x : X) : X -> HProp := fun y => Build_HProp (x = y).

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

  Example singleton_self `{IsHSet X} (x : X) : singleton x x := idpath.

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

  (** [U 0 ⊔ ... ⊔ U n], the finite union of a sequence up to [n]. *)
  Fixpoint union_upto (U : nat -> X -> HProp) (n : nat) : X -> HProp
    := match n with O => U O | S k => union_upto U k ⊔ U (S k) end.

  Example union_upto_succ (U : nat -> X -> HProp) (k : nat)
    : union_upto U (S k) = union_upto U k ⊔ U (S k) := idpath.

  Definition subset_union_upto_in (U : nat -> X -> HProp) (n : nat)
    : subset (U n) (union_upto U n)
    := match n with O => fun _ u => u | S k => fun _ u => tr (inr u) end.

  Lemma subset_union_upto_sup (U : nat -> X -> HProp) (n : nat)
    : subset (union_upto U n) (sup U).
  Proof.
    induction n as [| n IH]; intros x w; [exact (tr (O; w)) |].
    strip_truncations. destruct w as [w | u]; [exact (IH x w) | exact (tr (S n; u))].
  Qed.

  (** A point of [union_upto U n] lies in some [U k] with [k <= n]. *)
  Lemma union_upto_member (U : nat -> X -> HProp) (n : nat) (x : X) (w : union_upto U n x)
    : merely {k : nat & ((k <= n)%nat * U k x)%type}.
  Proof.
    revert w. induction n as [| n IH]; intro w.
    - exact (tr (0%nat; (leq_refl 0, w))).
    - cbn in w. strip_truncations. destruct w as [w | u].
      + exact (Trunc_functor (-1) (fun s => (s.1; (leq_succ_r (fst s.2), snd s.2))) (IH w)).
      + exact (tr (S n; (leq_refl _, u))).
  Qed.

  Lemma union_upto_mono (U : nat -> X -> HProp) (n N : nat) (l : (n <= N)%nat)
    : subset (union_upto U n) (union_upto U N).
  Proof.
    induction l as [| N l IH]; intros x w; [exact w | exact (tr (inl (IH x w)))].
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

  Lemma path_sup_union_upto `{Univalence} (U : nat -> X -> HProp) : sup (union_upto U) = sup U.
  Proof.
    apply path_subset.
    - exact (subset_sup_least _ _ (subset_union_upto_sup U)).
    - apply subset_sup_least; intros n x u. exact (tr (n; subset_union_upto_in U n x u)).
  Qed.

  Lemma path_sup_empty `{Univalence} (U : Empty -> X -> HProp) : sup U = ⊥.
  Proof.
    apply path_subset.
    - apply subset_sup_least; intros [].
    - intros x [].
  Qed.

End Operations.

(** * 4. The lattice of subsets

    The lattice laws hold pointwise in [HProp]; distributivity, the
    suprema and the order are checked on members. *)

Section SubsetLattice.

  Context `{Univalence} {X : Type}.

  Local Ltac pointwise law := intros; apply path_forall; intro; apply law.

  Global Instance islattice_subset : IsLattice (X -> HProp).
  Proof.
    repeat split; try exact _.
    - pointwise meet_assoc.
    - pointwise meet_comm.
    - pointwise meet_idem.
    - pointwise join_assoc.
    - pointwise join_comm.
    - pointwise join_idem.
    - pointwise meet_absorb.
    - pointwise join_absorb.
  Qed.

  Global Instance isboundedlattice_subset : IsBoundedLattice (X -> HProp).
  Proof.
    split; [exact _ | pointwise join_bot_l | pointwise meet_top_l].
  Qed.

  Global Instance isdistributivelattice_subset : IsDistributiveLattice (X -> HProp).
  Proof.
    split; [exact _ |]. intros U V W. apply path_subset; intros x w.
    - destruct w as [u vw]. strip_truncations.
      destruct vw as [v | v]; [exact (tr (inl (u, v))) | exact (tr (inr (u, v)))].
    - strip_truncations. destruct w as [[u v] | [u v]].
      + exact (u, tr (inl v)).
      + exact (u, tr (inr v)).
  Qed.

  (** The lattice order is inclusion. *)
  Definition subset_of_le (U V : X -> HProp) (p : U ≤ V) : subset U V
    := fun x u => snd (transport (fun W : X -> HProp => W x) p^ u).

  Definition le_of_subset (U V : X -> HProp) (p : subset U V) : U ≤ V
    := path_subset (U ⊓ V) U (fun x w => fst w) (fun x u => (u, p x u)).

  Global Instance iscompletelattice_subset : IsCompleteLattice (X -> HProp).
  Proof.
    split; [exact _ | |].
    - intros I U i. apply le_of_subset. exact (subset_sup_in U i).
    - intros I U V h. apply le_of_subset, subset_sup_least.
      intro i. exact (subset_of_le _ _ (h i)).
  Qed.

  (** Meet distributes over suprema. *)
  Lemma path_sup_meet_r {I : Type} (U : I -> X -> HProp) (V : X -> HProp)
    : sup U ⊓ V = sup (fun i => U i ⊓ V).
  Proof.
    apply path_subset; intros x w.
    - destruct w as [u v]. strip_truncations. destruct u as [i u]. exact (tr (i; (u, v))).
    - strip_truncations. destruct w as [i [u v]]. exact (tr (i; u), v).
  Qed.

End SubsetLattice.

(** * 5. Examples

    On [Bool], the subset [{true}] is the join of itself with the empty
    subset, and lies in the top subset. *)

Example subset_top_bool : subset (fun b : Bool => Build_HProp (b = true)) ⊤
  := fun _ _ => tt.

Example join_subset_bool : ((fun b : Bool => Build_HProp (b = true)) ⊔ ⊥) true
  := tr (inl idpath).

(** Under Univalence the lattice order and inclusion pass into each
    other: [{true}] lies below the top subset, and so in it. *)
Example le_subset_top_bool `{Univalence}
  : (fun b : Bool => Build_HProp (b = true)) ≤ ⊤
  := le_of_subset _ ⊤ (fun _ _ => tt).

Example subset_of_le_bool `{Univalence}
  : subset (fun b : Bool => Build_HProp (b = true)) ⊤
  := subset_of_le _ ⊤ le_subset_top_bool.
