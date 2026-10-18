(** Bases of a topology. A family [B : J -> X -> HProp] is a base
    ([IsBase B]) when its members cover [X] and every point of the meet
    of two members lies in a member inside that meet. A base generates
    the topology [open_base B] whose opens are the subsets [U] in which
    every point lies in a member of [B] inside [U]; its members are
    open, and under Univalence every open is the union of the members
    inside it, and the generated topology is the least one in which the
    members are open. A topology has [B] as a base when the members
    are open and cover each open; it is then the generated topology. A
    map into the generated topology is continuous as soon as the
    preimage of every member is open.

    Original over Space; the definitions are the textbook ones
    (Munkres, Topology, section 13), with UniMath Topology.Topology's
    [TopologyGenerated], [TopologyGenerated_included] and
    [TopologyGenerated_smallest] read for the statement shapes only.

    Contents:
    1. Bases and the topology they generate
    2. The generated topology is the least one
    3. Continuity into a generated topology
    4. Examples

    Layer: Topology.
    Dependencies: Space; Hierarchy Operations, Notations, HPropLattice,
    CompleteLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Topology Require Import Space.

Local Open Scope hierarchy_scope.

(** * 1. Bases and the topology they generate *)

Class IsBase {X J : Type} (B : J -> X -> HProp) := {
  base_cover : forall x, merely {j : J & B j x} ;
  base_meet : forall j k x, B j x -> B k x
              -> merely {l : J & (B l x * subset (B l) (B j ⊓ B k))%type} }.

Definition open_base {X J : Type} (B : J -> X -> HProp) : Open X
  := fun U => forall x, U x -> merely {j : J & (B j x * subset (B j) U)%type}.

Example open_base_at {X J : Type} (B : J -> X -> HProp) (U : X -> HProp)
  : @is_open X (open_base B) U = forall x, U x -> merely {j : J & (B j x * subset (B j) U)%type}
  := idpath.

Section Generated.

  Context `{Funext} {X J : Type} (B : J -> X -> HProp).

  Definition istopology_base `{!IsBase B} : @IsTopology X (open_base B).
  Proof.
    snapply Build_IsTopology.
    - intro U. unfold is_open, open_base. exact _.
    - intros I U h x s. strip_truncations. destruct s as [i u].
      pose proof (h i x u) as b. strip_truncations. destruct b as [j [bj sj]].
      exact (tr (j; (bj, fun y w => tr (i; sj y w)))).
    - intros x _. pose proof (base_cover x) as c. strip_truncations. destruct c as [j bj].
      exact (tr (j; (bj, fun _ _ => tt))).
    - intros U V oU oV x [u v].
      pose proof (oU x u) as bu. pose proof (oV x v) as bv. strip_truncations.
      destruct bu as [j [bj sj]], bv as [k [bk sk]].
      pose proof (base_meet j k x bj bk) as m. strip_truncations. destruct m as [l [bl sl]].
      refine (tr (l; (bl, fun y w => _))).
      exact (sj y (fst (sl y w)), sk y (snd (sl y w))).
  Defined.

  Definition open_base_member (j : J) : @is_open X (open_base B) (B j)
    := fun x b => tr (j; (b, subset_refl _)).

  (** Every open of the generated topology is the union of the
      members inside it. *)

  Lemma open_base_union `{Univalence} (U : X -> HProp) (oU : @is_open X (open_base B) U)
    : U = sup (fun j : {j : J & subset (B j) U} => B j.1).
  Proof.
    apply path_subset.
    - intros x u. pose proof (oU x u) as b. strip_truncations. destruct b as [j [bj sj]].
      exact (tr ((j; sj); bj)).
    - apply subset_sup_least. intro j. exact j.2.
  Qed.

  (** * 2. The generated topology is the least one *)

  Theorem open_base_least `{Univalence} (O : Open X) `{!@IsTopology X O}
    (h : forall j, @is_open X O (B j)) (U : X -> HProp) (oU : @is_open X (open_base B) U)
    : @is_open X O U.
  Proof.
    refine (open_of_cover U (fun j : {j : J & subset (B j) U} => B j.1) (fun j => h j.1)
              (fun j => j.2) _).
    intros x u. pose proof (oU x u) as b. strip_truncations. destruct b as [j [bj sj]].
    exact (tr ((j; sj); bj)).
  Qed.

  (** [B] is a base of the topology [O] when its members are open in
      [O] and cover each open of [O]; [O] is then the generated
      topology. *)

  Definition IsBaseOf (O : Open X) : Type
    := (forall j, @is_open X O (B j)) * (forall U, @is_open X O U -> @is_open X (open_base B) U).

  Theorem base_of_iff `{Univalence} (O : Open X) `{!@IsTopology X O} (b : IsBaseOf O)
    (U : X -> HProp)
    : @is_open X O U <-> @is_open X (open_base B) U.
  Proof. exact (snd b U, open_base_least O (fst b) U). Qed.

  (** * 3. Continuity into a generated topology *)

  Theorem continuous_base `{Univalence} {Y : Type} `{IsTopology Y} (f : Y -> X)
    (h : forall j, is_open (preimage f (B j)))
    : @IsContinuous Y X _ (open_base B) f.
  Proof.
    intros V oV.
    refine (open_of_cover _ (fun j : {j : J & subset (B j) V} => preimage f (B j.1))
              (fun j => h j.1) (fun j y b => j.2 (f y) b) _).
    intros y v. pose proof (oV (f y) v) as b. strip_truncations. destruct b as [j [bj sj]].
    exact (tr ((j; sj); bj)).
  Qed.

End Generated.

(** * 4. Examples

    The singletons of a type with decidable paths are a base, and every
    subset is open in the topology they generate, which is therefore
    the discrete one. *)

Section Singletons.

  Context `{Funext} {X : Type} `{DecidablePaths X}.

  Definition singleton (a : X) : X -> HProp := fun x => Build_HProp (x = a).

  Example singleton_at (a x : X) : singleton a x = Build_HProp (x = a) := idpath.

  Global Instance isbase_singleton : IsBase singleton.
  Proof.
    split.
    - intro x. exact (tr (x; idpath)).
    - intros j k x bj bk. refine (tr (x; (idpath, fun y w => _))).
      change (y = x) in w. destruct w. exact (bj, bk).
  Qed.

  Lemma open_singleton_all (U : X -> HProp) : @is_open X (open_base singleton) U.
  Proof.
    intros x u. refine (tr (x; (idpath, fun y w => _))). change (y = x) in w. destruct w.
    exact u.
  Qed.

End Singletons.
