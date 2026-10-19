(** Topological spaces. The opens of a type [X] are an operation
    class [Open X], a predicate on the subsets [X -> HProp] of
    Hierarchy/Subsets; [IsTopology X] asks that being open is a
    proposition, that the union of any type-indexed family of opens is
    open, and that the whole space and the meet of two opens are open;
    under Funext this is a proposition. The record [TopologicalSpace]
    bundles a carrier with its opens. From the laws: finite meets of
    opens are open, and under Univalence the empty subset, binary joins,
    and any subset with the same members as an open are open. An open
    is a neighbourhood of each of its points, and a subset covered by
    opens inside it is open. A map is continuous when the
    preimage of every open is open; identities, composites and, under
    Univalence, constant maps are continuous. Every type carries the
    discrete topology, in which every subset is open, and the
    indiscrete one, whose opens are the subsets that hold everywhere
    once they hold somewhere; maps out of the first and into the second
    are continuous.

    Translated from UniMath Topology.Topology (Catherine Lelay,
    sections Open, Topology_pty and Neighborhood: [isSetOfOpen],
    [isOpen_hfalse], [isOpen_htrue], [isOpen_and], [isOpen_or],
    [isOpen_finite_intersection], [neighborhood]) into the
    Coq-HoTT foundation. Unions are over type-indexed families, where
    upstream takes the union of a predicate on subsets, which is one
    universe up and needs resizing; continuity is by preimages, where
    upstream defines it by limits along filters (section 12's filters
    row).

    Contents:
    1. Opens and topologies
    2. Consequences of the laws
    3. Neighbourhoods
    4. Continuous maps
    5. The discrete and indiscrete topologies

    Layer: Topology.
    Dependencies: Hierarchy Operations, Notations, HPropLattice,
    CompleteLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.

Local Open Scope hierarchy_scope.

(** * 1. Opens and topologies *)

Class Open (X : Type) := is_open : (X -> HProp) -> Type.

Class IsTopology (X : Type) `{Open X} := {
  open_hprop :: forall U : X -> HProp, IsHProp (is_open U) ;
  open_sup : forall (I : Type) (U : I -> X -> HProp), (forall i, is_open (U i)) -> is_open (sup U) ;
  open_top : is_open ⊤ ;
  open_meet : forall U V : X -> HProp, is_open U -> is_open V -> is_open (U ⊓ V) }.

Global Instance ishprop_istopology `{Funext} (X : Type) `{Open X} : IsHProp (IsTopology X).
Proof.
  apply hprop_allpath. intros [h1 s1 t1 m1] [h2 s2 t2 m2].
  destruct (path_ishprop h1 h2), (path_ishprop s1 s2), (path_ishprop t1 t2),
    (path_ishprop m1 m2).
  reflexivity.
Qed.

Record TopologicalSpace := {
  space_carrier :> Type ;
  space_open :: Open space_carrier ;
  space_is_topology :: IsTopology space_carrier }.

(** The meet of finitely many subsets. *)

Fixpoint meet_fin {X : Type} (n : nat) : (Fin n -> X -> HProp) -> X -> HProp
  := match n with
     | O => fun _ => ⊤
     | S n => fun U => meet_fin n (fun i => U (inl i)) ⊓ U (inr tt)
     end.

Example meet_fin_two {X : Type} (U : Fin 2 -> X -> HProp)
  : meet_fin 2 U = (⊤ ⊓ U (inl (inr tt))) ⊓ U (inr tt) := idpath.

Lemma meet_fin_proj {X : Type} (n : nat) (U : Fin n -> X -> HProp) (x : X) (m : meet_fin n U x)
  (i : Fin n)
  : U i x.
Proof.
  induction n as [| n IH]; [destruct i |].
  destruct i as [i | []].
  - exact (IH (fun j => U (inl j)) (fst m) i).
  - exact (snd m).
Qed.

Section Laws.

  Context {X : Type} `{IsTopology X}.

  (** * 2. Consequences of the laws *)

  Lemma open_meet_fin (n : nat) (U : Fin n -> X -> HProp) (h : forall i, is_open (U i))
    : is_open (meet_fin n U).
  Proof.
    induction n as [| n IH].
    - exact open_top.
    - exact (open_meet _ _ (IH _ (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Context `{Univalence}.

  Lemma open_ext (U V : X -> HProp) (p : subset U V) (q : subset V U) (oU : is_open U)
    : is_open V.
  Proof. exact (transport is_open (path_subset U V p q) oU). Qed.

  Lemma open_bot : is_open ⊥.
  Proof.
    refine (transport is_open (path_sup_empty (fun e : Empty => match e with end)) _).
    apply open_sup; intros [].
  Qed.

  Lemma open_join (U V : X -> HProp) (oU : is_open U) (oV : is_open V) : is_open (U ⊔ V).
  Proof.
    refine (transport is_open (path_sup_bool U V) _).
    apply open_sup; intros [|]; assumption.
  Qed.

  (** * 3. Neighbourhoods *)

  Definition neighborhood (x : X) (P : X -> HProp) : Type
    := merely {U : X -> HProp & (is_open U * U x * subset U P)%type}.

  Definition open_neighborhood (U : X -> HProp) (oU : is_open U) (x : X) (u : U x)
    : neighborhood x U
    := tr (U; (oU, u, subset_refl U)).

  (** A subset covered by a family of opens inside it is open. That a
      subset which is a neighbourhood of each of its points is open
      would need the union of the opens inside it, a family indexed by
      subsets and so one universe up; upstream's [neighborhood_isOpen]
      has it by resizing, and Interior proves it under [PropResizing]. *)

  Theorem open_of_cover (U : X -> HProp) {I : Type} (V : I -> X -> HProp)
    (oV : forall i, is_open (V i)) (sV : forall i, subset (V i) U)
    (c : forall x, U x -> merely {i : I & V i x})
    : is_open U.
  Proof.
    exact (open_ext (sup V) U (subset_sup_least V U sV) c (open_sup _ V oV)).
  Qed.

End Laws.

(** * 4. Continuous maps *)

Class IsContinuous {X Y : Type} `{Open X, Open Y} (f : X -> Y)
  := continuous_preimage : forall V, is_open V -> is_open (preimage f V).

Section Continuous.

  Context {X Y Z : Type} `{Open X, Open Y, Open Z}.

  Global Instance continuous_idmap : IsContinuous (idmap : X -> X) := fun V oV => oV.

  Global Instance continuous_compose (f : X -> Y) (g : Y -> Z) `{!IsContinuous f}
    `{!IsContinuous g}
    : IsContinuous (g o f)
    := fun W oW => continuous_preimage (f := f) _ (continuous_preimage (f := g) W oW).

  Lemma continuous_const `{Univalence} `{!IsTopology X} (y : Y)
    : IsContinuous (fun _ : X => y).
  Proof.
    intros V _.
    refine (open_ext (sup (fun _ : V y => ⊤)) _ _ _ (open_sup _ _ (fun _ => open_top))).
    - apply subset_sup_least. intros v x _. exact v.
    - intros x v. exact (tr (v; tt)).
  Qed.

End Continuous.

(** * 5. The discrete and indiscrete topologies *)

Section Examples.

  Context (X : Type).

  Definition open_discrete : Open X := fun _ => Unit.

  Definition istopology_discrete : @IsTopology X open_discrete.
  Proof. snapply Build_IsTopology; intros; exact _ || exact tt. Defined.

  Definition discrete_space : TopologicalSpace
    := Build_TopologicalSpace X open_discrete istopology_discrete.

  Definition open_indiscrete : Open X := fun U => forall x y, U x -> U y.

  Definition istopology_indiscrete `{Funext} : @IsTopology X open_indiscrete.
  Proof.
    snapply Build_IsTopology.
    - intro U. unfold is_open, open_indiscrete. exact _.
    - intros I U h x y s. strip_truncations. destruct s as [i u]. exact (tr (i; h i x y u)).
    - intros x y _. exact tt.
    - intros U V oU oV x y [u v]. exact (oU x y u, oV x y v).
  Defined.

  (** Every map out of a discrete space is continuous, and under
      Univalence so is every map from a space into an indiscrete one:
      the preimage of an open holds everywhere once it holds at one
      point, so it is the union of [⊤] over its points. *)

  Definition continuous_from_discrete {Y : Type} `{Open Y} (f : X -> Y)
    : @IsContinuous X Y open_discrete _ f
    := fun _ _ => tt.

  Lemma continuous_to_indiscrete `{Univalence} {Y : Type} `{IsTopology Y} (f : Y -> X)
    : @IsContinuous Y X _ open_indiscrete f.
  Proof.
    intros V oV.
    refine (open_of_cover _ (fun _ : {y : Y & V (f y)} => ⊤) (fun _ => open_top) _ _).
    - intros [y v] x _. exact (oV (f y) (f x) v).
    - intros x v. exact (tr ((x; v); tt)).
  Qed.

End Examples.

Example open_discrete_bool : @is_open Bool (open_discrete Bool) ⊥ = Unit := idpath.

Example open_indiscrete_bool
  : @is_open Bool (open_indiscrete Bool) ⊤ = forall x y : Bool, Unit -> Unit := idpath.
