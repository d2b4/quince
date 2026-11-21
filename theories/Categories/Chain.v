(** Chains [X 0 → X 1 → X 2 → ⋯]: diagrams over the graph of the
    natural numbers, with one edge from [n] to [n + 1]. A chain is given
    by its objects and the morphisms between neighbours, and a cocone
    under it by legs commuting with each of those morphisms. A functor
    maps diagrams and cocones; it is ω-cocontinuous when it takes every
    colimit of a chain to a colimit of the mapped chain.

    For an initial object [0] and an endofunctor [F], the initial chain
    is [0 → F 0 → F² 0 → ⋯], its first morphism the one out of [0] and
    each next one [F] of the last.

    Translated from UniMath CategoryTheory.Chains.Chains ([nat_graph],
    [chain], [mapchain], [initChain], [is_omega_cocont]) and
    Limits.Graphs.Diagrams ([mapdiagram]) and Limits.Graphs.Colimits
    ([mapcocone], [preserves_colimit]); Anders Mörtberg and Benedikt Ahrens; into the
    Coq-HoTT foundation, over the records of Categories/Diagram.

    Contents:
    1. Chains
    2. Diagrams and cocones mapped by a functor
    3. The initial chain

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Chains.Chains
    (nat_graph, initChain, is_omega_cocont); Limits.Graphs.Diagrams
    (mapdiagram); Limits.Graphs.Colimits (mapcocone); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 150 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor Terminal Diagram.

(** * 1. Chains *)

Definition nat_graph : PreGraph := Build_PreGraph nat (fun m n => S m = n).

Definition Chain (C : PreCategory) : Type := Diagram nat_graph C.

Definition build_chain {C : PreCategory} (X : nat -> C) (f : forall n, hom (X n) (X (S n)))
  : Chain C
  := Build_Diagram nat_graph C X
       (fun m n e => transport (fun k => hom (X m) (X k)) e (f m)).

Example build_chain_mor {C : PreCategory} (X : nat -> C) (f : forall n, hom (X n) (X (S n)))
  (n : nat) : dmor (build_chain X f) (idpath (S n)) = f n
  := idpath.

(** A cocone under a chain by legs commuting with each step. *)
Definition build_chain_cocone {C : PreCategory} {X : nat -> C}
  {f : forall n, hom (X n) (X (S n))} {c : C} (g : forall n, hom (X n) c)
  (comm : forall n, cat_comp (f n) (g (S n)) = g n)
  : Cocone (build_chain X f) c.
Proof.
  snapply (Build_Cocone nat_graph C (build_chain X f) c g).
  intros m n e. destruct e. exact (comm m).
Defined. (* data: its legs are computed with *)

Example build_chain_cocone_mor {C : PreCategory} {X : nat -> C}
  {f : forall n, hom (X n) (X (S n))} {c : C} (g : forall n, hom (X n) c)
  (comm : forall n, cat_comp (f n) (g (S n)) = g n) (n : nat)
  : cocone_mor (build_chain_cocone g comm) n = g n
  := idpath.

(** * 2. Diagrams and cocones mapped by a functor *)

Definition map_diagram {G : PreGraph} {C D : PreCategory} (F : Functor C D) (d : Diagram G C)
  : Diagram G D
  := Build_Diagram G D (fun v => F (dob d v)) (fun u v e => fmor F (dmor d e)).

Definition map_cocone {G : PreGraph} {C D : PreCategory} (F : Functor C D) {d : Diagram G C}
  {c : C} (K : Cocone d c) : Cocone (map_diagram F d) (F c).
Proof.
  snapply (Build_Cocone G D (map_diagram F d) (F c) (fun v => fmor F (cocone_mor K v))).
  intros u v e. exact ((fmor_comp F _ _)^ @ ap (fmor F) (cocone_comm K e)).
Defined. (* data: its legs are computed with *)

Example map_cocone_mor {G : PreGraph} {C D : PreCategory} (F : Functor C D) {d : Diagram G C}
  {c : C} (K : Cocone d c) (v : vertex G)
  : cocone_mor (map_cocone F K) v = fmor F (cocone_mor K v)
  := idpath.

(** [F] takes colimits of chains to colimits. *)
Definition IsOmegaCocontinuous {C D : PreCategory} (F : Functor C D) : Type
  := forall (d : Chain C) (L : C) (K : Cocone d L),
     IsColimCocone K -> IsColimCocone (map_cocone F K).

(** The identity functor is ω-cocontinuous. *)
Example isomegacocontinuous_identity (C : PreCategory)
  : IsOmegaCocontinuous (functor_identity C)
  := fun d L K h => h.

(** * 3. The initial chain *)

Section InitialChain.

  Context {C : PreCategory} {z : C} (hz : IsInitial z) (F : Functor C C).

  (** [Fⁿ 0]. *)
  Fixpoint iter_obj (n : nat) : C
    := match n with
       | O => z
       | S n => F (iter_obj n)
       end.

  Fixpoint init_chain_mor (n : nat) : hom (iter_obj n) (iter_obj (S n))
    := match n with
       | O => @center _ (hz (F z))
       | S n => fmor F (init_chain_mor n)
       end.

  Definition init_chain : Chain C := build_chain iter_obj init_chain_mor.

  Example init_chain_two : dob init_chain 2%nat = F (F z) := idpath.

  Example init_chain_step (n : nat)
    : dmor init_chain (idpath (S (S n))) = fmor F (init_chain_mor n)
    := idpath.

End InitialChain.
