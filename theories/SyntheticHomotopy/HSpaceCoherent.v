(** Coherent H-spaces. An H-space is coherent when its left and right
    unit laws agree at the base point ([IsCoherent]); [IsCohHSpace]
    bundles an H-space structure with its coherence. A type
    pointed-equivalent to a coherent H-space is one
    ([iscohhspace_equiv_cohhspace]), and so is every loop space
    ([iscohhspace_loops]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.HSpace.Coherent (39 lines); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with upstream's
    proofs, over HSpace's [IsHSpace], whose operation is Quince's
    [Mult].

    Contents:
    1. Coherence
    2. Coherent H-spaces from equivalences and loop spaces

    Layer: SyntheticHomotopy.
    Dependencies: Quince Hierarchy Operations, Notations;
    SyntheticHomotopy HSpace, HSpaceHomotopy; HoTT Basics, Types,
    Pointed.Core, Pointed.Loops, Pointed.pEquiv.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops
  Pointed.pEquiv.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceHomotopy.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Coherence *)

(** An H-space is coherent when the left and right identities agree at
    the base point. *)
Class IsCoherent (X : pType) `{IsHSpace X} :=
  iscoherent : hspace_left_identity (point X) = hspace_right_identity (point X).

Record IsCohHSpace (A : pType) := {
  ishspace_cohhspace :: IsHSpace A ;
  iscoherent_cohhspace :: IsCoherent A }.

Definition issig_iscohhspace (A : pType)
  : { op : Mult A
    & { left_id : forall x : A, op pt x = x
    & { right_id : forall x : A, op x pt = x
    & left_id pt = right_id pt } } }
      <~> IsCohHSpace A
  := ltac:(make_equiv).

(** * 2. Coherent H-spaces from equivalences and loop spaces *)

(** A type equivalent to a coherent H-space is a coherent H-space. *)
Definition iscohhspace_equiv_cohhspace {X Y : pType} `{IsCohHSpace Y}
  (f : X <~>* Y)
  : IsCohHSpace X.
Proof.
  snapply Build_IsCohHSpace.
  - rapply (ishspace_equiv_hspace f).
    apply ishspace_cohhspace; assumption.
  - unfold IsCoherent; cbn.
    refine (_ @@ 1).
    refine (ap (ap f^-1) _).
    pelim f.
    refine (1 @@ _).
    exact iscoherent.
Defined. (* computes: the Example below reduces through it *)

(** Every loop space is a coherent H-space. *)
Definition iscohhspace_loops {X : pType} : IsCohHSpace (loops X).
Proof.
  srapply Build_IsCohHSpace.
  - exact ishspace_loops.
  - reflexivity.
Defined. (* computes: the Example below reduces through it *)

(** * Examples *)

Example iscohhspace_equiv_cohhspace_mult {X Y : pType} (c : IsCohHSpace Y)
  (f : X <~>* Y) (a b : X)
  : @mult X (@hspace_op X
      (ishspace_cohhspace X (@iscohhspace_equiv_cohhspace X Y c f))) a b
    = f^-1 (@mult Y (@hspace_op Y (ishspace_cohhspace Y c)) (f a) (f b))
  := idpath.

Example iscohhspace_loops_mult {X : pType} (p q : loops X)
  : @mult (loops X)
      (@hspace_op (loops X) (ishspace_cohhspace _ iscohhspace_loops)) p q
    = p @ q
  := idpath.
