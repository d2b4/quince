(** Pointwise H-space structures. When [X] is an H-space, so is the
    type [[Y -> X, const pt]] of maps into it, pointwise
    ([ishspace_map]); it is coherent or left-invertible when [X] is.
    For the type [Y ->** X] of pointed maps, coherence of [X] is needed
    even for a non-coherent H-space structure ([ishspace_pmap]), which
    is then coherent, and left-invertible when [X] is.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.HSpace.Pointwise (103 lines); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's proofs, over HSpace's [IsHSpace], whose operation is
    Quince's [Mult]: upstream's [(f *.)] is [mult f] and [(.* x)] is
    [fun z => z * x].

    Contents:
    1. Maps into an H-space
    2. Pointed maps into a coherent H-space

    Layer: SyntheticHomotopy.
    Dependencies: Quince Hierarchy PointedForallFunctor,
    Operations, Notations;
    SyntheticHomotopy HSpace, HSpaceCoherent; HoTT Basics, Types,
    Pointed.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import PointedForallFunctor.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceCoherent.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Maps into an H-space *)

(** Whenever [X] is an H-space, so is the type of maps into [X]. Instance
    search finds the operation on [f] only when [f] is explicitly in the
    pointed type [[Y -> X, const pt]]. *)
Global Instance ishspace_map `{Funext} (X : pType) (Y : Type)
  `{IsHSpace X} : IsHSpace [Y -> X, const pt].
Proof.
  snapply Build_IsHSpace.
  - exact (fun f g y => (f y) * (g y)).
  - intro g; funext y.
    apply hspace_left_identity.
  - intro f; funext y.
    apply hspace_right_identity.
Defined. (* computes: the Example below reduces through it *)

(** If [X] is coherent, so is [[Y -> X, const pt]]. *)
Global Instance iscoherent_ishspace_map `{Funext} (X : pType) (Y : Type)
  `{IsCoherent X} : IsCoherent [Y -> X, const pt].
Proof.
  hnf; cbn.
  refine (ap _ _).
  funext y; exact iscoherent.
Defined. (* data: a path between paths, used by later coherence proofs *)

(** If [X] is left-invertible, so is [[Y -> X, const pt]]. *)
Global Instance isleftinvertible_hspace_map `{Funext} (X : pType) (Y : Type)
  `{IsHSpace X} `{forall x : X, IsEquiv (mult x)}
  : forall f : [Y -> X, const pt], IsEquiv (mult f).
Proof.
  intro f; cbn.
  (** Left multiplication by [f] unifies with [functor_forall]. *)
  exact (isequiv_functor_forall (P:=const X) (f:=idmap)
           (g:=fun y gy => (f y) * gy)).
Defined. (* data: an equivalence, computed with *)

(** * 2. Pointed maps into a coherent H-space *)

(** For the type of pointed maps [Y ->** X], coherence of [X] is needed
    even to get a non-coherent H-space structure on [Y ->** X]. *)
Global Instance ishspace_pmap `{Funext} (X Y : pType) `{IsCoherent X}
  : IsHSpace (Y ->** X).
Proof.
  snapply Build_IsHSpace.
  - intros f g.
    snapply Build_pMap.
    + exact (fun y => (f y) * (g y)).
    + cbn.
      refine (ap _ (point_eq g) @ _); cbn.
      refine (ap (fun z => z * pt) (point_eq f) @ _).
      apply hspace_left_identity.
  - intro g.
    apply path_pforall.
    snapply Build_pHomotopy.
    + intro y; cbn.
      apply hspace_left_identity.
    + cbn.
      apply moveL_pV.
      exact (1 @@ concat_1p _ @ concat_A1p _ _)^.
  - intro f.
    apply path_pforall.
    snapply Build_pHomotopy.
    + intro y; cbn.
      apply hspace_right_identity.
    + pelim f; cbn.
      symmetry.
      lhs napply (concat_p1 _ @ concat_1p _ @ concat_1p _).
      exact iscoherent.
Defined. (* computes: the Example below reduces through it *)

Global Instance iscoherent_hspace_pmap `{Funext} (X Y : pType) `{IsCoherent X}
  : IsCoherent (Y ->** X).
Proof.
  (* Note that [pt] sometimes means the constant map [Y ->* X]. *)
  unfold IsCoherent.
  (* Both identities are created using [path_pforall]. *)
  refine (ap path_pforall _).
  apply path_pforall.
  snapply Build_pHomotopy.
  - intro y; cbn.
    exact iscoherent.
  - cbn.
    generalize iscoherent as isc.
    (* The next line is essentially the same as [generalize], but for
       some reason that tactic doesn't work here. *)
    set (p := hspace_left_identity (point X)); clearbody p.
    intros [].
    induction p.
    reflexivity.
Defined. (* data: a path between paths, used by later coherence proofs *)

(** If the H-space structure on [X] is left-invertible, so is the one
    induced on [Y ->** X]. *)
Global Instance isleftinvertible_hspace_pmap `{Funext} (X Y : pType)
  `{IsCoherent X} `{forall x : X, IsEquiv (mult x)}
  : forall f : Y ->** X, IsEquiv (mult f).
Proof.
  intro f.
  srefine (isequiv_homotopic (equiv_functor_pforall_id _ _) _).
  - exact (fun a => equiv_hspace_left_op (f a)).
  - cbn. exact (hspace_right_identity _ @ point_eq f).
  - intro g.
    apply path_pforall; snapply Build_pHomotopy.
    + intro y; cbn.
      reflexivity.
    + cbn. apply (moveR_1M _ _)^-1.
      apply whiskerL.
      refine (whiskerL _ iscoherent @ _).
      exact (concat_A1p hspace_right_identity (point_eq f)).
Defined. (* data: an equivalence, computed with *)

(** * Examples *)

Example ishspace_map_mult `{Funext} (X : pType) (Y : Type) `{IsHSpace X}
  (f g : [Y -> X, const pt]) (y : Y)
  : (f * g) y = f y * g y
  := idpath.

Example ishspace_pmap_mult `{Funext} (X Y : pType) `{IsCoherent X}
  (f g : Y ->** X) (y : Y)
  : (f * g) y = f y * g y
  := idpath.
