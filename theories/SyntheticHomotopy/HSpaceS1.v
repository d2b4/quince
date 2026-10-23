(** The circle as an H-space. On [Sphere 1], the suspension of
    [Sphere 0], [Sph1_ind] and [Sph1_rec] eliminate along the loop
    [merid North @ (merid South)^]. Every point [x] has a loop
    [s1_turn x : x = x] turning once around the circle, and
    multiplication [x * y] goes around [s1_turn y] as [x] goes around
    the loop. With the base point as unit on both sides it is an
    H-space ([hspace_s1]), coherent ([iscoherent_s1]); under univalence,
    which makes the circle a 1-type, it is associative and commutative
    ([assoc_s1], [comm_s1]).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.HSpaceS1
    (104 lines); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here, with upstream's proofs, over HSpace's [IsHSpace]:
    upstream's instances [sgop_s1], [leftidentity_s1] and
    [rightidentity_s1] (of Coq-HoTT's [SgOp], [LeftIdentity] and
    [RightIdentity]) are [mult_s1] and the lemmas [leftidentity_s1],
    [rightidentity_s1], and its instances [associative_sgop_s1] and
    [commutative_sgop_s1] are the lemmas [assoc_s1] and [comm_s1],
    since Hierarchy's [IsSemiGroup] asks for a set.

    Contents:
    1. Induction and recursion on the circle
    2. The H-space structure
    3. Associativity and commutativity

    Layer: SyntheticHomotopy.
    Dependencies: Quince Hierarchy Suspension, Operations, Notations;
    SyntheticHomotopy SuspensionFunctor, HSpace, HSpaceCoherent; HoTT
    Basics, Types, Pointed.Core, Cubical.DPath, Cubical.PathSquare,
    Spaces.Spheres.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Cubical.DPath
  Cubical.PathSquare Spaces.Spheres.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceCoherent.

Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** * 1. Induction and recursion on the circle *)

Definition Sph1_ind (P : Sphere 1 -> Type) (b : P North)
  (p : DPath P (merid North @ (merid South)^) b b)
  : forall x : Sphere 1, P x.
Proof.
  srapply Susp_ind.
  1: exact b.
  1: exact (merid South # b).
  srapply Susp_ind; hnf.
  { apply moveL_transport_p.
    refine ((transport_pp _ _ _ _)^ @ _).
    exact p. }
  1: reflexivity.
  apply Empty_ind.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition Sph1_rec (P : Type) (b : P) (p : b = b)
  : Sphere 1 -> P.
Proof.
  srapply Susp_rec.
  1,2: exact b.
  simpl.
  srapply Susp_rec.
  1: exact p.
  1: reflexivity.
  exact Empty_rec.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition Sph1_rec_beta_loop (P : Type) (b : P) (p : b = b)
  : ap (Sph1_rec P b p) (merid North @ (merid South)^) = p.
Proof.
  rewrite ap_pp.
  rewrite ap_V.
  rewrite 2 Susp_rec_beta_merid.
  apply concat_p1.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition s1_turn : forall x : Sphere 1, x = x.
Proof.
  srapply Sph1_ind.
  + exact (merid North @ (merid South)^).
  + apply dp_paths_lr.
    by rewrite concat_Vp, concat_1p.
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * 2. The H-space structure *)

Global Instance mult_s1 : Mult (psphere 1)
  := fun x y => Sph1_rec _ y (s1_turn y) x.

Definition leftidentity_s1
  : forall x : psphere 1, mult_s1 (point (psphere 1)) x = x.
Proof.
  srapply Sph1_ind.
  1: reflexivity.
  apply dp_paths_lr.
  rewrite concat_p1.
  apply concat_Vp.
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition rightidentity_s1
  : forall x : psphere 1, mult_s1 x (point (psphere 1)) = x.
Proof.
  srapply Sph1_ind.
  1: reflexivity.
  apply dp_paths_FlFr.
  rewrite concat_p1.
  rewrite ap_idmap.
  rewrite Sph1_rec_beta_loop.
  apply concat_Vp.
Defined. (* data: a map, a homotopy or a path, computed with *)

Global Instance hspace_s1 : IsHSpace (psphere 1)
  := Build_IsHSpace _ mult_s1 leftidentity_s1 rightidentity_s1.

Global Instance iscoherent_s1 : IsCoherent (psphere 1) := idpath.

Definition iscohhspace_s1 : IsCohHSpace (psphere 1)
  := Build_IsCohHSpace _ _ _.

(** * 3. Associativity and commutativity *)

(* [Univalence] implies that S^1 is 1-truncated, which means that any
   two parallel 2-paths are equal.  This lets us trivialize some path
   algebra in the following results.  Is it possible to prove these
   results without [Univalence]? *)

Definition assoc_s1 `{Univalence}
  : forall x y z : psphere 1,
    mult_s1 x (mult_s1 y z) = mult_s1 (mult_s1 x y) z.
Proof.
  intros x y z.
  revert x.
  srapply Sph1_ind.
  1: reflexivity.
  apply sq_dp^-1.
  revert y.
  srapply Sph1_ind.
  { apply (sq_flip_v (px0:=1) (px1:=1)).
    exact (ap_nat' (fun a => ap (fun b => mult_s1 b z)
      (rightidentity_s1 a)) (merid North @ (merid South)^)). }
  apply path_ishprop. (* Uses Univalence. *)
Defined. (* data: a map, a homotopy or a path, computed with *)

Definition comm_s1 `{Univalence}
  : forall x y : psphere 1, mult_s1 x y = mult_s1 y x.
Proof.
  intros x y.
  revert x.
  srapply Sph1_ind.
  1: cbn; symmetry; apply rightidentity_s1.
  apply sq_dp^-1.
  revert y.
  srapply Sph1_ind.
  1: exact (ap_nat' rightidentity_s1 _).
  srapply dp_ishprop. (* Uses Univalence. *)
Defined. (* data: a map, a homotopy or a path, computed with *)

(** * Examples *)

Example mult_s1_north (y : psphere 1) : mult_s1 North y = y
  := idpath.

Example mult_s1_south (y : psphere 1) : mult_s1 South y = y
  := idpath.

Example Sph1_rec_north (P : Type) (b : P) (p : b = b)
  : Sph1_rec P b p North = b
  := idpath.
