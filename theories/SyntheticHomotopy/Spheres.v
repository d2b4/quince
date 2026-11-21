(** The spheres in every dimension, as iterated suspensions of the
    empty type, indexed so that [Sphere n] is the [n]-sphere for
    [n : trunc_index] at least [0] ([Sphere (-1)] padding the sequence
    at [Empty]). In low dimensions they are the familiar spaces:
    [Sphere 0] is [Bool] ([equiv_S0_Bool]) and [Sphere 1] is the
    kernel's [Circle] ([equiv_S1_Circle]); [SphereTwo] has [Sphere 2]
    as the kernel's [TwoSphere]. [Sphere 0] is a set, [Sphere 1] a
    1-type under univalence, and [Sphere (n+2)] is [(n+1)]-connected. A
    type is [n]-truncated exactly when every map into it from
    [Sphere (n+1)] is null-homotopic ([allnullhomot_trunc],
    [istrunc_allnullhomot]). Pointed maps out of spheres are in
    [SphereLoops].

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Spheres,
    lines 1–62, 74–119 and 245–293; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. The spheres
    2. [Sphere 0] and [Sphere 1]
    3. Truncation and connectedness
    4. Truncatedness via spheres

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.Spheres (lines 1–62, 74–119,
    245–293: Sphere, psphere, S0_to_Bool, Bool_to_S0, equiv_S0_Bool,
    ispointed_bool, pBool, pequiv_S0_Bool, S1_to_Circle, Circle_to_S1,
    equiv_S1_Circle, pequiv_S1_Circle, istrunc_s0, istrunc_s1, isconnected_sn,
    allnullhomot_trunc, istrunc_allnullhomot); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 128 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv.
From HoTT Require Import Homotopy.NullHomotopy.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Spaces.Circle.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor PointedSusp.

Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Open Scope path_scope.

(** * 1. The spheres *)

(** To match the usual indexing for spheres, the sequence is padded with
    a dummy term [Sphere -2]. *)
Fixpoint Sphere (n : trunc_index)
  := match n return Type with
       | -2 => Empty
       | -1 => Empty
       | n'.+1 => Susp (Sphere n')
     end.

Example Sphere_succ (n : trunc_index) : Sphere n.+2 = Susp (Sphere n.+1)
  := idpath.

(** The pointed spheres, in non-negative dimensions. *)
Definition psphere (n : nat) : pType := [Sphere n, _].

Example psphere_point (n : nat) : point (psphere n) = North
  := idpath.

Arguments Sphere : simpl never.
Arguments psphere : simpl never.

(** * 2. [Sphere 0] and [Sphere 1] *)

Definition S0_to_Bool : (Sphere 0) -> Bool.
Proof.
  simpl. apply (Susp_rec true false). intros [].
Defined. (* computes: S0_to_Bool_North reduces through it *)

Example S0_to_Bool_North : S0_to_Bool North = true
  := idpath.

Definition Bool_to_S0 : Bool -> (Sphere 0)
  := fun b => if b then North else South.

Example Bool_to_S0_false : Bool_to_S0 false = South
  := idpath.

Instance isequiv_S0_to_Bool : IsEquiv (S0_to_Bool) | 0.
Proof.
  apply isequiv_adjointify with Bool_to_S0.
  - intros [ | ]; exact 1.
  - refine (Susp_ind _ 1 1 _). intros [].
Defined. (* data: an equivalence, computed with *)

Definition equiv_S0_Bool : Sphere 0 <~> Bool
  := Build_Equiv _ _ _ isequiv_S0_to_Bool.

Example equiv_S0_Bool_inv_true : equiv_S0_Bool^-1 true = North
  := idpath.

Definition ispointed_bool : IsPointed Bool := true.

Definition pBool := [Bool, true].

Example pBool_point : point pBool = true
  := idpath.

Definition pequiv_S0_Bool : psphere 0 <~>* pBool
  := @Build_pEquiv' (psphere 0) pBool equiv_S0_Bool 1.

Example pequiv_S0_Bool_South : pequiv_S0_Bool South = false
  := idpath.

Definition S1_to_Circle : (Sphere 1) -> Circle.
Proof.
  apply (Susp_rec Circle.base Circle.base).
  exact (fun x => if (S0_to_Bool x) then loop else 1).
Defined. (* computes: S1_to_Circle_South reduces through it *)

Example S1_to_Circle_South : S1_to_Circle South = Circle.base
  := idpath.

Definition Circle_to_S1 : Circle -> (Sphere 1).
Proof.
  apply (Circle_rec _ North).
  exact (merid North @ (merid South)^).
Defined. (* computes: Circle_to_S1_base reduces through it *)

Example Circle_to_S1_base : Circle_to_S1 Circle.base = North
  := idpath.

Instance isequiv_S1_to_Circle : IsEquiv (S1_to_Circle) | 0.
Proof.
  apply isequiv_adjointify with Circle_to_S1.
  - refine (Circle_ind _ 1 _).
    transport_paths FFlr; apply equiv_p1_1q.
    refine (ap _ (Circle_rec_beta_loop _ _ _) @ _).
    lhs napply Susp_rec_beta_zigzag.
    simpl.
    apply concat_p1.
  - snapply Susp_ind_FFlr; simpl.
    1: reflexivity.
    1: exact (merid South).
    intro x.
    unfold S1_to_Circle; rewrite (Susp_rec_beta_merid x).
    revert x. change (Susp Empty) with (Sphere 0).
    apply (equiv_ind (S0_to_Bool ^-1)); intros x.
    case x; simpl.
    2: reflexivity.
    rhs napply concat_1p.
    unfold Circle_to_S1; rewrite Circle_rec_beta_loop.
    apply concat_pV_p.
Defined. (* data: an equivalence, computed with *)

Definition equiv_S1_Circle : Sphere 1 <~> Circle
  := Build_Equiv _ _ _ isequiv_S1_to_Circle.

Example equiv_S1_Circle_inv_base : equiv_S1_Circle^-1 Circle.base = North
  := idpath.

Definition pequiv_S1_Circle : psphere 1 <~>* [Circle, _].
Proof.
  srapply Build_pEquiv'.
  1: exact equiv_S1_Circle.
  reflexivity.
Defined. (* data: a pointed equivalence *)

Example pequiv_S1_Circle_North : pequiv_S1_Circle North = Circle.base
  := idpath.

(** * 3. Truncation and connectedness *)

(** [Sphere 0] is a set. *)
Instance istrunc_s0 : IsHSet (Sphere 0).
Proof.
  exact (istrunc_isequiv_istrunc _ S0_to_Bool^-1).
Defined. (* data: a truncation witness *)

(** [Sphere 1] is a 1-type. *)
Instance istrunc_s1 `{Univalence} : IsTrunc 1 (Sphere 1).
Proof.
  srapply (istrunc_isequiv_istrunc _ S1_to_Circle^-1).
Defined. (* data: a truncation witness *)

Instance isconnected_sn n : IsConnected n.+1 (Sphere n.+2).
Proof.
  induction n.
  { srapply contr_inhabited_hprop.
    apply tr, North. }
  exact isconnected_susp.
Defined. (* data: a connectedness witness, its centre computed with *)

(** * 4. Truncatedness via spheres *)

(** A type is [n]-truncated if and only if every map from the
    [(n+1)]-sphere into it is null-homotopic. (One direction is the
    assertion that the [(n+1)]-sphere is [n]-connected.) *)

Fixpoint allnullhomot_trunc {n : trunc_index} {X : Type} `{IsTrunc n X}
  (f : Sphere n.+1 -> X) {struct n}
  : NullHomotopy f.
Proof.
  destruct n as [ | n'].
  - exists (center X). intros [].
  - apply nullhomot_susp_from_paths.
    rapply allnullhomot_trunc.
Defined. (* computes: allnullhomot_trunc_minus_two reduces through it *)

Example allnullhomot_trunc_minus_two {X : Type} `{Contr X} (f : Sphere (-1) -> X)
  : (allnullhomot_trunc f).1 = center X
  := idpath.

Fixpoint istrunc_allnullhomot {n : trunc_index} {X : Type}
  (HX : forall (f : Sphere n.+2 -> X), NullHomotopy f) {struct n}
  : IsTrunc n.+1 X.
Proof.
  destruct n as [ | n'].
  - apply hprop_allpath.
    intros x0 x1. set (f := (fun b => if (S0_to_Bool b) then x0 else x1)).
    set (n := HX f). exact (n.2 North @ (n.2 South)^).
  - apply istrunc_S; intros x0 x1.
    apply (istrunc_allnullhomot n').
    intro f. apply nullhomot_paths_from_susp, HX.
Defined. (* data: a truncation witness, built by recursion *)
