(** Joins with spheres. The join [JoinT Bool A] is the suspension
    [Susp A] ([equiv_join_susp]), by a direct proof. So the join powers
    of [Bool] are spheres ([equiv_bool_pow_sphere]), joins of spheres
    are spheres ([equiv_join_sphere], [pequiv_pjoin_sphere]), and the
    suspension of a join is the join with one factor suspended
    ([equiv_susp_join]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.JoinSusp (78 lines); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's proofs. Upstream's [emap Susp] is Coq-HoTT's WildCat
    applied to [functor_susp]; here it is
    [equiv_functor_susp], built from [functor_susp] and its laws.
    Upstream's [psusp X] (from [Pointed/pSusp], outside the core) is
    written [[Susp X, North]].

    Contents:
    1. The join with [Bool] is the suspension
    2. Spheres as joins

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy Suspension; Quince SyntheticHomotopy
    SuspensionFunctor, Spheres, JoinCore, JoinFunctor, JoinEmpty, JoinAssoc; HoTT
    Basics, Types, Pointed.Core, Pointed.pEquiv, Spaces.Nat.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv Spaces.Nat.Core.
From Quince.SyntheticHomotopy Require Import Spheres.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.SyntheticHomotopy Require Import JoinCore JoinFunctor
  JoinEmpty JoinAssoc.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. The join with [Bool] is the suspension *)

Definition join_to_susp (A : Type) : JoinT Bool A -> Susp A.
Proof.
  srapply Join_rec.
  - exact (fun b => if b then North else South).
  - exact (fun a => South).
  - intros [|] a.
    + exact (merid a).
    + reflexivity.
Defined. (* computes: the Example below reduces through it *)

Example join_to_susp_true (A : Type)
  : join_to_susp A (joinl true) = North
  := idpath.

Definition susp_to_join (A : Type) : Susp A -> JoinT Bool A.
Proof.
  srapply (Susp_rec (joinl true) (joinl false)).
  exact (zigzag true false).
Defined. (* computes: the Example below reduces through it *)

Example susp_to_join_south (A : Type)
  : susp_to_join A South = joinl false
  := idpath.

Global Instance isequiv_join_to_susp (A : Type) : IsEquiv (join_to_susp A).
Proof.
  snapply (isequiv_adjointify _ (susp_to_join A)).
  - snapply Susp_ind.
    1,2: reflexivity.
    intros a; cbn beta.
    transport_paths FFlr.
    apply equiv_p1_1q.
    lhs napply (ap _ _); [napply Susp_rec_beta_merid | ].
    lhs napply (Join_rec_beta_zigzag _ _ _ true false a).
    apply concat_p1.
  - srapply (Join_ind_FFlr (join_to_susp A)); cbn beta.
    1: intros [|]; reflexivity.
    1: intros a; apply jglue.
    intros b a; cbn beta.
    lhs nrefine (ap _ _ @@ 1).
    1: napply Join_rec_beta_jglue.
    destruct b.
    + rhs napply concat_1p.
      lhs nrefine (_ @@ 1); [napply Susp_rec_beta_merid | ].
      apply concat_pV_p.
    + reflexivity.
Defined. (* data: the inverse and homotopies of an equivalence *)

Definition equiv_join_susp (A : Type) : JoinT Bool A <~> Susp A
  := Build_Equiv _ _ (join_to_susp A) _.

(** The suspension of an equivalence, from [functor_susp] and its
    laws. *)
Definition equiv_functor_susp {A B : Type} (e : A <~> B)
  : Susp A <~> Susp B.
Proof.
  srapply (equiv_adjointify (functor_susp e) (functor_susp e^-1)).
  - intro x.
    lhs_V napply functor_susp_compose.
    lhs napply (functor2_susp (eisretr e)).
    apply functor_susp_idmap.
  - intro x.
    lhs_V napply functor_susp_compose.
    lhs napply (functor2_susp (eissect e)).
    apply functor_susp_idmap.
Defined. (* computes: the Example below reduces through it *)

Example equiv_functor_susp_north {A B : Type} (e : A <~> B)
  : equiv_functor_susp e North = North
  := idpath.

(** * 2. Spheres as joins *)

(** The join powers of [Bool] are spheres. These are sometimes a
    convenient alternative to spheres, so we give them a name. *)
Definition bool_pow (n : nat) := join_power Bool n.

Example bool_pow_1 : bool_pow 1 = JoinT Bool Empty
  := idpath.

Definition equiv_bool_pow_sphere (n : nat) : bool_pow n <~> Sphere (n.-1).
Proof.
  induction n as [|n IHn].
  - reflexivity.
  - simpl. refine (_ oE equiv_join_susp _).
    exact (equiv_functor_susp IHn).
Defined. (* data: an equivalence, composed by later proofs *)

(** Joins of spheres are spheres, starting in dimension -1. *)
Definition equiv_join_sphere (n m : nat)
  : JoinT (Sphere n.-1) (Sphere m.-1) <~> Sphere (n + m)%nat.-1.
Proof.
  refine (_ oE equiv_functor_join _ _).
  2,3: symmetry; exact (equiv_bool_pow_sphere _).
  refine (equiv_bool_pow_sphere _ oE _).
  apply join_join_power.
Defined. (* data: an equivalence, composed by later proofs *)

(** A pointed version of [equiv_join_sphere], starting in dimension
    0. *)
Definition pequiv_pjoin_sphere (n m : nat)
  : pjoin (psphere n) (Sphere m) <~>* psphere (n + m.+1)%nat
  := Build_pEquiv' (equiv_join_sphere n.+1 m.+1) 1.

(** The suspension of a join is the join with one factor suspended. *)
Definition equiv_susp_join (A B : Type)
  : Susp (JoinT A B) <~> JoinT (Susp A) B
  := equiv_functor_join (equiv_join_susp A) equiv_idmap
       oE join_assoc Bool A B
       oE (equiv_join_susp (JoinT A B))^-1%equiv.

Definition pequiv_psusp_join (A B : Type)
  : [Susp (JoinT A B), North] <~>* pjoin [Susp A, North] B
  := Build_pEquiv' (equiv_susp_join A B) 1.
