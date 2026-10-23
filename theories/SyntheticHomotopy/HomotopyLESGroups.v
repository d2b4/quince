(** The long exact sequence of homotopy groups as groups. For a purely
    exact [F -> X -> Y], the connecting map [π_(n+2) Y -> π_(n+1) F] of
    SyntheticHomotopy/HomotopyLES is a homomorphism, being [ploops_fun]
    of a pointed map on representatives, and the sequence
    [π_(n+2) X -> π_(n+2) Y -> π_(n+1) F -> π_(n+1) X -> π_(n+1) Y] is
    exact as groups ([Algebra/GroupExact]'s [IsGroupExact]) at each of
    its three inner places. Exactness of pointed sets becomes exactness
    of groups because the groups' units are the points.

    Original: Coq-HoTT's Homotopy.HomotopyGroup (section [PiLES]), at
    fd312335, stops at pointed sets; its maps land in groups only
    definitionally. The homomorphism follows from [loops_fun_pp] of
    Algebra/OoGroup.

    Contents:
    1. The connecting map a homomorphism
    2. Exactness as groups

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy LoopsFunctor, HomotopyGroup,
    IdentityModality, ExactSequence, ConnectingMap, HomotopyLES; Algebra
    GroupHom, OoGroup, GroupExact; Hierarchy AlgebraStructures; HoTT
    Basics, Types, Pointed, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Truncations.Core.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup GroupExact.
From Quince.SyntheticHomotopy Require Import LoopsFunctor HomotopyGroup IdentityModality
  ExactSequence ConnectingMap HomotopyLES.

Local Open Scope pointed_scope.

Section Groups.
  Context `{Univalence} {F X Y : pType} (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}.

  (** * 1. The connecting map a homomorphism *)

  (** From [π_2 Y] on, the connecting map is a homomorphism
      [π_(n+2) Y -> π_(n+1) F]. *)
  Definition pi_group_connecting (n : nat) : pi_group (S n) Y -> pi_group n F
    := pi_connecting_map i f (S n).

  Example pi_group_connecting_tr (n : nat) (p : iterated_loops (S (S n)) Y)
    : pi_group_connecting n (tr p)
      = tr (loops_fun (iloops_fun n (connecting_map i f)) (loops_fun (iloops_unfold n Y) p))
    := idpath.

  Global Instance isgrouphom_pi_group_connecting (n : nat)
    : IsGroupHom (group_op (pi_group (S n) Y)) (group_op (pi_group n F)) (pi_group_connecting n).
  Proof.
    constructor. intros a b. strip_truncations. apply (ap tr).
    exact (ap (loops_fun _) (loops_fun_pp _ a b) @ loops_fun_pp _ _ _).
  Qed.

  (** * 2. Exactness as groups *)

  (** A [Tr (-1)]-exact pair of pointed maps between the groups' pointed
      sets is exact as groups. *)
  Local Lemma isgroupexact_isexact {A B C : Group} (j : A -> B) (g : B -> C)
    `{!IsGroupHom (group_op A) (group_op B) j} `{!IsGroupHom (group_op B) (group_op C) g}
    (j' : [A, group_unit A] ->* [B, group_unit B]) (g' : [B, group_unit B] ->* [C, group_unit C])
    (pj : j = j') (pg : g = g') `{E : IsExact (Tr (-1)) _ _ _ j' g'}
    : IsGroupExact (eC := group_unit C) j g.
  Proof.
    destruct pj^, pg^. constructor.
    - intro a. exact (cx_isexact (IsExact := E) a).
    - intros b p.
      pose proof (@center _ (conn_map_isexact (IsExact := E) (b; p))) as u.
      strip_truncations. exact (tr (u.1; ap pr1 u.2)).
  Qed.

  (** [π_(n+1) F -> π_(n+1) X -> π_(n+1) Y] is exact as groups. *)
  Lemma isgroupexact_pi (n : nat)
    : IsGroupExact (eC := group_unit (pi_group n Y)) (pi_group_fmap n i) (pi_group_fmap n f).
  Proof.
    exact (isgroupexact_isexact (A := pi_group n F) (B := pi_group n X) (C := pi_group n Y)
             _ _ _ _ idpath idpath (E := isexact_pi_total i f (S n))).
  Qed.

  (** [π_(n+2) Y -> π_(n+1) F -> π_(n+1) X] is exact as groups. *)
  Lemma isgroupexact_pi_fiber (n : nat)
    : IsGroupExact (eC := group_unit (pi_group n X)) (pi_group_connecting n) (pi_group_fmap n i).
  Proof.
    exact (isgroupexact_isexact (A := pi_group (S n) Y) (B := pi_group n F) (C := pi_group n X)
             _ _ _ _ idpath idpath (E := isexact_pi_fiber i f (S n))).
  Qed.

  (** [π_(n+2) X -> π_(n+2) Y -> π_(n+1) F] is exact as groups. *)
  Lemma isgroupexact_pi_base (n : nat)
    : IsGroupExact (eC := group_unit (pi_group n F)) (pi_group_fmap (S n) f)
        (pi_group_connecting n).
  Proof.
    exact (isgroupexact_isexact (A := pi_group (S n) X) (B := pi_group (S n) Y) (C := pi_group n F)
             _ _ _ _ idpath idpath (E := isexact_pi_base i f (S n))).
  Qed.

End Groups.
