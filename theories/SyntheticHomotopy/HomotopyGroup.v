(** The homotopy groups of a pointed type. [pi_pset n X] is the pointed set
    [Tr 0] of the [n]-fold loop space; for [n = 0] it is the set of
    components. From [n = 1] it is a group, [pi_group n X], the
    fundamental group of the [n]-fold loop space, so that [pi_pset (S n) X]
    and [pi_group n X] have the same elements; from [n = 2] the group is
    abelian by the Eckmann–Hilton argument, [pi_abgroup n X]. A pointed
    map acts on every [pi_pset n] as a pointed map, Hierarchy/PointedTrunc's
    [ptr_fmap 0] of its [n]-fold loops, and on every [pi_group n] as a
    homomorphism, functorially.

    Re-proved from Coq-HoTT Homotopy.HomotopyGroup ([Pi], [pi_succ],
    [ishset_pi], [commutative_pi], [is0functor_pi], [fmap_pi_succ],
    [is1functor_pi], its identity and composition laws, pointwise, but
    not the action of pointed homotopies, [pPi]) onto Quince's [Group]
    and [AbGroup]:
    upstream's [Pi n] has a type that depends on [n]
    ([HomotopyGroup_type]); here the pointed sets and the groups are
    separate families, indexed so that each computes, and the abelian
    groups from [n = 2] are a third. The long exact sequence is the
    next node of the map, (a2).

    Contents:
    1. The pointed sets [pi_pset n X]
    2. The groups from [n = 1], abelian from [n = 2]
    3. Functoriality

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HomotopyGroup (Pi, pi_succ,
    ishset_pi, commutative_pi, is0functor_pi, fmap_pi_succ, is1functor_pi
    without the action of homotopies, pPi); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 465 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops
  Truncations.Core.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom.
From Quince.SyntheticHomotopy Require Import LoopsFunctor Pi1.

Local Open Scope pointed_scope.

(** * 1. The pointed sets [pi_pset n X] *)

Definition pi_pset (n : nat) (X : pType) : pType := pTr 0 (iterated_loops n X).

Example pi_zero_point (X : pType) : point (pi_pset 0 X) = tr (point X) := idpath.

Global Instance ishset_pi (n : nat) (X : pType) : IsHSet (pi_pset n X) := _.

(** * 2. The groups from [n = 1], abelian from [n = 2] *)

(** [pi_group n X] is [π_(n+1) X]. *)
Definition pi_group (n : nat) (X : pType) : Group := Pi1 (iterated_loops n X).

Example pi_group_elements (n : nat) (X : pType) : group_carrier (pi_group n X) = pi_pset (S n) X
  := idpath.

Example pi_group_op_tr (n : nat) (X : pType) (p q : iterated_loops (S n) X)
  : group_op (pi_group n X) (tr p) (tr q) = tr (p @ q) := idpath.

Global Instance isabgroup_pi_group (n : nat) (X : pType)
  : IsAbGroup (pi1_op (iterated_loops (S n) X)) (pi1_unit _) (pi1_inv _).
Proof.
  split; [exact _ |].
  intros a b. strip_truncations. exact (ap tr (eckmann_hilton a b)).
Qed.

(** [pi_abgroup n X] is [π_(n+2) X]. *)
Definition pi_abgroup (n : nat) (X : pType) : AbGroup
  := Build_AbGroup (pi_group (S n) X) (pi1_op _) (pi1_unit _) (pi1_inv _) _.

Example pi_abgroup_elements (n : nat) (X : pType)
  : abgroup_carrier (pi_abgroup n X) = pi_pset (S (S n)) X := idpath.

(** * 3. Functoriality *)

Definition pi_fmap (n : nat) {X Y : pType} (f : X ->* Y) : pi_pset n X ->* pi_pset n Y
  := ptr_fmap 0 (iloops_fun n f).

Example pi_fmap_tr (n : nat) {X Y : pType} (f : X ->* Y) (p : iterated_loops n X)
  : pi_fmap n f (tr p) = tr (iloops_fun n f p) := idpath.

Definition pi_group_fmap (n : nat) {X Y : pType} (f : X ->* Y) : pi_group n X -> pi_group n Y
  := pi1_fmap (iloops_fun n f).

(** On elements the homomorphism is the map of pointed sets. *)
Example pi_group_fmap_pi_fmap (n : nat) {X Y : pType} (f : X ->* Y) (a : pi_group n X)
  : pi_group_fmap n f a = pi_fmap (S n) f a := idpath.

Global Instance isgrouphom_pi_group_fmap (n : nat) {X Y : pType} (f : X ->* Y)
  : IsGroupHom (group_op (pi_group n X)) (group_op (pi_group n Y)) (pi_group_fmap n f)
  := isgrouphom_pi1_fmap _.

Section Functor.

  Context `{Funext}.

  Lemma pi_fmap_compose (n : nat) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y) (a : pi_pset n X)
    : pi_fmap n (g o* f) a = pi_fmap n g (pi_fmap n f a).
  Proof. strip_truncations. exact (ap tr (iloops_fun_compose_apply n g f a)). Qed.

  Lemma pi_fmap_idmap (n : nat) {X : pType} (a : pi_pset n X) : pi_fmap n (@pmap_idmap X) a = a.
  Proof. strip_truncations. exact (ap tr (iloops_fun_idmap_apply n a)). Qed.

  Lemma pi_group_fmap_compose (n : nat) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
    (a : pi_group n X) : pi_group_fmap n (g o* f) a = pi_group_fmap n g (pi_group_fmap n f a).
  Proof. exact (pi_fmap_compose (S n) g f a). Qed.

  Lemma pi_group_fmap_idmap (n : nat) {X : pType} (a : pi_group n X)
    : pi_group_fmap n (@pmap_idmap X) a = a.
  Proof. exact (pi_fmap_idmap (S n) a). Qed.

End Functor.
