(** Directed sets in a partial order.

    Translated from UniMath.OrderTheory.DCPOs.Core.DirectedSets
    (Tom de Jong) into the Coq-HoTT foundation.  The order need only
    be a preorder.  The constant family is indexed by [Unit], not by
    any merely inhabited type as upstream, and is not bundled; the
    bundled precomposition [directed_set_comp] is [directed_set_image]
    in ScottContinuous.v; chains are built from [D n ≤ D (n+1)] only,
    and upstream's [nat_directed_set_monotone] is not ported.

    A directed set in a poset (X, ≤) is a family D : I -> X that is
    inhabited and for any two elements has an upper bound in the family.

    Contents:
    1. Directed families [is_directed]
    2. Bundled directed sets [DirectedSet]
    3. Precomposition with a monotone map
    4. Constant directed sets
    5. Chains indexed by the natural numbers [nat_directed_set]
    6. The product order and products of directed sets
       [prod_directed_set]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.DirectedSets;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 310 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.

(** * 1. Directed families *)

(** A family D : I -> X is directed if I is inhabited and any two
    elements have a common upper bound in the family. *)
Definition is_directed `{Funext}
    {X : Type} (R : Relation X) `{!PreOrder R}
    `{forall x y, IsHProp (R x y)}
    {I : Type} (D : I -> X) : HProp :=
  Build_HProp
    (merely I *
     forall (i j : I), merely { k : I & R (D i) (D k) * R (D j) (D k) }).

(** * 2. Bundled directed sets *)

(** A directed set is a record, not a sigma type, so consumers use the
    named projections [ds_index], [ds_map], [ds_is_directed]
    (standards: hierarchy.md, "Sigma types are not packaging"). *)
Record DirectedSet `{Funext}
    {X : Type} (R : Relation X) `{!PreOrder R}
    `{forall x y, IsHProp (R x y)} := {
  ds_index : Type ;
  ds_map : ds_index -> X ;
  ds_is_directed : is_directed R ds_map
}.

Arguments Build_DirectedSet {_ _ R _ _} _ _ _.
Arguments ds_index {_ _ R _ _} _.
Arguments ds_map {_ _ R _ _} _ _.
Arguments ds_is_directed {_ _ R _ _} _.

Section DirectedSetAccessors.

  Context `{Funext}.
  Context {X : Type} {R : Relation X} `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.

  Definition ds_inhabited (D : DirectedSet R) : merely (ds_index D) :=
    fst (ds_is_directed D).

  Definition ds_upper (D : DirectedSet R) (i j : ds_index D)
    : merely { k : ds_index D & R (ds_map D i) (ds_map D k) *
                                 R (ds_map D j) (ds_map D k) } :=
    snd (ds_is_directed D) i j.

  (** The record and the sigma type it replaces are equivalent. *)
  Definition issig_directed_set
    : { I : Type & { D : I -> X & is_directed R D } } <~> DirectedSet R
    := ltac:(issig).

  Example ds_map_build (I : Type) (D : I -> X) (HD : is_directed R D) (i : I)
    : ds_map (Build_DirectedSet I D HD) i = D i
    := idpath.

End DirectedSetAccessors.

(** * 3. Precomposition with a monotone map *)

Definition is_directed_comp `{Funext}
    {X Y : Type} {RX : Relation X} {RY : Relation Y}
    `{!PreOrder RX} `{!PreOrder RY}
    `{forall x y, IsHProp (RX x y)} `{forall x y, IsHProp (RY x y)}
    (f : X -> Y)
    (Hf : forall x y, RX x y -> RY (f x) (f y))
    {I : Type} {D : I -> X} (HD : is_directed RX D)
  : is_directed RY (fun i => f (D i)).
Proof.
  split.
  - exact (fst HD).
  - intros i j.
    refine (Trunc_rec _ (snd HD i j)).
    intros [k [Hi Hj]].
    apply tr.
    exact (k; (Hf _ _ Hi, Hf _ _ Hj)).
Defined. (* data: its value is computed with *)

(** * 4. Constant directed sets *)

Definition is_directed_const `{Funext}
    {X : Type} {R : Relation X} `{!PreOrder R}
    `{forall x y, IsHProp (R x y)}
    (x : X) : is_directed R (fun _ : Unit => x).
Proof.
  split.
  - exact (tr tt).
  - intros _ _. apply tr. exact (tt; (reflexivity x, reflexivity x)).
Defined. (* data: its value is computed with *)

(** * 5. Chains indexed by the natural numbers *)

(** A family D : nat -> X with D n ≤ D (n+1) is directed: i and j have
    the common upper bound i + j. *)
Section NatChain.

  Context `{Funext}.
  Context {X : Type} {R : Relation X} `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.
  Context (D : nat -> X) (HD : forall n, R (D n) (D (S n))).

  Lemma nat_chain_le_add (n m : nat) : R (D n) (D (n + m)).
  Proof.
    induction m as [|m IH].
    - rewrite nat_add_zero_r. reflexivity.
    - rewrite nat_add_succ_r. exact (transitivity IH (HD _)).
  Qed.

  Lemma is_directed_nat_chain : is_directed R D.
  Proof.
    split.
    - exact (tr 0%nat).
    - intros i j. apply tr. exists (i + j)%nat. split.
      + apply nat_chain_le_add.
      + rewrite nat_add_comm. apply nat_chain_le_add.
  Qed.

  Definition nat_directed_set : DirectedSet R :=
    Build_DirectedSet nat D is_directed_nat_chain.

End NatChain.

(** * 6. The product order and products of directed sets *)

(** The componentwise order on a product of two preorders. *)
Definition prod_rel {X Y : Type} (RX : Relation X) (RY : Relation Y)
  : Relation (X * Y) :=
  fun a b => RX (fst a) (fst b) * RY (snd a) (snd b).

Section ProdRel.

  Context {X Y : Type} {RX : Relation X} {RY : Relation Y}.
  Context `{!PreOrder RX} `{!PreOrder RY}.

  Global Instance preorder_prod_rel : PreOrder (prod_rel RX RY).
  Proof.
    constructor.
    - intro a. exact (reflexivity _, reflexivity _).
    - intros a b c [p1 p2] [q1 q2].
      exact (transitivity p1 q1, transitivity p2 q2).
  Qed.

  Global Instance ishprop_prod_rel
      `{forall x y, IsHProp (RX x y)} `{forall x y, IsHProp (RY x y)}
      (a b : X * Y) : IsHProp (prod_rel RX RY a b).
  Proof.
    unfold prod_rel. exact _.
  Qed.

End ProdRel.

Section ProdDirected.

  Context `{Funext}.
  Context {X Y : Type} {RX : Relation X} {RY : Relation Y}.
  Context `{!PreOrder RX} `{!PreOrder RY}.
  Context `{forall x y, IsHProp (RX x y)} `{forall x y, IsHProp (RY x y)}.
  Context (D1 : DirectedSet RX) (D2 : DirectedSet RY).

  Lemma is_directed_prod
    : is_directed (prod_rel RX RY)
        (fun ij : ds_index D1 * ds_index D2 =>
           (ds_map D1 (fst ij), ds_map D2 (snd ij))).
  Proof.
    split.
    - refine (Trunc_rec _ (ds_inhabited D1)). intro i.
      refine (Trunc_rec _ (ds_inhabited D2)). intro j.
      exact (tr (i, j)).
    - intros [i1 j1] [i2 j2].
      refine (Trunc_rec _ (ds_upper D1 i1 i2)). intros [k [p1 p2]].
      refine (Trunc_rec _ (ds_upper D2 j1 j2)). intros [l [q1 q2]].
      apply tr. exact ((k, l); ((p1, q1), (p2, q2))).
  Qed.

  Definition prod_directed_set : DirectedSet (prod_rel RX RY) :=
    Build_DirectedSet _ _ is_directed_prod.

End ProdDirected.
