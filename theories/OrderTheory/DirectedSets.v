(** Directed sets in a partial order.

    Translated from UniMath.OrderTheory.DCPOs.Core.DirectedSets
    (Tom de Jong) into the Coq-HoTT foundation.

    A directed set in a poset (X, ≤) is a family D : I -> X that is
    inhabited and for any two elements has an upper bound in the family.

    Contents:
    1. Directed families [is_directed]
    2. Bundled directed sets [directed_set]
    3. Precomposition with a monotone map
    4. Constant directed sets
    5. Chains indexed by the natural numbers [nat_directed_set]

    Layer: OrderTheory.
    Dependencies: HoTT Basics, Types, Truncations, Spaces.Nat.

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

Definition directed_set `{Funext}
    {X : Type} (R : Relation X) `{!PreOrder R}
    `{forall x y, IsHProp (R x y)} : Type :=
  { I : Type & { D : I -> X & is_directed R D } }.

Section DirectedSetAccessors.

  Context `{Funext}.
  Context {X : Type} {R : Relation X} `{!PreOrder R}.
  Context `{forall x y, IsHProp (R x y)}.

  Definition ds_index (D : directed_set R) : Type := D.1.

  Definition ds_map (D : directed_set R) : ds_index D -> X := D.2.1.

  Definition ds_is_directed (D : directed_set R)
    : is_directed R (ds_map D) := D.2.2.

  Definition ds_inhabited (D : directed_set R) : merely (ds_index D) :=
    fst (ds_is_directed D).

  Definition ds_upper (D : directed_set R) (i j : ds_index D)
    : merely { k : ds_index D & R (ds_map D i) (ds_map D k) *
                                 R (ds_map D j) (ds_map D k) } :=
    snd (ds_is_directed D) i j.

  Definition Build_directed_set (I : Type) (D : I -> X)
      (HD : is_directed R D) : directed_set R :=
    (I; (D; HD)).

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
Defined.

(** * 4. Constant directed sets *)

Definition is_directed_const `{Funext}
    {X : Type} {R : Relation X} `{!PreOrder R}
    `{forall x y, IsHProp (R x y)}
    (x : X) : is_directed R (fun _ : Unit => x).
Proof.
  split.
  - exact (tr tt).
  - intros _ _. apply tr. exact (tt; (reflexivity x, reflexivity x)).
Defined.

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

  Definition nat_directed_set : directed_set R :=
    Build_directed_set nat D is_directed_nat_chain.

End NatChain.
