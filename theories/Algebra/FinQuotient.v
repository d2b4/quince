(** Finite families of classes. For a family of relations [R i] on
    types [B i] indexed by [Fin n], a family of classes, one in each
    quotient, is the family of classes of a family of representatives:
    so a proposition about families of classes holds when it holds for
    the families of classes of representatives, and a map to a set from
    families of representatives that respects the relations position by
    position descends to a map on families of classes. Both go by
    induction on [n], splitting a family on [Fin (n + 1)] into its
    restriction to [Fin n] and its last value; neither needs a choice
    principle or Univalence. The same induction shows that a family of
    mere inhabitants of types indexed by [Fin n] is merely a family of
    inhabitants. Quotient algebras for signatures with finite arities
    are built from these in [UAQuotient].

    Original. Coq-HoTT's Classes.theory.ua_quotient_algebra
    ([quotient_ind_prop_family_prod], [op_quotient_algebra]) does the
    same over lists of sorts; Coq-HoTT's Spaces.Finite.Finite
    ([finite_choice]) for the statement of the last part.

    Contents:
    1. Families on [Fin (n + 1)]
    2. Induction into propositions
    3. Maps out of families of classes
    4. Finite choice for mere inhabitants

    Layer: Algebra.
    Dependencies: Hierarchy FinSets; HoTT Basics, Types, Truncations,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets.

(** * 1. Families on [Fin (n + 1)] *)

Definition fin_join {m : nat} {P : Fin (S m) -> Type} (a : forall j : Fin m, P (inl j))
  (x : P (inr tt))
  : forall i, P i
  := fun i => match i as i' return P i' with
              | inl j => a j
              | inr tt => x
              end.

Example fin_join_last {m : nat} {P : Fin (S m) -> Type} (a : forall j : Fin m, P (inl j))
  (x : P (inr tt))
  : fin_join a x (inr tt) = x := idpath.

Definition fin_class {n : nat} {B : Fin n -> Type} (R : forall i, Relation (B i))
  (a : forall i, B i)
  : forall i, Quotient (R i)
  := fun i => class_of (R i) (a i).

Example fin_class_zero {B : Fin 1 -> Type} (R : forall i, Relation (B i)) (a : forall i, B i)
  : fin_class R a (inr tt) = class_of (R (inr tt)) (a (inr tt)) := idpath.

Section FinQuotient.

  Context `{Funext}.

  Lemma fin_join_eta {m : nat} {P : Fin (S m) -> Type} (q : forall i, P i)
    : fin_join (fun j => q (inl j)) (q (inr tt)) = q.
  Proof. funext [j | []]; reflexivity. Qed.

  Lemma fin_class_join {m : nat} {B : Fin (S m) -> Type} (R : forall i, Relation (B i))
    (a : forall j : Fin m, B (inl j)) (x : B (inr tt))
    : fin_class R (fin_join a x)
      = fin_join (fin_class (fun j => R (inl j)) a) (class_of (R (inr tt)) x).
  Proof. funext [j | []]; reflexivity. Qed.

  (** * 2. Induction into propositions *)

  Lemma fin_quotient_ind_hprop (n : nat) {B : Fin n -> Type} (R : forall i, Relation (B i))
    (P : (forall i, Quotient (R i)) -> Type) `{hP : forall q, IsHProp (P q)}
    (h : forall a, P (fin_class R a))
    : forall q, P q.
  Proof.
    revert B R P hP h. induction n as [| m IH]; intros B R P hP h q.
    - refine (transport P _ (h (fun i => Empty_rec i))). funext [].
    - refine (transport P (fin_join_eta q) _).
      assert (k : forall y q0, P (fin_join q0 y)); [clear q | exact (k _ _)].
      refine (Quotient_ind_hprop (R (inr tt)) _ _). intro x.
      refine (IH (fun j => B (inl j)) (fun j => R (inl j))
                (fun q0 => P (fin_join q0 (class_of _ x))) _ _).
      intro a. exact (transport P (fin_class_join R a x) (h (fin_join a x))).
  Qed.

  (** * 3. Maps out of families of classes *)

  Definition FinCompatible {n : nat} {B : Fin n -> Type} (R : forall i, Relation (B i))
    {Y : Type} (f : (forall i, B i) -> Y) : Type
    := forall a b, (forall i, R i (a i) (b i)) -> f a = f b.

  Definition FinLift {n : nat} {B : Fin n -> Type} (R : forall i, Relation (B i)) {Y : Type}
    (f : (forall i, B i) -> Y) : Type
    := {g : (forall i, Quotient (R i)) -> Y & forall a, g (fin_class R a) = f a}.

  Lemma fin_quotient_lift (n : nat) {B : Fin n -> Type} (R : forall i, Relation (B i))
    `{hR : forall i, Reflexive (R i)} {Y : Type} `{hY : IsHSet Y} (f : (forall i, B i) -> Y)
    (hf : FinCompatible R f)
    : FinLift R f.
  Proof.
    revert B R hR Y hY f hf. induction n as [| m IH]; intros B R hR Y hY f hf.
    - exists (fun _ => f (fun i => Empty_rec i)). intro a. apply hf. intros [].
    - pose (step := fun x : B (inr tt) =>
        IH (fun j => B (inl j)) (fun j => R (inl j)) _ Y _ (fun a => f (fin_join a x))
          (fun a b r => hf _ _ (fun i => match i with
                                         | inl j => r j
                                         | inr tt => reflexivity x
                                         end))).
      assert (wd : forall x y, R (inr tt) x y -> (step x).1 = (step y).1).
      { intros x y r. funext q0. revert q0.
        refine (fin_quotient_ind_hprop m (fun j => R (inl j)) _ _). intro a.
        refine ((step x).2 a @ _ @ ((step y).2 a)^). apply hf.
        intros [j | []]; [reflexivity | exact r]. }
      pose (G := Quotient_rec (R (inr tt)) _ (fun x => (step x).1) wd).
      exists (fun q : forall i, Quotient (R i) => G (q (inr tt)) (fun j => q (inl j))).
      intro a. exact ((step (a (inr tt))).2 (fun j => a (inl j)) @ ap f (fin_join_eta a)).
  Qed.

  Definition fin_quotient_rec {n : nat} {B : Fin n -> Type} (R : forall i, Relation (B i))
    `{!forall i, Reflexive (R i)} {Y : Type} `{IsHSet Y} (f : (forall i, B i) -> Y)
    (hf : FinCompatible R f)
    : (forall i, Quotient (R i)) -> Y
    := (fin_quotient_lift n R f hf).1.

  Definition fin_quotient_rec_beta {n : nat} {B : Fin n -> Type} (R : forall i, Relation (B i))
    `{!forall i, Reflexive (R i)} {Y : Type} `{IsHSet Y} (f : (forall i, B i) -> Y)
    (hf : FinCompatible R f) (a : forall i, B i)
    : fin_quotient_rec R f hf (fin_class R a) = f a
    := (fin_quotient_lift n R f hf).2 a.

End FinQuotient.

(** * 4. Finite choice for mere inhabitants *)

Lemma fin_merely_choice (n : nat) (P : Fin n -> Type) (h : forall i, merely (P i))
  : merely (forall i, P i).
Proof.
  induction n as [| m IH].
  - exact (tr (fun i => Empty_rec i)).
  - specialize (IH (fun j => P (inl j)) (fun j => h (inl j))).
    refine (Trunc_rec _ IH). intro a.
    refine (Trunc_rec _ (h (inr tt))). intro x.
    exact (tr (fin_join a x)).
Qed.
