(** Families on a range of two blocks. A family on [Fin (a + b)%nat]
    is a family on [Fin a] followed by one on [Fin b]: [fin_app f g]
    joins them, and [fin_l], [fin_r] include the two blocks, so that
    [fin_app f g] reads [f] on the first and [g] on the second, and
    every family is the join of its restrictions. [fin_split_ind] is
    induction over the two blocks.

    Coq-HoTT's [Fin] puts the last index at [inr tt], so the first
    block's indices lie in [Fin a] as [Fin (S a)] does, under [inl];
    and [Fin (S a + b)] is [Fin (a + b) + Unit] by computation, so the
    first block is the one a binder over [a] variables adds.
    Combinatorics/FinArith's [equiv_fin_add] is the same splitting as
    an equivalence; these are its two halves as computing functions.
    Vectors in two blocks are LinearAlgebra/BlockVector.v; block
    existentials of regular logic are Logic/RegularBlock.v.

    Original. Moved from section 1 of LinearAlgebra/BlockVector.v
    (2026-10-30), unchanged, so that files below linear algebra can
    use it; [fin_split_ind] added then.

    Layer: Hierarchy.
    Dependencies: Hierarchy FinSets; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.

(** * Joining two families *)

Section Join.

  Context {X : Type}.

  Fixpoint fin_app (a b : nat) : (Fin a -> X) -> (Fin b -> X) -> Fin (a + b)%nat -> X :=
    match a with
    | O => fun _ g => g
    | S a => fun (f : Fin (S a) -> X) g (k : Fin (a + b)%nat + Unit) =>
        match k with
        | inl k => fin_app a b (fun i => f (inl i)) g k
        | inr _ => f (inr tt)
        end
    end.

  Fixpoint fin_l (a b : nat) : Fin a -> Fin (a + b)%nat :=
    match a with
    | O => fun i : Empty => match i with end
    | S a => fun i : Fin a + Unit =>
        match i return Fin (a + b)%nat + Unit with
        | inl i => inl (fin_l a b i)
        | inr _ => inr tt
        end
    end.

  Fixpoint fin_r (a b : nat) : Fin b -> Fin (a + b)%nat :=
    match a with
    | O => fun j => j
    | S a => fun j => (inl (fin_r a b j) : Fin (a + b)%nat + Unit)
    end.

  Example fin_app_last (a b : nat) (f : Fin (S a) -> X) (g : Fin b -> X)
    : fin_app (S a) b f g (fin_l (S a) b (inr tt)) = f (inr tt) := idpath.

  Lemma fin_app_l (a b : nat) (f : Fin a -> X) (g : Fin b -> X) (i : Fin a)
    : fin_app a b f g (fin_l a b i) = f i.
  Proof.
    induction a as [| a IH]; [destruct i |].
    destruct i as [i | []]; [exact (IH _ i) | reflexivity].
  Qed.

  Lemma fin_app_r (a b : nat) (f : Fin a -> X) (g : Fin b -> X) (j : Fin b)
    : fin_app a b f g (fin_r a b j) = g j.
  Proof.
    induction a as [| a IH]; [reflexivity |]. exact (IH _).
  Qed.

  (** Every family on [Fin (a + b)%nat] is the join of its two blocks. *)
  Lemma fin_app_eta (a b : nat) (h : Fin (a + b)%nat -> X) (k : Fin (a + b)%nat)
    : fin_app a b (fun i => h (fin_l a b i)) (fun j => h (fin_r a b j)) k = h k.
  Proof.
    induction a as [| a IH]; [reflexivity |].
    destruct k as [k | []]; [exact (IH (fun k => h (inl k)) k) | reflexivity].
  Qed.

End Join.

(** Induction over the two blocks: a family on [Fin (a + b)%nat] given on
    each block is given everywhere. *)
Definition fin_split_ind (a b : nat) (P : Fin (a + b)%nat -> Type)
  (hl : forall i, P (fin_l a b i)) (hr : forall j, P (fin_r a b j)) (k : Fin (a + b)%nat) : P k.
Proof.
  induction a as [| a IH]; [exact (hr k) |].
  destruct k as [k | []].
  - exact (IH (fun k => P (inl k)) (fun i => hl (inl i)) hr k).
  - exact (hl (inr tt)).
Defined. (* data: a section of the family, which computes on each block *)

Example fin_split_ind_last (a b : nat) (P : Fin (S a + b)%nat -> Type)
  (hl : forall i, P (fin_l (S a) b i)) (hr : forall j, P (fin_r (S a) b j))
  : fin_split_ind (S a) b P hl hr (inr tt) = hl (inr tt) := idpath.

Example fin_app_two_one (x y z : nat)
  : (fin_app 2 1 (fun i => match i with inl _ => x | inr _ => y end) (fun _ => z)
       (inr tt), fin_app 2 1 (fun i => match i with inl _ => x | inr _ => y end) (fun _ => z)
       (inl (inl (inr tt)))) = (y, z) := idpath.
