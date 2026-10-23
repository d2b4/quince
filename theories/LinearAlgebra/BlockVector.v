(** Vectors in two blocks. A family on [Fin (a + b)%nat] is a family on
    [Fin a] followed by one on [Fin b]: [fin_app f g] joins them, and
    [fin_l], [fin_r] include the two blocks, so that [fin_app f g]
    reads [f] on the first and [g] on the second, and every family is
    the join of its restrictions. A finite sum over [Fin (a + b)%nat] is the
    sum over the first block plus the sum over the second, and so is
    a dot product. Families of rows join in the same way, which stacks
    matrices.

    Original over section 9's FreeModule and section 11's DotProduct.
    Coq-HoTT's [Fin] puts the last index at [inr tt], so the first
    block's indices lie in [Fin a] as [Fin (S a)] does, under [inl].
    Combinatorics/FinArith's [equiv_fin_add] is the same splitting as
    an equivalence; these are its two halves as computing functions.

    Contents:
    1. Joining two families
    2. Sums and dot products over two blocks

    Layer: LinearAlgebra.
    Dependencies: LinearAlgebra DotProduct; Algebra FreeModule,
    CRingTactic; Combinatorics ListSum; Hierarchy Operations,
    Notations, Monoid, Ring; HoTT Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule CRingTactic.
From Quince.LinearAlgebra Require Import DotProduct.

(** * 1. Joining two families *)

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

Example fin_app_two_one (x y z : nat)
  : (fin_app 2 1 (fun i => match i with inl _ => x | inr _ => y end) (fun _ => z)
       (inr tt), fin_app 2 1 (fun i => match i with inl _ => x | inr _ => y end) (fun _ => z)
       (inl (inl (inr tt)))) = (y, z) := idpath.

(** * 2. Sums and dot products over two blocks *)

Local Open Scope hierarchy_scope.

Section Blocks.

  Context {R : Type} `{IsCommutativeRing R} `{Funext}.

  Lemma sum_fin_split (a b : nat) (f : Fin (a + b)%nat -> R)
    : sum_fin (a + b)%nat f
      = sum_fin a (fun i => f (fin_l a b i)) + sum_fin b (fun j => f (fin_r a b j)).
  Proof.
    induction a as [| a IH].
    - exact (monoid_unit_l (op := plus) _)^.
    - change (sum_fin (a + b)%nat (fun k => f (inl k)) + f (inr tt)
              = (sum_fin a (fun i => f (inl (fin_l a b i))) + f (inr tt))
                + sum_fin b (fun j => f (inl (fin_r a b j)))).
      rewrite (IH (fun k => f (inl k))). cring_paths.
  Qed.

  Example sum_fin_split_zero (b : nat) (f : Fin b -> R)
    : sum_fin (0 + b)%nat f = sum_fin b f := idpath.

  Lemma dot_split (a b : nat) (u v : fvec (R := R) (a + b)%nat)
    : dot u v = dot (fun i => u (fin_l a b i)) (fun i => v (fin_l a b i))
                + dot (fun j => u (fin_r a b j)) (fun j => v (fin_r a b j)).
  Proof. exact (sum_fin_split a b _). Qed.

  Lemma dot_app (a b : nat) (u u' : fvec (R := R) a) (v v' : fvec (R := R) b)
    : dot (fin_app a b u v) (fin_app a b u' v') = dot u u' + dot v v'.
  Proof.
    refine (dot_split a b _ _ @ _).
    refine (ap011 plus (ap011 dot _ _) (ap011 dot _ _));
      apply path_forall; intro k; first [exact (fin_app_l _ _ _ _ k) | exact (fin_app_r _ _ _ _ k)].
  Qed.

  (** A row in two blocks against any vector. *)
  Lemma dot_app_l (a b : nat) (u : fvec (R := R) a) (v : fvec (R := R) b) (z : fvec (a + b)%nat)
    : dot (fin_app a b u v) z
      = dot u (fun i => z (fin_l a b i)) + dot v (fun j => z (fin_r a b j)).
  Proof.
    refine (ap (dot _) (path_forall _ _ (fun k => (fin_app_eta a b z k)^)) @ _).
    exact (dot_app a b _ _ _ _).
  Qed.

End Blocks.
