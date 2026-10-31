(** Families on [Fin (S k)]: a family on [Fin k] extended by one last
    member. Coq-HoTT's [Fin (S k)] is [Fin k + Unit] by computation,
    with the last index at [inr tt], so [fin_snoc f x] reads [f] under
    [inl] and [x] at [inr tt]. Every family on [Fin (S k)] is the snoc
    of its restriction and its last member, and the pairs [(f, x)]
    are equivalent to the families on [Fin (S k)].

    A binder over [k + 1] variables extends an assignment of [k] values
    this way (Logic/KripkeModel, Logic/TarskiModel), as do a valuation
    of Boolean variables (TypeTheory/MonotoneBool), a subset of
    [Fin (S m)] (Combinatorics/FinSubsets) and a vector of [Fⁿ⁺¹]
    (LinearAlgebra/FinSnoc, Optimization/FourierMotzkinStep).

    Original. Moved (2026-10-30) from section 1 of
    LinearAlgebra/FinSnoc.v ([fin_snoc], [fin_snoc_eta]), from
    LinearAlgebra/FunSum.v ([equiv_fun_succ]) and from
    Combinatorics/FinSubsets.v ([fin_snoc_ext], first
    [subset_extend_ext]), so that the files below linear algebra that
    each defined their own copy use one.

    Layer: Hierarchy.
    Dependencies: Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.

(** * Extending a family by a last member *)

Definition fin_snoc {X : Type} {k : nat} (f : Fin k -> X) (x : X) : Fin (S k) -> X
  := fun j => match j with inl j => f j | inr _ => x end.

Example fin_snoc_last {X : Type} {k : nat} (f : Fin k -> X) (x : X)
  : fin_snoc f x (inr tt) = x := idpath.

Example fin_snoc_bool : fin_snoc (k := 1) (fun _ => false) true (inl (inr tt)) = false
  := idpath.

(** Families that agree pointwise extend to families that agree
    pointwise. *)
Lemma fin_snoc_ext {X : Type} {k : nat} (f g : Fin k -> X) (x : X)
  (h : forall j, f j = g j) (j : Fin (S k))
  : fin_snoc f x j = fin_snoc g x j.
Proof. destruct j as [j | []]; [exact (h j) | reflexivity]. Qed.

Section Funext.

  Context `{Funext}.

  Lemma fin_snoc_eta {X : Type} {k : nat} (f : Fin (S k) -> X)
    : fin_snoc (fun j => f (inl j)) (f (inr tt)) = f.
  Proof. apply path_forall; intros [j | []]; reflexivity. Qed.

  (** A family on [Fin (S n)] is a family on [Fin n] and a last
      member. *)
  Definition equiv_fun_succ (n : nat) (Y : Type) : (Fin n -> Y) * Y <~> (Fin (S n) -> Y).
  Proof.
    snapply equiv_adjointify.
    - intros [g y] [i | _]; [exact (g i) | exact y].
    - intro f. exact (fun i => f (inl i), f (inr tt)).
    - intro f. apply path_forall. intros [i | []]; reflexivity.
    - intros [g y]. reflexivity.
  Defined. (* data: its value is computed with *)

  Example equiv_fun_succ_last (n : nat) (Y : Type) (g : Fin n -> Y) (y : Y)
    : equiv_fun_succ n Y (g, y) (inr tt) = y := idpath.

End Funext.
