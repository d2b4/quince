(** Curried operations. An operation of arity [n] takes its arguments
    as one family indexed by [Fin n]; the curried form takes them one at
    a time, [A s₀ -> A s₁ -> ... -> A sₙ₋₁ -> T]. Currying and uncurrying
    are inverse, so the two forms are equivalent, and an algebra's
    operations may be written curried, as [nat_add] for the addition of
    [nat_pointed_magma].

    Re-proved from Coq-HoTT Algebra.Universal.Operation
    ([CurriedOperation], [operation_uncurry], [operation_curry],
    [path_operation_curry_to_cunurry], [path_operation_uncurry_to_curry],
    [equiv_operation_curry]; the module names no author). The recursion
    peels the last argument, which [Fin n.+1 = Fin n + Unit] gives
    directly, where upstream peels the first through [fshead], [fstail]
    and [fin_ind]; the result type is any type [T], so that the
    induction step is the same statement. The order of the arguments
    is upstream's: [fin_zero] first, [fin_last] last.

    Contents:
    1. Curried operations
    2. Currying and uncurrying are inverse
    3. Operations of an algebra

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Universal.Operation; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 219 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Algebra Require Import UAlgebra.

(** * 1. Curried operations *)

Section Curry.

  Context {σ : Signature} (A : Carriers σ).

  (** [CurriedOperation n ss T] is [A (ss 0) -> ... -> A (ss (n-1)) -> T]. *)
  Fixpoint CurriedOperation (n : nat) : (Fin n -> ua_sort σ) -> Type -> Type
    := match n with
       | O => fun _ T => T
       | S n' => fun ss T => CurriedOperation n' (fun i => ss (inl i)) (A (ss (inr tt)) -> T)
       end.

  Fixpoint operation_uncurry (n : nat)
    : forall (ss : Fin n -> ua_sort σ) (T : Type),
      CurriedOperation n ss T -> (forall i, A (ss i)) -> T
    := match n with
       | O => fun ss T op _ => op
       | S n' => fun ss T op a =>
           operation_uncurry n' (fun i => ss (inl i)) _ op (fun i => a (inl i)) (a (inr tt))
       end.

  (** A family over [Fin n.+1] from one over [Fin n] and a last value. *)
  Definition snoc_dom {n : nat} (ss : Fin n.+1 -> ua_sort σ)
    (a : forall i : Fin n, A (ss (inl i))) (x : A (ss (inr tt)))
    : forall i, A (ss i)
    := fun i => match i return A (ss i) with
                | inl j => a j
                | inr u => match u return A (ss (inr u)) with tt => x end
                end.

  Fixpoint operation_curry (n : nat)
    : forall (ss : Fin n -> ua_sort σ) (T : Type),
      ((forall i, A (ss i)) -> T) -> CurriedOperation n ss T
    := match n with
       | O => fun ss T f => f (Empty_ind _)
       | S n' => fun ss T f =>
           operation_curry n' (fun i => ss (inl i)) _ (fun a x => f (snoc_dom ss a x))
       end.

End Curry.

Arguments CurriedOperation {σ} A n ss T.
Arguments operation_uncurry {σ} A {n ss T} op a.
Arguments operation_curry {σ} A {n ss T} f.
Arguments snoc_dom {σ} A {n ss} a x i.

(** Addition on [nat], curried, uncurries to the addition of
    [nat_pointed_magma]. *)
Example operation_uncurry_nat_add
  : operation_uncurry (σ := pointed_magma_signature) (fun _ => nat) (n := 2)
      (ss := @ua_dom pointed_magma_signature true) nat_add
    = ops nat_pointed_magma true
  := idpath.

Example operation_curry_nat_add (x y : nat)
  : operation_curry (σ := pointed_magma_signature) (fun _ => nat)
      (ss := @ua_dom pointed_magma_signature true) (ops nat_pointed_magma true) x y
    = nat_add x y
  := idpath.

(** * 2. Currying and uncurrying are inverse *)

Section Inverse.

  Context {σ : Signature} (A : Carriers σ).

  Lemma snoc_dom_eta `{Funext} {n : nat} (ss : Fin n.+1 -> ua_sort σ) (a : forall i, A (ss i))
    : snoc_dom A (fun i => a (inl i)) (a (inr tt)) = a.
  Proof. funext [i | []]; reflexivity. Qed.

  Lemma operation_uncurry_curry `{Funext} (n : nat) (ss : Fin n -> ua_sort σ) (T : Type)
    (f : (forall i, A (ss i)) -> T)
    : operation_uncurry A (operation_curry A f) = f.
  Proof.
    funext a. revert ss T f a. induction n as [| n IH]; intros ss T f a.
    - exact (ap f (path_contr _ _)).
    - exact (ap10 (IH _ _ _ (fun i => a (inl i))) (a (inr tt)) @ ap f (snoc_dom_eta ss a)).
  Qed.

  Lemma operation_curry_uncurry (n : nat) (ss : Fin n -> ua_sort σ) (T : Type)
    (op : CurriedOperation A n ss T)
    : operation_curry A (operation_uncurry A op) = op.
  Proof.
    revert ss T op. induction n as [| n IH]; intros ss T op.
    - reflexivity.
    - exact (IH _ _ op).
  Qed.

  Global Instance isequiv_operation_curry `{Funext} (n : nat) (ss : Fin n -> ua_sort σ) (T : Type)
    : IsEquiv (@operation_curry σ A n ss T)
    := isequiv_adjointify _ (operation_uncurry A) (operation_curry_uncurry n ss T)
         (operation_uncurry_curry n ss T).

  Definition equiv_operation_curry `{Funext} (n : nat) (ss : Fin n -> ua_sort σ) (T : Type)
    : ((forall i, A (ss i)) -> T) <~> CurriedOperation A n ss T
    := Build_Equiv _ _ _ (isequiv_operation_curry n ss T).

End Inverse.

(** * 3. Operations of an algebra *)

(** The operations of a symbol, uncurried as [Operation] and curried. *)
Definition equiv_operation_curried `{Funext} {σ : Signature} (A : Carriers σ) (u : ua_symbol σ)
  : Operation A u <~> CurriedOperation A (ua_arity u) (ua_dom u) (A (ua_cod u))
  := equiv_operation_curry A (ua_arity u) (ua_dom u) (A (ua_cod u)).

(** An algebra from curried operations. *)
Definition Build_UAlgebra_curried {σ : Signature} (A : Carriers σ)
  `{forall s, IsHSet (A s)}
  (op : forall u : ua_symbol σ, CurriedOperation A (ua_arity u) (ua_dom u) (A (ua_cod u)))
  : UAlgebra σ
  := Build_UAlgebra A (fun u => operation_uncurry A (op u)).

Example build_ualgebra_curried_nat
  : ops (Build_UAlgebra_curried (σ := pointed_magma_signature) (fun _ => nat)
           (fun u => match u with true => nat_add | false => O end)) true
    = ops nat_pointed_magma true
  := idpath.
