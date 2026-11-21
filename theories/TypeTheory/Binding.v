(** Syntax with binding over a signature: well-scoped terms and
    renaming. A binding signature is a type of operations, each with a
    number of arguments and, for each argument, the number of variables
    it binds. A term in scope [n] is a variable [Fin n] or an operation
    applied to its arguments, the [i]th a term in the scope extended by
    the variables it binds. Every syntax with binding of this shape, the
    untyped λ-calculus among them, is one instance, so its renaming and
    substitution lemmas are proved here once.

    Renaming along [ρ : Fin m -> Fin n] maps variables by [ρ] and,
    under [k] binders, by [ρ] lifted to leave the [k] new variables
    alone. It depends only on the values of [ρ], and it is functorial:
    renaming by the identity is the identity, and renaming twice is
    renaming by the composite. The arguments of an operation are a
    function of their position, so the proofs that rebuild them use
    Funext.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, Example 2.4
    (page 5): the untyped λ-terms over contexts in [Fin], here for any
    signature; renaming is the functor on [Fin] the paper derives from
    the relative monad laws (page 4), proved directly. The example's
    quotients by β- and βη-equality are not taken.

    Contents:
    1. Binding signatures and terms
    2. Lifting a renaming under binders
    3. Renaming and its functor laws

    The λ-calculus instance, with its terms read back as de Bruijn
    trees, follows section 1.

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.

(** * 1. Binding signatures and terms *)

Record BindingSig := {
  sig_op : Type ;
  sig_arity : sig_op -> nat ;
  sig_bind : forall c : sig_op, Fin (sig_arity c) -> nat }.

Arguments sig_arity {_} c.
Arguments sig_bind {_} c i.

Inductive Tm (Sg : BindingSig) : nat -> Type :=
| tvar {n : nat} : Fin n -> Tm Sg n
| top {n : nat} (c : sig_op Sg) : (forall i, Tm Sg (sig_bind c i + n)) -> Tm Sg n.

Arguments tvar {Sg n} x.
Arguments top {Sg n} c ts.

(** The untyped λ-calculus: application with two arguments binding
    nothing, abstraction with one binding one variable. *)
Definition lam_sig : BindingSig
  := Build_BindingSig Bool (fun b => if b then 2%nat else 1%nat)
       (fun b => if b return Fin (if b then 2%nat else 1%nat) -> nat then fun _ => 0%nat else fun _ => 1%nat).

Definition lam_app {n : nat} (s t : Tm lam_sig n) : Tm lam_sig n
  := top (Sg := lam_sig) true (fun i => match i with inl _ => s | inr _ => t end).

Definition lam_abs {n : nat} (t : Tm lam_sig (S n)) : Tm lam_sig n
  := top (Sg := lam_sig) false (fun _ => t).

(** The variable bound by the innermost binder, and the one before. *)
Definition var0 {n : nat} : Fin (S n) := inr tt.
Definition var1 {n : nat} : Fin (S (S n)) := inl (inr tt).

(** [λx. λy. x y], closed. *)
Definition lam_apply : Tm lam_sig 0 := lam_abs (lam_abs (lam_app (tvar var1) (tvar var0))).

(** The de Bruijn index of a variable: [0] for the innermost binder. *)
Fixpoint debruijn_index {n : nat} : Fin n -> nat
  := match n with
     | O => Empty_rec
     | S n => fun x => match x with inl y => S (debruijn_index y) | inr _ => O end
     end.

(** λ-terms as plain de Bruijn trees, to read a term back. The
    arguments of [top] are functions, so two terms built by different
    routes need not be convertible though their trees are equal. *)
Inductive LamTree : Type :=
| lt_var : nat -> LamTree
| lt_app : LamTree -> LamTree -> LamTree
| lt_abs : LamTree -> LamTree.

Fixpoint lam_tree {n : nat} (t : Tm lam_sig n) : LamTree
  := match t with
     | @tvar _ _ x => lt_var (debruijn_index x)
     | @top _ k c ts =>
         (if c return (forall i, Tm lam_sig (@sig_bind lam_sig c i + k)) -> LamTree
          then fun ts => lt_app (lam_tree (ts (inl (inr tt)))) (lam_tree (ts (inr tt)))
          else fun ts => lt_abs (lam_tree (ts (inr tt)))) ts
     end.

Example lam_tree_apply
  : lam_tree lam_apply = lt_abs (lt_abs (lt_app (lt_var 1) (lt_var 0)))
  := idpath.

(** * 2. Lifting a renaming under binders *)

Section Renaming.

  Context {Sg : BindingSig}.

  (** Under [k] binders, the [k] new variables are kept. *)
  Fixpoint lift_ren (k : nat) {m n : nat} (ρ : Fin m -> Fin n) : Fin (k + m) -> Fin (k + n)
    := match k with
       | O => ρ
       | S k => functor_sum (lift_ren k ρ) idmap
       end.

  Example lift_ren_new (k m n : nat) (ρ : Fin m -> Fin n)
    : lift_ren (S k) ρ var0 = var0
    := idpath.

  Lemma lift_ren_ext (k : nat) {m n : nat} (ρ ρ' : Fin m -> Fin n) (h : forall x, ρ x = ρ' x)
    (x : Fin (k + m)) : lift_ren k ρ x = lift_ren k ρ' x.
  Proof.
    induction k as [|k IH].
    - exact (h x).
    - destruct x as [x | u].
      + exact (ap inl (IH x)).
      + reflexivity.
  Qed.

  Lemma lift_ren_id (k : nat) {m : nat} (x : Fin (k + m)) : lift_ren k (idmap : Fin m -> _) x = x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + exact (ap inl (IH x)).
      + reflexivity.
  Qed.

  Lemma lift_ren_comp (k : nat) {l m n : nat} (ρ : Fin l -> Fin m) (ρ' : Fin m -> Fin n)
    (x : Fin (k + l)) : lift_ren k ρ' (lift_ren k ρ x) = lift_ren k (ρ' o ρ) x.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - destruct x as [x | u].
      + exact (ap inl (IH x)).
      + reflexivity.
  Qed.

  (** * 3. Renaming and its functor laws *)

  Fixpoint rename {m : nat} (t : Tm Sg m) : forall {n : nat}, (Fin m -> Fin n) -> Tm Sg n
    := match t with
       | @tvar _ _ x => fun n ρ => tvar (ρ x)
       | @top _ _ c ts => fun n ρ => top c (fun i => rename (ts i) (lift_ren (sig_bind c i) ρ))
       end.

  Arguments rename {m} t {n} ρ.

  Example rename_tvar {m n : nat} (ρ : Fin m -> Fin n) (x : Fin m)
    : rename (tvar x) ρ = tvar (ρ x)
    := idpath.

  Context `{Funext}.

  (** Renaming depends only on the values of the renaming. *)
  Lemma rename_ext {m : nat} (t : Tm Sg m) {n : nat} (ρ ρ' : Fin m -> Fin n)
    (h : forall x, ρ x = ρ' x) : rename t ρ = rename t ρ'.
  Proof.
    revert n ρ ρ' h. induction t as [m x | m c ts IH]; intros n ρ ρ' h.
    - exact (ap tvar (h x)).
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ (lift_ren_ext _ ρ ρ' h)).
  Qed.

  Theorem rename_id {m : nat} (t : Tm Sg m) : rename t idmap = t.
  Proof.
    induction t as [m x | m c ts IH].
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (rename_ext _ _ _ (lift_ren_id _) @ IH i).
  Qed.

  Theorem rename_rename {l : nat} (t : Tm Sg l) {m n : nat} (ρ : Fin l -> Fin m)
    (ρ' : Fin m -> Fin n) : rename (rename t ρ) ρ' = rename t (ρ' o ρ).
  Proof.
    revert m n ρ ρ'. induction t as [l x | l c ts IH]; intros m n ρ ρ'.
    - reflexivity.
    - refine (ap (top c) (path_forall _ _ _)). intro i.
      exact (IH i _ _ _ _ @ rename_ext _ _ _ (lift_ren_comp _ ρ ρ')).
  Qed.

End Renaming.

Arguments rename {Sg m} t {n} ρ.

(** Weakening [λx. λy. x y] into a scope of one variable leaves it
    unchanged; renaming [λy. z y] sends the free [z] along [ρ]. *)
Example rename_lam_apply
  : lam_tree (rename lam_apply (Empty_rec : Fin 0 -> Fin 1)) = lam_tree lam_apply
  := idpath.

Example rename_lam_free
  : lam_tree (rename (lam_abs (lam_app (tvar var1) (tvar var0)) : Tm lam_sig 2)
                (fun x : Fin 2 => match x with inl _ => var0 | inr _ => var1 : Fin 3 end))
    = lt_abs (lt_app (lt_var 2) (lt_var 0))
  := idpath.
