(** Modules over the syntax. A set-valued module [M] over the syntax
    relative monad of a signature can be derived [k] times: the derived
    module has [M (k + n)] at [n] and substitutes by [σ] lifted past [k]
    bound variables. The domain module of an operation is the product,
    over its argument positions, of the syntax derived by the number of
    variables each binds, and the operation is a module morphism from
    it into the syntax: substituting into [op ts] is substituting into
    each [ts i] under its binders, by computation. So the syntax, with
    its operations, is a representation of its signature.

    Original, following Ahrens, "Modules over relative monads for
    syntax and semantics", arXiv 1107.5252v3, Definitions 25, 27, 32, 34
    and 35 (pages 11-13), for the relative monad on [Fin] in sets in
    place of Ahrens's [Δ : Set -> Pre], and arities a family of binder
    counts over a type of positions, as in [Binding].

    Contents:
    1. Derived modules
    2. The domain module of an operation
    3. Operations as module morphisms

    Layer: TypeTheory.
    Dependencies: Binding, Substitution, SyntaxMonad; Categories
    Category, RelativeMonad, RelativeModule,
    RelativeModuleConstructions; Hierarchy FinSets; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category RelativeMonad RelativeModule
  RelativeModuleConstructions.
From Quince.TypeTheory Require Import Binding Substitution SyntaxMonad.

Section SyntaxModule.

  Context `{Funext} (Sg : BindingSig) `{IsHSet (sig_op Sg)}.

  Local Notation T := (syntax_relmonad Sg).

  (** * 1. Derived modules *)

  (** [M^(k)], with [M (k + n)] at [n]. *)
  Definition syntax_derived (M : RelModule T hset_precategory) (k : nat)
    : RelModule T hset_precategory.
  Proof.
    srefine (Build_RelModule _ _ fin_functor T hset_precategory (fun n => M (k + n)%nat)
               (fun m n σ => mbind M (lift_sub k σ)) _ _).
    - intro m. refine (ap (mbind M) _ @ mbind_eta M (k + m)%nat).
      apply path_forall. exact (lift_sub_var k).
    - intros l m n σ τ. refine (mbind_mbind M _ _ @ ap (mbind M) _).
      apply path_forall. exact (lift_sub_comp k σ τ).
  Defined. (* data: its substitution is computed with *)

  Example syntax_derived_mbind (M : RelModule T hset_precategory) (k : nat) {m n : nat}
    (σ : Fin m -> Tm Sg n) (u : M (k + m)%nat)
    : mbind (syntax_derived M k) σ u = mbind M (lift_sub k σ) u := idpath.

  (** The syntax derived once substitutes under one binder. *)
  Example syntax_derived_once {m n : nat} (σ : Fin m -> Tm Sg n) (t : Tm Sg (S m))
    : mbind (syntax_derived (tautological_module T) 1) σ t = subst t (lift_sub 1 σ) := idpath.

  (** * 2. The domain module of an operation *)

  (** The product over [c]'s argument positions [i] of the syntax
      derived [sig_bind c i] times. *)
  Definition syntax_dom (c : sig_op Sg) : RelModule T hset_precategory
    := relmodule_product (fun i : Fin (sig_arity c) =>
         syntax_derived (tautological_module T) (sig_bind c i)).

  Example syntax_dom_ob (c : sig_op Sg) (n : nat)
    : syntax_dom c n = Build_HSet (forall i, Tm Sg (sig_bind c i + n)) := idpath.

  (** * 3. Operations as module morphisms *)

  Definition syntax_op (c : sig_op Sg) : RelModuleMor (syntax_dom c) (tautological_module T)
    := (fun n ts => top c ts; fun m n σ => idpath).

  Example syntax_op_component (c : sig_op Sg) (n : nat) (ts : forall i, Tm Sg (sig_bind c i + n))
    : (syntax_op c).1 n ts = top c ts := idpath.

  (** Substituting into an operation is substituting into its
      arguments, each under its binders: [syntax_op c] commutes with
      the substitutions. *)
  Lemma syntax_op_subst (c : sig_op Sg) {m n : nat} (ts : forall i, Tm Sg (sig_bind c i + m))
    (σ : Fin m -> Tm Sg n)
    : subst (top c ts) σ = top c (fun i => mbind (syntax_derived (tautological_module T) _) σ (ts i)).
  Proof. exact (ap10 ((syntax_op c).2 m n σ) ts)^. Qed.

End SyntaxModule.
