(** The simply typed category with families of a category with
    products. For a precategory [C] with a terminal object, chosen
    binary products, a set [S] of base types and an interpretation
    [I : S -> C], the types in every context are [S], not changed by
    substitution; a term of [A] in [Γ] is a morphism [Γ -> I A],
    substituted by precomposition; and [Γ.A] is the product
    [Γ × I A], with [p] and [q] its projections. Context comprehension
    is the universal property of the product, and substitution
    extension is pairing.

    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Definition 9 (page 17): a simply typed
    cwf is a cwf whose types do not depend on the context, here as a
    category with families of [CwF] with a constant presheaf of types;
    and the second construction on page 22, before Definition 15: the
    contexts are [C] itself and comprehension is the product.
    Definition 15's [L(C)], whose contexts are lists of objects, is not
    built, and the types are a set [S] interpreted by [I : S -> C], not
    the objects of [C], which need not form a set.

    Contents:
    1. Terms as morphisms
    2. The category with families

    Layer: TypeTheory.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Terminal BinProduct Elements Presheaf.
From Quince.TypeTheory Require Import CwF.

Section Simple.

  Context `{Funext} {C : PreCategory} (one : C) (hone : IsTerminal one)
    (prod : forall a b : C, BinProduct a b) (S : HSet) (I : S -> C).

  Local Notation Ty := (constant_presheaf C S).

  (** * 1. Terms as morphisms *)

  Definition simple_tm_fmor {a b : elements Ty} (f : hom a b)
    : @hom C _ a.1 (I a.2) -> @hom C _ b.1 (I b.2)
    := fun x => transport (fun B => @hom C _ b.1 (I B)) f.2 (@cat_comp C _ _ b.1 a.1 (I a.2) f.1 x).

  Definition simple_tm : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory
               (fun a => Build_HSet (@hom C _ a.1 (I a.2))) (@simple_tm_fmor) _ _).
    - intros [Γ A]. apply path_forall. intro x. exact (id_left x).
    - intros [Γ A] [Δ B] [Θ K] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. apply path_forall. intro x. exact (assoc' u s x).
  Defined. (* data: terms are substituted by precomposition *)

  Example simple_tm_subst {Γ Δ : C} (s : hom Δ Γ) (A : S) (x : hom Γ (I A))
    : tm_subst Ty simple_tm s (A := A) x = cat_comp s x := idpath.

  (** * 2. The category with families *)

  Definition simple_ext_inv {Γ Δ : C} {A : S} (sa : {s : hom Δ Γ & hom Δ (I A)})
    : hom Δ (bp_ob (prod Γ (I A)))
    := bp_pair (prod Γ (I A)) sa.1 sa.2.

  Lemma isequiv_simple_ext_map (Γ : C) (A : S) (Δ : C)
    : IsEquiv (cwf_ext_map Ty simple_tm (A := A) (bp_pr1 (prod Γ (I A))) (bp_pr2 (prod Γ (I A))) Δ).
  Proof.
    snapply (isequiv_adjointify _ simple_ext_inv).
    - intros [s a]. snapply path_sigma.
      + exact (bp_pair_pr1 _ s a).
      + refine (transport_const _ _ @ _). exact (bp_pair_pr2 _ s a).
    - intro u. apply bp_unique.
      + exact (bp_pair_pr1 _ _ _).
      + exact (bp_pair_pr2 _ _ _).
  Defined. (* computes: substitution extension is its inverse, pairing *)

  Definition simple_cwf : CwF C
    := Build_CwF _ C Ty simple_tm one hone (fun Γ A => bp_ob (prod Γ (I A)))
         (fun Γ A => bp_pr1 (prod Γ (I A))) (fun Γ A => bp_pr2 (prod Γ (I A)))
         isequiv_simple_ext_map.

  (** Substitution extension is pairing. *)
  Example simple_pair {Γ Δ : C} (A : S) (s : hom Δ Γ) (a : hom Δ (I A))
    : cwf_pair simple_cwf (A := A) s a = bp_pair (prod Γ (I A)) s a := idpath.

End Simple.

(** In sets with base types interpreted as [nat] and [Unit], the
    extension of a context by [nat] is the product with [nat]. *)
Example simple_cwf_hset_ext `{Funext} (Γ : HSet)
  : cwf_ext (simple_cwf (C := hset_precategory) unit_hset isterminal_unit binproduct_hset (Build_HSet Bool)
               (fun b => if b then Build_HSet nat else unit_hset)) Γ true
    = prod_hset Γ (Build_HSet nat)
  := idpath.
