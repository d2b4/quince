(** Heyting algebras as thin cartesian closed categories, and the
    interpretation of λ-terms with unit, products and functions in them.
    A preorder is a precategory with at most one morphism between two
    objects ([preorder_precategory]); in it a greatest element is a
    terminal object, a greatest lower bound a product, and an element
    [e x y] with [e x y ⊓ x ≤ y] and [z ⊓ x ≤ y -> z ≤ e x y] an
    exponential. The universal properties hold because each hom is a
    proposition, so only the existence of the mediating morphism is to
    be shown. A Heyting algebra, ordered by [x ⊓ y = x], is such a
    preorder with [⊤], [⊓] and [himp]. Reading a term of [A] in context
    [Γ] there gives the inequality [⟦Γ⟧ ≤ ⟦A⟧]: the proof-irrelevant
    shadow of soundness. A closed term of [A] makes [⟦A⟧ = ⊤], so a type
    false under one valuation in [Bool] has no closed term.
    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, the example
    after Definition 78 (p. 55): Boolean algebras seen as categories are
    cartesian closed, products being conjunctions, evaluation modus
    ponens "(A ⇒ B) ∧ A ≤ B" and couniversality the deduction theorem
    "C ∧ A ≤ B ⟺ C ≤ A ⇒ B". The paper states it for Boolean algebras
    with [A ⇒ B := ¬A ∨ B]; here it is stated for Heyting algebras, of
    which every Boolean algebra is one ([Hierarchy/Heyting]).

    Contents:
    1. Thin cartesian closed categories from a preorder
    2. Heyting algebras, and a term gives an inequality
    3. Bool: a type with no closed term

    Layer: Logic.
    Dependencies: ProductLambda, ProductInterp; Categories Category,
    Terminal, BinProduct, Exponential, CartesianClosed; Hierarchy
    Operations, Notations, Orders, OrderStructures, Lattice, LatticeOrder,
    BoundedLattice, Heyting, List; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders OrderStructures Lattice LatticeOrder
  BoundedLattice Heyting List.
From Quince.Categories Require Import Category Terminal BinProduct Exponential CartesianClosed.
From Quince.Logic Require Import ProductLambda ProductInterp.
Local Open Scope hierarchy_scope.

(** * 1. Thin cartesian closed categories from a preorder *)

Section Thin.

  Context (P : Preorder).

  Local Notation PC := (preorder_precategory P).

  Local Instance ishprop_hom_thin (a b : PC) : IsHProp (hom a b)
    := @preorder_mere _ _ (preorder_is_preorder P) a b.

  (** A greatest element is terminal. *)
  Definition thin_isterminal (t : P) (ht : forall x : P, x ≤ t) : @IsTerminal PC t.
  Proof. intro a. exact (contr_inhabited_hprop _ (ht a)). Qed.

  Context (m : P -> P -> P) (m_l : forall x y : P, m x y ≤ x) (m_r : forall x y : P, m x y ≤ y)
    (m_case : forall x y z : P, z ≤ x -> z ≤ y -> z ≤ m x y).

  (** A greatest lower bound is a product. *)
  Definition thin_binproduct (a b : P) : @BinProduct PC a b.
  Proof.
    refine (Build_BinProduct PC a b (m a b) (m_l a b) (m_r a b) _).
    intros c f g. apply contr_inhabited_hprop; [exact _|].
    exact (m_case a b c f g; (path_ishprop _ _, path_ishprop _ _)).
  Defined. (* data: its object, the meet, computes *)

  Definition thin_prods : BinProducts PC := thin_binproduct.

  Example thin_prods_ob (a b : P) : prod_ob thin_prods a b = m a b := idpath.

  Context (e : P -> P -> P) (e_eval : forall x y : P, m (e x y) x ≤ y)
    (e_lam : forall x y z : P, m z x ≤ y -> z ≤ e x y).

  (** Modus ponens is evaluation, the deduction theorem currying. *)
  Definition thin_exponential (a b : PC) : Exponential thin_prods a b.
  Proof.
    refine (@Build_Exponential PC thin_prods a b (e a b) (e_eval a b) _).
    intros c f. apply contr_inhabited_hprop; [exact _|].
    exact (e_lam a b c f; path_ishprop _ _).
  Defined. (* data: its object computes *)

  Definition thin_ccc (t : P) (ht : forall x : P, x ≤ t) : CartesianClosed PC
    := Build_CartesianClosed PC t (thin_isterminal t ht) thin_prods thin_exponential.

  Example thin_ccc_exp_ob (t : P) (ht : forall x : P, x ≤ t) (a b : P)
    : exp_ob (ccc_exps PC (thin_ccc t ht) a b) = e a b := idpath.

End Thin.

(** * 2. Heyting algebras, and a term gives an inequality *)

Section HeytingCCC.

  Context {H : Type} `{IsHeytingAlgebra H}.

  (** [H] ordered by [x ⊓ y = x]. *)
  Definition heyting_preorder : Preorder := Build_Preorder H _ _.

  Example heyting_preorder_le (x y : heyting_preorder) : (x ≤ y) = (x ⊓ y = x) := idpath.

  Definition heyting_ccc : CartesianClosed (preorder_precategory heyting_preorder)
    := thin_ccc heyting_preorder meet meet_le_l meet_le_r meet_le_case himp himp_eval
         (fun x y z => himp_adjoint_r) top le_top.

  Example heyting_ccc_punit {B : HSet} (v : B -> H)
    : @pty_interp B _ heyting_ccc v punit = ⊤ := idpath.

  Example heyting_ccc_pprod {B : HSet} (v : B -> H) (A A' : ptype_hset B)
    : @pty_interp B _ heyting_ccc v (pprod A A')
      = @pty_interp B _ heyting_ccc v A ⊓ @pty_interp B _ heyting_ccc v A'
    := idpath.

  Example heyting_ccc_parr {B : HSet} (v : B -> H) (A A' : ptype_hset B)
    : @pty_interp B _ heyting_ccc v (parr A A')
      = himp (@pty_interp B _ heyting_ccc v A) (@pty_interp B _ heyting_ccc v A')
    := idpath.

  (** A term of [A] in [Γ] gives [⟦Γ⟧ ≤ ⟦A⟧], the context read as the
      meet of its types with [⊤]. *)
  Corollary ptm_heyting_le {B : HSet} (v : B -> H) {Γ : list (ptype_hset B)}
    {A : ptype_hset B} (t : ptm B Γ A)
    : @pctx_interp B _ heyting_ccc v Γ ≤ @pty_interp B _ heyting_ccc v A.
  Proof. exact (ptm_interp heyting_ccc v t). Qed.

  (** A closed term of [A] makes [A] valid: [⟦A⟧ = ⊤]. *)
  Corollary ptm_heyting_valid {B : HSet} (v : B -> H) {A : ptype_hset B} (t : ptm B nil A)
    : @pty_interp B _ heyting_ccc v A = ⊤.
  Proof. exact (antisymm_lattice_le _ _ (le_top _) (ptm_heyting_le v t)). Qed.

End HeytingCCC.

(** * 3. Bool: a type with no closed term *)

Example heyting_ccc_bool
  : @pty_interp (Build_HSet Bool) _ heyting_ccc idmap (parr (pbase true) (pbase false)) = false
  := idpath.

(** With base types read as themselves in [Bool], [true → false] is
    [false], so it has no closed term. *)
Example ptm_heyting_unprovable
  (t : ptm (Build_HSet Bool) nil (parr (pbase true) (pbase false))) : Empty
  := false_ne_true (ptm_heyting_valid idmap t).
