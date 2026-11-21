(** Finite product types in a category with families, on closed
    types. An [N₁]-structure is a closed type [N₁] with a term [0₁] in
    every context equal to every other term of [N₁]. A ×-structure
    gives, for closed types [A] and [B], a closed type [A × B] with
    term formers [fst], [snd] and [⟨-, -⟩] satisfying
    [fst ⟨a, b⟩ = a], [snd ⟨a, b⟩ = b], [⟨fst c, snd c⟩ = c] and
    [⟨a, b⟩[γ] = ⟨a[γ], b[γ]⟩]. Pairing is then an equivalence
    [Tm(Γ, A) × Tm(Γ, B) ≃ Tm(Γ, A × B)] (Remark 6), the projections
    commute with substitution, and so does [0₁]. In a simply typed
    category with families every type is closed, so these are
    Definitions 11 and 12's structures on its set of types.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definitions 11 and 12 and Remark 6 (page 20), stated
    on closed types as [CwFArrow] states Definition 22.

    Contents:
    1. [N₁]-structures
    2. ×-structures
    3. Pairing an equivalence; the projections under substitution

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CwF SimplyTyped.

Section ProductTypes.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).
  Local Notation csub := (closed_tm_subst M).

  (** * 1. [N₁]-structures *)

  Record N1Str := {
    n1_ty : Ty1 ;
    n1_tm : forall Γ : C, Tm (Γ; cty Γ n1_ty) ;
    n1_unique : forall (Γ : C) (c : Tm (Γ; cty Γ n1_ty)), c = n1_tm Γ }.

  (** The terms of [N₁] in [Γ] are [0₁] alone. *)
  Definition contr_n1 (U : N1Str) (Γ : C) : Contr (Tm (Γ; cty Γ (n1_ty U)))
    := Build_Contr _ (n1_tm U Γ) (fun c => (n1_unique U Γ c)^).

  Example contr_n1_center (U : N1Str) (Γ : C) : @center _ (contr_n1 U Γ) = n1_tm U Γ := idpath.

  (** [0₁[γ] = 0₁]. *)
  Lemma n1_tm_subst (U : N1Str) {Γ Δ : C} (s : hom Δ Γ) : csub s (n1_tm U Γ) = n1_tm U Δ.
  Proof. exact (n1_unique U Δ _). Qed.

  (** * 2. ×-structures *)

  Record ProdStr := {
    prod_ty : Ty1 -> Ty1 -> Ty1 ;
    prod_fst : forall (Γ : C) (A B : Ty1), Tm (Γ; cty Γ (prod_ty A B)) -> Tm (Γ; cty Γ A) ;
    prod_snd : forall (Γ : C) (A B : Ty1), Tm (Γ; cty Γ (prod_ty A B)) -> Tm (Γ; cty Γ B) ;
    prod_pair : forall (Γ : C) (A B : Ty1),
      Tm (Γ; cty Γ A) -> Tm (Γ; cty Γ B) -> Tm (Γ; cty Γ (prod_ty A B)) ;
    prod_fst_pair : forall (Γ : C) (A B : Ty1) (a : Tm (Γ; cty Γ A)) (b : Tm (Γ; cty Γ B)),
      prod_fst Γ A B (prod_pair Γ A B a b) = a ;
    prod_snd_pair : forall (Γ : C) (A B : Ty1) (a : Tm (Γ; cty Γ A)) (b : Tm (Γ; cty Γ B)),
      prod_snd Γ A B (prod_pair Γ A B a b) = b ;
    prod_pair_eta : forall (Γ : C) (A B : Ty1) (c : Tm (Γ; cty Γ (prod_ty A B))),
      prod_pair Γ A B (prod_fst Γ A B c) (prod_snd Γ A B c) = c ;
    prod_pair_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A B : Ty1)
      (a : Tm (Γ; cty Γ A)) (b : Tm (Γ; cty Γ B)),
      csub s (prod_pair Γ A B a b) = prod_pair Δ A B (csub s a) (csub s b) }.

  Context (P : ProdStr).

  Local Notation fst' := (prod_fst P _ _ _).
  Local Notation snd' := (prod_snd P _ _ _).
  Local Notation pair' := (prod_pair P _ _ _).

  (** * 3. Pairing an equivalence; the projections under substitution *)

  (** Remark 6: [Tm(Γ, A) × Tm(Γ, B) ≃ Tm(Γ, A × B)]. *)
  Definition prod_pair_equiv (Γ : C) (A B : Ty1)
    : Tm (Γ; cty Γ A) * Tm (Γ; cty Γ B) <~> Tm (Γ; cty Γ (prod_ty P A B))
    := equiv_adjointify (fun ab => prod_pair P Γ A B (fst ab) (snd ab))
         (fun c => (prod_fst P Γ A B c, prod_snd P Γ A B c))
         (prod_pair_eta P Γ A B)
         (fun ab => path_prod' (prod_fst_pair P Γ A B _ _) (prod_snd_pair P Γ A B _ _)).

  Example prod_pair_equiv_apply (Γ : C) (A B : Ty1) (a : Tm (Γ; cty Γ A)) (b : Tm (Γ; cty Γ B))
    : prod_pair_equiv Γ A B (a, b) = prod_pair P Γ A B a b := idpath.

  (** [fst(c)[γ] = fst(c[γ])]. *)
  Lemma prod_fst_subst {Γ Δ : C} (s : hom Δ Γ) {A B : Ty1} (c : Tm (Γ; cty Γ (prod_ty P A B)))
    : csub s (prod_fst P Γ A B c) = prod_fst P Δ A B (csub s c).
  Proof.
    refine ((prod_fst_pair P Δ A B _ _)^ @ _).
    refine (ap (prod_fst P Δ A B) (prod_pair_subst P Γ Δ s A B _ _)^ @ _).
    exact (ap (fun c' => prod_fst P Δ A B (csub s c')) (prod_pair_eta P Γ A B c)).
  Qed.

  (** [snd(c)[γ] = snd(c[γ])]. *)
  Lemma prod_snd_subst {Γ Δ : C} (s : hom Δ Γ) {A B : Ty1} (c : Tm (Γ; cty Γ (prod_ty P A B)))
    : csub s (prod_snd P Γ A B c) = prod_snd P Δ A B (csub s c).
  Proof.
    refine ((prod_snd_pair P Δ A B _ _)^ @ _).
    refine (ap (prod_snd P Δ A B) (prod_pair_subst P Γ Δ s A B _ _)^ @ _).
    exact (ap (fun c' => prod_snd P Δ A B (csub s c')) (prod_pair_eta P Γ A B c)).
  Qed.

End ProductTypes.

Arguments n1_ty {_ C M} U : rename.
Arguments n1_tm {_ C M} U Γ : rename.
Arguments n1_unique {_ C M} U Γ c : rename.
Arguments prod_ty {_ C M} P A B : rename.
Arguments prod_fst {_ C M} P {Γ A B} c : rename.
Arguments prod_snd {_ C M} P {Γ A B} c : rename.
Arguments prod_pair {_ C M} P {Γ A B} a b : rename.
Arguments prod_fst_pair {_ C M} P {Γ A B} a b : rename.
Arguments prod_snd_pair {_ C M} P {Γ A B} a b : rename.
Arguments prod_pair_eta {_ C M} P {Γ A B} c : rename.
Arguments prod_pair_subst {_ C M} P {Γ Δ} s {A B} a b : rename.
