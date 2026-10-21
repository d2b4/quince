(** Function types in a category with families, on closed types. A
    ⇒-structure gives, for closed types [A] and [A'], a closed type
    [A ⇒ A'] and an abstraction [λ] from the terms of [A'] in the
    context [Γ.A] onto the terms of [A ⇒ A'] in [Γ], an equivalence,
    stable under substitution: [λ(b)[s] = λ(b[s⁺])], where [s⁺] is the
    weakening of [s] by the closed type [A]. Application
    [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]] then satisfies β,
    [ap(λ(b), a) = b[⟨id, a⟩]], and [λ⁻¹] commutes with substitution. In a
    simply typed category with families every type is closed, so this
    is Definition 22's structure on its set of types.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 22 and Remark 8 (pages 26-27): the term
    formers [λ] and [ap] with their substitution laws and the β and η
    equations are stated, as Remark 8 describes, as [λ] being an
    isomorphism [Tm(− · A, A') ≅ Tm(−, A ⇒ A')] natural in the context,
    and application is defined from it, as in [CwFPi].

    Contents:
    1. Extension and weakening by a closed type
    2. ⇒-structures
    3. Application and β

    Layer: TypeTheory.
    Dependencies: CwF, SimplyTyped, CwFWeaken; Categories Category,
    Functor, Elements; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF SimplyTyped CwFWeaken.

Section Arrow.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation Ty1 := (Ty (cwf_empty M)).
  Local Notation cty := (closed_ty M).

  (** * 1. Extension and weakening by a closed type *)

  (** [Γ.A] for a closed type [A]. *)
  Definition cext (Γ : C) (A : Ty1) : C := cwf_ext M Γ (cty Γ A).

  Example cext_ext (Γ : C) (A : Ty1) : cext Γ A = cwf_ext M Γ (closed_ty M Γ A) := idpath.

  (** [s⁺ : Δ.A -> Γ.A], along [A[⟨⟩][s] = A[⟨⟩]]. *)
  Definition cweaken {Γ Δ : C} (s : hom Δ Γ) (A : Ty1) : hom (cext Δ A) (cext Γ A)
    := transport (fun X => hom (cwf_ext M Δ X) (cext Γ A)) (closed_ty_subst M s A)
         (cwf_weaken M s (cty Γ A)).

  Example cweaken_transport {Γ Δ : C} (s : hom Δ Γ) (A : Ty1)
    : cweaken s A = transport (fun X => hom (cwf_ext M Δ X) (cext Γ A)) (closed_ty_subst M s A)
                      (cwf_weaken M s (cty Γ A))
    := idpath.

  (** [⟨id, a⟩ : Γ -> Γ.A]. *)
  Definition cinst {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : hom Γ (cext Γ A) := cwf_inst M a.

  Example cinst_inst {Γ : C} {A : Ty1} (a : Tm (Γ; cty Γ A)) : cinst a = cwf_inst M a := idpath.

  (** * 2. ⇒-structures *)

  Record ArrowStr := {
    arr_ty : Ty1 -> Ty1 -> Ty1 ;
    arr_lam : forall (Γ : C) (A A' : Ty1),
      Tm (cext Γ A; cty (cext Γ A) A') -> Tm (Γ; cty Γ (arr_ty A A')) ;
    arr_lam_equiv : forall (Γ : C) (A A' : Ty1), IsEquiv (arr_lam Γ A A') ;
    arr_lam_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A A' : Ty1)
      (b : Tm (cext Γ A; cty (cext Γ A) A')),
      closed_tm_subst M s (arr_lam Γ A A' b)
      = arr_lam Δ A A' (closed_tm_subst M (cweaken s A) b) }.

  Context (P : ArrowStr).

  (** * 3. Application and β *)

  Definition arr_unlam {Γ : C} {A A' : Ty1}
    : Tm (Γ; cty Γ (arr_ty P A A')) -> Tm (cext Γ A; cty (cext Γ A) A')
    := @equiv_inv _ _ _ (arr_lam_equiv P Γ A A').

  (** [ap(c, a) = λ⁻¹(c)[⟨id, a⟩]]. *)
  Definition arr_app {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arr_ty P A A')))
    (a : Tm (Γ; cty Γ A)) : Tm (Γ; cty Γ A')
    := closed_tm_subst M (cinst a) (arr_unlam c).

  Example arr_app_unlam {Γ : C} {A A' : Ty1} (c : Tm (Γ; cty Γ (arr_ty P A A')))
    (a : Tm (Γ; cty Γ A)) : arr_app c a = closed_tm_subst M (cinst a) (arr_unlam c) := idpath.

  (** β: [ap(λ(b), a) = b[⟨id, a⟩]]. *)
  Theorem arr_beta {Γ : C} {A A' : Ty1} (b : Tm (cext Γ A; cty (cext Γ A) A'))
    (a : Tm (Γ; cty Γ A)) : arr_app (arr_lam P Γ A A' b) a = closed_tm_subst M (cinst a) b.
  Proof.
    exact (ap (closed_tm_subst M (cinst a)) (@eissect _ _ _ (arr_lam_equiv P Γ A A') b)).
  Qed.

  (** [λ⁻¹(c[s]) = λ⁻¹(c)[s⁺]]. *)
  Lemma arr_unlam_subst {Γ Δ : C} (s : hom Δ Γ) {A A' : Ty1} (c : Tm (Γ; cty Γ (arr_ty P A A')))
    : arr_unlam (closed_tm_subst M s c) = closed_tm_subst M (cweaken s A) (arr_unlam c).
  Proof.
    refine (ap (fun c0 => arr_unlam (closed_tm_subst M s c0))
              (@eisretr _ _ _ (arr_lam_equiv P Γ A A') c)^ @ _).
    exact (ap arr_unlam (arr_lam_subst P Γ Δ s A A' _) @ @eissect _ _ _ (arr_lam_equiv P _ _ _) _).
  Qed.

End Arrow.

Arguments cext {_ C} M Γ A.
Arguments cweaken {_ C} M {Γ Δ} s A.
Arguments arr_ty {_ C M} P A A' : rename.
Arguments arr_lam {_ C M} P {Γ A A'} b : rename.
Arguments arr_app {_ C M} P {Γ A A'} c a : rename.
