(** Strict morphisms of categories with families preserving Π-types.
    A strict morphism [F] from [M] to [N] carries a type [B] over
    [Γ.A] to the type [F B] over [F Γ . F A] ([cm_ty_ext]) and a term
    of [B] to a term of it ([cm_tm_ext]), both along [F]'s path
    [F (Γ.A) = F Γ . F A]. It preserves Π-structures when it sends
    [Π(A, B)] to [Π(F A, F B)] and [λ(b)] to [λ(F b)] ([PreservesPi]).
    Then it sends [λ⁻¹(c)] to [λ⁻¹(F c)], [λ] being an equivalence.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 5.3.1 (page 40), after Definition 28, where a
    strict cwf-morphism preserves a Π-structure when it maps the
    components of the source to those of the target on the nose, and
    Theorem 10 (page 43).

    Contents:
    1. Types and terms over a comprehension
    2. Π-types

    Layer: TypeTheory.
    Dependencies: CwF, CwFPi, CwFMorphism; Categories Category, Functor,
    Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFPi CwFMorphism.

Section Preserves.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (F : CwFMor M N).

  (** * 1. Types and terms over a comprehension *)

  (** [F B] as a type over [F Γ . F A]. *)
  Definition cm_ty_ext {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
    : cwf_ty N (cwf_ext N (cm_fun F Γ) (cm_ty F A))
    := transport (fun Δ : D => cwf_ty N Δ) (cm_ext F Γ A) (cm_ty F B).

  (** [F b] as a term of [F B] over [F Γ . F A]. *)
  Definition cm_tm_ext {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)}
    (b : cwf_tm M (cwf_ext M Γ A; B))
    : cwf_tm N (cwf_ext N (cm_fun F Γ) (cm_ty F A); cm_ty_ext B)
    := transportD (fun Δ : D => cwf_ty N Δ) (fun Δ B' => cwf_tm N (Δ; B')) (cm_ext F Γ A)
         (cm_ty F B) (cm_tm F b).

  (** * 2. Π-types *)

  Record PreservesPi (P : PiStr M) (P' : PiStr N) := {
    pres_pi_ty : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)),
      cm_ty F (pi_ty P A B) = pi_ty P' (cm_ty F A) (cm_ty_ext B) ;
    pres_pi_lam : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
      (b : cwf_tm M (cwf_ext M Γ A; B)),
      transport (fun B' => cwf_tm N (cm_fun F Γ; B')) (pres_pi_ty Γ A B) (cm_tm F (pi_lam P b))
      = pi_lam P' (cm_tm_ext b) }.

  (** [F λ⁻¹(c) = λ⁻¹(F c)]. *)
  Lemma preserves_pi_unlam {P : PiStr M} {P' : PiStr N} (h : PreservesPi P P') {Γ : C}
    {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)} (c : cwf_tm M (Γ; pi_ty P A B))
    : cm_tm_ext (pi_unlam M P c)
      = pi_unlam N P'
          (transport (fun B' => cwf_tm N (cm_fun F Γ; B')) (pres_pi_ty _ _ h Γ A B) (cm_tm F c)).
  Proof.
    apply (@equiv_inj _ _ _ (pi_lam_equiv _ P' _ _ _)).
    refine ((pres_pi_lam _ _ h Γ A B _)^ @ _ @ (@eisretr _ _ _ (pi_lam_equiv _ P' _ _ _) _)^).
    exact (ap (fun c' => transport (fun B' => cwf_tm N (cm_fun F Γ; B')) _ (cm_tm F c'))
             (@eisretr _ _ _ (pi_lam_equiv _ P Γ A B) c)).
  Qed.

End Preserves.

Arguments pres_pi_ty {_ C D M N F P P'} h Γ A B : rename.
Arguments pres_pi_lam {_ C D M N F P P'} h Γ A B b : rename.

(** The identity morphism preserves each Π-structure. *)
Example cwfmor_id_preserves_pi `{Funext} {C : PreCategory} (M : CwF C) (P : PiStr M)
  : PreservesPi (cwfmor_id M) P P
  := @Build_PreservesPi _ _ _ M M (cwfmor_id M) P P (fun Γ A B => idpath) (fun Γ A B b => idpath).
