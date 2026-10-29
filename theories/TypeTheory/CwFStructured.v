(** The category with families of types with a structure. Given a cwf
    [M] and a functor [P] from the elements of its presheaf of types to
    sets, a structure [P (Γ, A)] on each type, carried along every
    substitution, the types over [Γ] of the new cwf are the pairs
    [(A, w)] of a type of [M] and a structure on it. Terms, contexts,
    comprehension, projection and variable are those of [M]: terms are
    [M]'s terms precomposed with the forgetful map of elements, so the
    universal property of comprehension is [M]'s up to a path between
    two proofs of one equation of types, which lie in a set. Forgetting
    the structure is a strict morphism to [M].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Definition 5.8, page 10: [Fib Γ] is the type of pairs [(A, α)] of a
    family and a fibration structure, re-indexed by
    [(A, α)[γ] = (A ∘ γ, α[γ])], with terms those of [A].

    Contents:
    1. Types with a structure
    2. The cwf and its projection

    Layer: TypeTheory.
    Dependencies: CwF, CwFMorphism; Categories Category, Functor,
    NaturalTransformation, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism.

Section Structured.

  Context `{Funext} {C : PreCategory} (M : CwF C)
    (P : Functor (elements (cwf_ty M)) hset_precategory).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Types with a structure *)

  (** The action of [P] along [s], landing at any type equal to [A[s]]. *)
  Lemma fmor_along {Γ Δ : opposite C} (s : hom Γ Δ) {A : Ty Γ} {B : Ty Δ}
    (e : fmor Ty s A = B) (w : P (Γ; A))
    : transport (fun B' => P (Δ; B')) e (@fmor _ _ P (Γ; A) (Δ; fmor Ty s A) (s; idpath) w)
      = @fmor _ _ P (Γ; A) (Δ; B) (s; e) w.
  Proof. destruct e. reflexivity. Qed.

  Definition str_ty_ob (Γ : opposite C) : HSet := Build_HSet {A : Ty Γ & P (Γ; A)}.

  Definition str_ty_mor {Γ Δ : opposite C} (s : hom Γ Δ) (z : str_ty_ob Γ) : str_ty_ob Δ
    := (fmor Ty s z.1; @fmor _ _ P (Γ; z.1) (Δ; fmor Ty s z.1) (s; idpath) z.2).

  Definition str_ty : Functor (opposite C) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite C) hset_precategory str_ty_ob
               (fun Γ Δ s => str_ty_mor s) _ _).
    - intro Γ. apply path_forall; intros [A w].
      snapply path_sigma; [exact (ap10 (fmor_id Ty Γ) A) |].
      refine (fmor_along _ _ w @ _).
      refine (_ @ ap10 (fmor_id P (Γ; A)) w). apply (ap (fun g => fmor P g w)).
      apply path_elem_mor. reflexivity.
    - intros Γ Δ Θ s u. apply path_forall; intros [A w].
      snapply path_sigma; [exact (ap10 (fmor_comp Ty s u) A) |].
      refine (fmor_along _ _ w @ _).
      refine (_ @ ap10 (fmor_comp P _ _) w). apply (ap (fun g => fmor P g w)).
      apply path_elem_mor. reflexivity.
  Defined. (* data: structured types are substituted by str_ty_mor *)

  Example str_ty_subst {Γ Δ : C} (s : hom Δ Γ) (A : str_ty Γ)
    : (ty_subst str_ty s A).1 = ty_subst Ty s A.1 := idpath.

  Definition str_forget : NatTrans str_ty Ty
    := Build_NatTrans _ _ str_ty Ty (fun Γ z => z.1) (fun Γ Δ s => idpath).

  (** The terms of [(A, w)] are those of [A]. *)
  Definition str_tm : Functor (elements str_ty) hset_precategory
    := functor_compose (elements_on_nattrans str_forget) Tm.

  Example str_tm_ob (Γ : C) (A : str_ty Γ) : str_tm (Γ; A) = Tm (Γ; A.1) := idpath.

  (** * 2. The cwf and its projection *)

  Lemma isequiv_str_ext_map (Γ : C) (A : str_ty Γ) (Δ : C)
    : IsEquiv (cwf_ext_map str_ty str_tm (A := A) (cwf_p M Γ A.1) (cwf_q M Γ A.1) Δ).
  Proof.
    snapply (isequiv_homotopic
               (cwf_ext_map Ty Tm (A := A.1) (cwf_p M Γ A.1) (cwf_q M Γ A.1) Δ)).
    - exact (cwf_ext_equiv M Γ A.1 Δ).
    - intro u. unfold cwf_ext_map. snapply path_sigma; [reflexivity |]. cbn.
      rewrite (transport_compose (fun B : Ty Δ => Tm (Δ; B)) pr1).
      apply (ap (fun e => transport (fun B => Tm (Δ; B)) e _)). apply path_ishprop.
  Defined. (* computes: substitution extension is M's *)

  Definition str_cwf : CwF C
    := Build_CwF _ C str_ty str_tm (cwf_empty M) (cwf_empty_terminal M)
         (fun Γ A => cwf_ext M Γ A.1) (fun Γ A => cwf_p M Γ A.1) (fun Γ A => cwf_q M Γ A.1)
         isequiv_str_ext_map.

  Example str_cwf_ext (Γ : C) (A : cwf_ty str_cwf Γ) : cwf_ext str_cwf Γ A = cwf_ext M Γ A.1
    := idpath.

  (** Substitution extension is [M]'s. *)
  Example str_cwf_pair {Γ Δ : C} (A : cwf_ty str_cwf Γ) (s : hom Δ Γ)
    (a : cwf_tm str_cwf (Δ; ty_subst (cwf_ty str_cwf) s A))
    : cwf_pair str_cwf s a = cwf_pair M (A := A.1) s a := idpath.

  (** Forgetting the structure, a strict morphism. *)
  Definition str_proj : CwFMor str_cwf M
    := @Build_CwFMor _ _ _ str_cwf M (functor_identity C) (fun Γ A => A.1)
         (fun Γ Δ s A => idpath) (fun Γ A a => a) (fun Γ Δ s A a => idpath) idpath
         (fun Γ A => idpath) (fun Γ A => idpath).

  Example str_proj_ty (Γ : C) (A : cwf_ty str_cwf Γ) : cm_ty str_proj A = A.1 := idpath.

End Structured.
