(** The [φ] of a pseudo cwf-transformation out of the term model is a
    natural isomorphism. For any pseudo cwf-transformation
    [(φ, ψ) : F ⇒ G], [φ_1 = !F⁻¹ · !G] is an isomorphism, as both
    [F1] and [G1] are isomorphic to the terminal context
    ([pt_phi_empty_isiso]); and if [φ_Γ] is one, so is
    [φ_{Γ.A} = ρ^F · ψ_A · φ_Γ⁺ · ρ^G⁻¹], a composite of isomorphisms
    ([pt_phi_ext_isiso]), the type isomorphism [ψ_A] giving one of
    context extensions ([ext_iso_of_ty_iso]). Every context of the term
    model is built from [1] by extensions, so by induction on the raw
    contexts [φ_X] is an isomorphism at every class [X]
    ([pt_phi_term_isiso]), and the pseudo cwf-transformation has an
    inverse ([term_pseudo_trans_inv]).

    Original, on Castellan, Clairambault and Dybjer, "Undecidability of
    equality in the free locally cartesian closed category (extended
    version)", Logical Methods in Computer Science 13(4), 2017, arXiv
    1504.03995v3, Definition 3.4 (page 7), as [CwFPseudoTrans] reads
    it; a step towards the 2-cell half of Theorem 10 of arXiv
    1904.00827v2 (page 43), whose 2-cell between two pseudo morphisms
    from the term model is [t_Q⁻¹ · t_Q'].

    Contents:
    1. [φ] at the terminal context and at extensions
    2. Out of the term model

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Categories Require Import Category Functor NaturalTransformation Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFCalculus CwFTermClasses CwFTermCategory
  CwFTermModel CwFTermAgree CwFPseudoMor CwFPseudoPreserves CwFDemocratic CwFPseudoTrans
  CwFPseudoTransInv.

(** * 1. [φ] at the terminal context and at extensions *)

Section Ext.

  Context `{Funext} {D : PreCategory} (N : CwF D).

  (** A type isomorphism [A ≅ B] over [Γ] gives [Γ.A ≅ Γ.B]. *)
  Definition ext_iso_of_ty_iso {Γ : D} {A B : cwf_ty N Γ} (i : Iso (C := ty_precategory N Γ) A B)
    : Iso (cwf_ext N Γ A) (cwf_ext N Γ B)
    := Build_Iso D _ _ (iso_mor i).1
         (Build_IsIso D _ _ _ (iso_inv (iso_is_iso i)).1
            (ap pr1 (iso_sect (iso_is_iso i))) (ap pr1 (iso_retr (iso_is_iso i)))).

  Example ext_iso_of_ty_iso_mor {Γ : D} {A B : cwf_ty N Γ}
    (i : Iso (C := ty_precategory N Γ) A B)
    : iso_mor (ext_iso_of_ty_iso i) = (iso_mor i).1 := idpath.

End Ext.

Section Phi.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} {P Q : PseudoCwFData M N}
    (s : PseudoCwFTrans P Q).

  (** [φ_1 = !F⁻¹ · !G]. *)
  Lemma pt_phi_empty_eq
    : pt_phi s (cwf_empty M) = cat_comp (pm_bang_inv P) (iso_mor (pm_bang Q)).
  Proof.
    rewrite (bang_inv_nat (pt_phi s)), assoc'. unfold pm_bang_inv.
    rewrite (iso_retr (iso_is_iso (pm_bang Q))). exact (id_right _)^.
  Qed.

  Lemma pt_phi_empty_isiso : IsIso (pt_phi s (cwf_empty M)).
  Proof.
    rewrite pt_phi_empty_eq.
    exact (iso_is_iso (iso_comp (iso_inverse (pm_bang P)) (pm_bang Q))).
  Qed.

  (** [φ_{Γ.A} = ρ^F · ψ_A · φ_Γ⁺ · ρ^G⁻¹] is an isomorphism when [φ_Γ] is. *)
  Lemma pt_phi_ext_isiso (Γ : C) (A : cwf_ty M Γ) (h : IsIso (pt_phi s Γ))
    : IsIso (pt_phi s (cwf_ext M Γ A)).
  Proof.
    rewrite (pt_coh s Γ A).
    exact (iso_is_iso (iso_comp (iso_comp (iso_comp (pm_rho P Γ A)
                                             (ext_iso_of_ty_iso N (pt_psi s Γ A)))
                                   (cwf_ext_iso N (Build_Iso D _ _ _ h) (pm_ty Q A)))
                         (iso_inverse (pm_rho Q Γ A)))).
  Qed.

End Phi.

(** * 2. Out of the term model *)

Section Term.

  Context `{Univalence} {D : PreCategory} {N : CwF D} {P Q : PseudoCwFData term_cwf N}
    (s : PseudoCwFTrans P Q).

  (** [φ_X] is an isomorphism at every member [X] of a raw context. *)
  Lemma pt_phi_term_isiso_at (Γ : RCtx) : forall X : TCtxU false, CIn X Γ -> IsIso (pt_phi s X).
  Proof.
    induction Γ as [| Γ IH A].
    - intros X m. destruct (pin_path _ cin_one m). exact (pt_phi_empty_isiso s).
    - intros Y n. pose proof (cin_ext_inv n) as w. strip_truncations.
      destruct w as [X [T [[m mT] e]]]. destruct e.
      exact (pt_phi_ext_isiso s X T (IH X m)).
  Qed.

  (** [φ] is a natural isomorphism. *)
  Theorem pt_phi_term_isiso (X : TCtxU false) : IsIso (pt_phi s X).
  Proof.
    pose proof (pin_exists _ X) as w. strip_truncations. destruct w as [Γ m].
    exact (pt_phi_term_isiso_at Γ X m).
  Qed.

  (** Its inverse. *)
  Definition term_pseudo_trans_inv : PseudoCwFTrans Q P := pseudo_trans_inv s pt_phi_term_isiso.

  Example term_pseudo_trans_inv_phi (X : TCtxU false)
    : pt_phi term_pseudo_trans_inv X = iso_inv (pt_phi_term_isiso X) := idpath.

End Term.
