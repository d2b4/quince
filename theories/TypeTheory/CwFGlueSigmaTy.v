(** The glued Σ-type. For a pseudo cwf-morphism [Q : N -> M], both
    cwfs with Σ-structures, a glued type [z = (A, B, ψ)] over
    [(Γ, X, φ)] and a glued type [z₂ = (A₂, B₂, ψ₂)] over its
    comprehension [(Γ.A, X.B, φ⁺)], the glued Σ-type is
    [(Σ(A, A₂), Σ(B, B₂), ψ_Σ)] ([glue_sig_ty]). Its isomorphism
    [ψ_Σ : Σ(A, A₂) ≅ Q(Σ(B, B₂))[φ]] is the isomorphism of types whose
    map of contexts compares two pullbacks of [F(p) : F(X.Σ(B, B₂)) -> FX]
    along [φ] ([glue_sig_ext_iso]): [Γ.Q(Σ(B, B₂))[φ]], the comprehension
    of [(Q(Σ(B, B₂))[φ], Σ(B, B₂), id)], and [Γ.Σ(A, A₂)], which is
    [Γ.A.A₂], a pasting of two glued comprehensions, moved along
    [Γ.A.A₂ ≅ Γ.Σ(A, A₂)] in [M] and [X.B.B₂ ≅ X.Σ(B, B₂)] in [N]. So
    [φ⁺] for the glued Σ-type is [⟨⟨p, fst q⟩, snd q⟩ · φ⁺⁺ · F⟨p · p,
    ⟨q[p], q⟩⟩] ([glue_sig_plus]), and [ψ_Σ] is the only isomorphism
    with that property ([glue_sig_iso_unique]).

    Original. A step of the gluing route to the 2-cell of Castellan,
    Clairambault and Dybjer, "Undecidability of equality in the free
    locally cartesian closed category (extended version)", Logical
    Methods in Computer Science 13(4), 2017, arXiv 1504.03995v3, section
    3.4.1 (page 11), in place of that paper's induction on the rules.
    That paper builds [ψ] for [Σ(A, B)] from the isomorphism
    [s_{A,B} : Q(Σ(A, B)) ≅ Σ(QA, QB[ρ⁻¹])] of Castellan, Clairambault
    and Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Proposition 8 (page 37),
    [CwFPseudoSigma.pseudo_sigma_iso]; its map of contexts is also built
    from [ρ] and the comprehension isomorphisms of Σ-types, as here.

    Contents:
    1. The glued Σ-type
    2. Its isomorphism characterised by φ⁺

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Iso.
From Quince.TypeTheory Require Import CwF CwFTypeCat CwFPseudoMor CwFSigma CwFSigmaExt
  CwFPseudoSigma CwFGlueTy CwFGlueLift CwFGlueExt CwFGluePb.

Section GlueSigma.

  Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D} (P : PseudoCwFMor N M)
    (SM : SigmaStr M) (SN : SigmaStr N).

  Local Notation F := (pm_fun P).
  Local Notation TyM := (cwf_ty M).

  Context {x : glue_ctx P} (z : GlueTy P x) (z₂ : GlueTy P (cwf_glue_ext P x z)).

  Local Notation Γ := x.1.
  Local Notation X := x.2.1.
  Local Notation φ := x.2.2.
  Local Notation A := z.1.
  Local Notation B := z.2.1.
  Local Notation A₂ := z₂.1.
  Local Notation B₂ := z₂.2.1.
  Local Notation φp := (glue_plus P φ A B z.2.2).
  Local Notation φpp := (glue_plus P φp A₂ B₂ z₂.2.2).

  (** * 1. The glued Σ-type *)

  (** [Σ(B, B₂)], over [X]. *)
  Definition glue_sig_n : cwf_ty N X := sig_ty SN B B₂.

  (** [(Γ.A.A₂, φ⁺⁺)] is a pullback of [F(p · p)] along [φ]. *)
  Definition glue_sig_pb_ext
    : GluePb F φ (cat_comp (cwf_p N _ B₂) (cwf_p N X B)) (cat_comp (cwf_p M _ A₂) (cwf_p M Γ A))
        φpp
    := gpb_paste F φ (glue_ext_pb P φ A B z.2.2) (glue_ext_pb P φp A₂ B₂ z₂.2.2).

  (** [(Γ.Σ(A, A₂), ⟨⟨p, fst q⟩, snd q⟩ · φ⁺⁺ · F⟨p · p, ⟨q[p], q⟩⟩)] is a pullback of [F(p)]. *)
  Definition glue_sig_pb_dom
    : GluePb F φ (cwf_p N X glue_sig_n)
        (cat_comp (sext_from M SM A A₂) (cat_comp (cwf_p M _ A₂) (cwf_p M Γ A)))
        (cat_comp (sext_from M SM A A₂) (cat_comp φpp (fmor F (sext_to N SN B B₂))))
    := gpb_iso_top F φ (iso_inverse (sigma_ext_iso M SM A A₂))
         (gpb_iso_base F φ (iso_inverse (sigma_ext_iso N SN B B₂)) (sext_from_pp N SN B B₂)
            glue_sig_pb_ext).

  (** [(Γ.Q(Σ(B, B₂))[φ], φ⁺)], the comprehension of [(Q(Σ(B, B₂))[φ], Σ(B, B₂), id)]. *)
  Definition glue_sig_pb_cod
    := glue_ext_pb P φ (ty_subst TyM φ (pm_ty P glue_sig_n)) glue_sig_n
         (iso_id (C := ty_precategory M Γ) _).

  (** [Γ.Σ(A, A₂) ≅ Γ.Q(Σ(B, B₂))[φ]], the comparison of the two pullbacks. *)
  Definition glue_sig_ext_iso
    : Iso (cwf_ext M Γ (sig_ty SM A A₂)) (cwf_ext M Γ (ty_subst TyM φ (pm_ty P glue_sig_n)))
    := gpb_iso F φ glue_sig_pb_dom glue_sig_pb_cod.

  Example glue_sig_ext_iso_mor
    : iso_mor glue_sig_ext_iso = gpb_cmp F φ glue_sig_pb_dom glue_sig_pb_cod := idpath.

  (** It lies over [Γ]. *)
  Lemma glue_sig_ext_iso_p
    : cat_comp (iso_mor glue_sig_ext_iso) (cwf_p M Γ _) = cwf_p M Γ (sig_ty SM A A₂).
  Proof. exact (gpb_cmp_pi F φ glue_sig_pb_dom glue_sig_pb_cod @ sext_from_pp M SM A A₂). Qed.

  (** [ψ_Σ : Σ(A, A₂) ≅ Q(Σ(B, B₂))[φ]]. *)
  Definition glue_sig_iso
    : Iso (C := ty_precategory M Γ) (sig_ty SM A A₂) (ty_subst TyM φ (pm_ty P glue_sig_n))
    := ty_iso_of_ext_iso M glue_sig_ext_iso glue_sig_ext_iso_p.

  Example glue_sig_iso_mor : (iso_mor glue_sig_iso).1 = iso_mor glue_sig_ext_iso := idpath.

  Definition glue_sig_ty : GlueTy P x := (sig_ty SM A A₂; (glue_sig_n; glue_sig_iso)).

  Example glue_sig_ty_m : glue_sig_ty.1 = sig_ty SM A A₂ := idpath.

  Example glue_sig_ty_n : glue_sig_ty.2.1 = sig_ty SN B B₂ := idpath.

  (** * 2. Its isomorphism characterised by φ⁺ *)

  (** [φ⁺] for [Σ(A, A₂)] is [⟨⟨p, fst q⟩, snd q⟩ · φ⁺⁺ · F⟨p · p, ⟨q[p], q⟩⟩]. *)
  Theorem glue_sig_plus
    : glue_plus P φ (sig_ty SM A A₂) glue_sig_n glue_sig_iso
      = cat_comp (sext_from M SM A A₂) (cat_comp φpp (fmor F (sext_to N SN B B₂))).
  Proof.
    refine (glue_plus_iso P φ _ _ _ @ _).
    exact (gpb_cmp_kappa F φ glue_sig_pb_dom glue_sig_pb_cod).
  Qed.

  (** [ψ_Σ] is the only isomorphism of types with that [φ⁺]. *)
  Theorem glue_sig_iso_unique
    (χ : Iso (C := ty_precategory M Γ) (sig_ty SM A A₂) (ty_subst TyM φ (pm_ty P glue_sig_n)))
    (e : glue_plus P φ (sig_ty SM A A₂) glue_sig_n χ
         = cat_comp (sext_from M SM A A₂) (cat_comp φpp (fmor F (sext_to N SN B B₂))))
    : χ = glue_sig_iso.
  Proof.
    apply path_iso. apply path_ext_over.
    apply (gpb_cmp_unique F φ glue_sig_pb_dom glue_sig_pb_cod).
    - exact ((iso_mor χ).2 @ (sext_from_pp M SM A A₂)^).
    - exact ((glue_plus_iso P φ _ _ χ)^ @ e).
  Qed.

End GlueSigma.
