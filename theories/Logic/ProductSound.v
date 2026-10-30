(** Soundness of βη-conversion for the interpretation of λ-terms with
    unit, products and functions in a cartesian closed precategory:
    convertible terms are read as the same morphism. β for [→] is
    the substitution lemma at [b[a]] with the computation rule of
    currying, η for [→] its uniqueness, β for the projections and
    surjective pairing the laws of pairing, and η for [⊤] the
    uniqueness of morphisms to the terminal object. The interpretation
    therefore passes to terms up to conversion.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, p. 68 ("for
    any [t, u], [t =λ u ⟹ [[t]] = [[u]]]") and p. 70, where the β- and
    η-rules for [→] and [×] are checked from the substitution lemma and
    the equations of a cartesian closed category; the unit η is added
    with [⊤].

    Contents:
    1. Soundness
    2. Terms up to conversion

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst, ProductConversion,
    ProductLambdaQuot, ProductInterp; TypeTheory FreeSCwF; Categories
    Category, BinProduct, Exponential, CartesianClosed; Hierarchy List;
    HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category BinProduct Exponential CartesianClosed.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion
  ProductLambdaQuot ProductInterp.

Section Sound.

  Context {B : HSet} {C : PreCategory} (X : CartesianClosed C) (I : B -> C).

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).
  Local Notation P := (ccc_prods C X).
  Local Notation E := (ccc_exps C X).
  Local Notation interp := (ptm_interp X I).

  (** * 1. Soundness *)

  (** Instantiating the last variable reads as [⟨id, ⟦a⟧⟩ · ⟦b⟧]. *)
  Lemma ptm_interp_pinst {Γ : list T} {A A' : T} (b : Tm (cons A Γ) A') (a : Tm Γ A)
    : interp (pinst b a) = cat_comp (bp_pair (P _ _) (cat_id _) (interp a)) (interp b).
  Proof.
    refine (ptm_interp_psubst X I b (pinst_sub a) @ _).
    exact (ap (fun w => cat_comp (bp_pair (P _ _) w (interp a)) _) (psub_interp_id X I Γ)).
  Qed.

  Lemma ptm_interp_beta {Γ : list T} {A A' : T} (b : Tm (cons A Γ) A') (a : Tm Γ A)
    : interp (papp (plam b) a) = interp (pinst b a).
  Proof.
    refine (_ @ (ptm_interp_pinst b a)^); cbn.
    refine (ap (fun w => cat_comp w _)
              (ap011 (bp_pair (P _ _)) (id_left _)^ (id_right _)^ @ (bp_pair_bp_map P _ _ _ _)^)
            @ assoc' _ _ _ @ ap (cat_comp _) (exp_beta _ _)).
  Qed.

  Lemma ptm_interp_eta {Γ : list T} {A A' : T} (c : Tm Γ (parr A A'))
    : interp (plam (papp (pwk c) pzero)) = interp c.
  Proof.
    cbn.
    refine (_ @ exp_eta (E _ _) (interp c)).
    exact (ap (fun w => exp_lam (E _ _) (cat_comp w _))
              (ap011 (bp_pair (P _ _)) (ptm_interp_pwk X I c) (id_right _)^)).
  Qed.

  Theorem ccc_sound {Γ : list T} {A : T} {t t' : Tm Γ A} (h : pconv t t')
    : interp t = interp t'.
  Proof.
    induction h as [Γ A t | Γ A t t' h IH | Γ A t t' t'' h IH h' IH'
                   | Γ A A' t t' u u' h IH h' IH' | Γ A A' t t' h IH | Γ A A' t t' h IH
                   | Γ A A' t t' h IH | Γ A A' t t' u u' h IH h' IH' | Γ A A' b a
                   | Γ A A' c | Γ A A' t u | Γ A A' t u | Γ A A' t | Γ t].
    - exact idpath.
    - exact IH^.
    - exact (IH @ IH').
    - exact (ap011 (bp_pair (P _ _)) IH IH').
    - exact (ap (fun w => cat_comp w _) IH).
    - exact (ap (fun w => cat_comp w _) IH).
    - exact (ap (exp_lam (E _ _)) IH).
    - exact (ap (fun w => cat_comp w _) (ap011 (bp_pair (P _ _)) IH IH')).
    - exact (ptm_interp_beta b a).
    - exact (ptm_interp_eta c).
    - exact (bp_pair_pr1 _ _ _).
    - exact (bp_pair_pr2 _ _ _).
    - exact (bp_unique _ _ _ (bp_pair_pr1 _ _ _) (bp_pair_pr2 _ _ _)).
    - apply pbang_unique.
  Qed.

  (** * 2. Terms up to conversion *)

  Definition pqtm_interp {Γ : list T} {A : T}
    : pqtm B Γ A -> hom (pctx_interp X I Γ) (pty_interp X I A)
    := Quotient_rec _ _ interp (fun t t' h => ccc_sound h).

  Example pqtm_interp_pqcl {Γ : list T} {A : T} (t : Tm Γ A)
    : pqtm_interp (pqcl t) = interp t
    := idpath.

  (** On classes, β for [→] holds in the model. *)
  Example pqtm_interp_beta {Γ : list T} {A A' : T} (b : Tm (cons A Γ) A') (a : Tm Γ A)
    : pqtm_interp (pqcl (papp (plam b) a)) = pqtm_interp (pqcl (pinst b a))
    := ap pqtm_interp (pqcl_conv (pc_beta b a)).

End Sound.
