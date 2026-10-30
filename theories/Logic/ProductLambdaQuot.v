(** λ-terms with unit, products and functions up to βη-conversion. The
    terms of [A] in [Γ] up to conversion are the quotient of [ptm] by
    [pconv], a set. The unit, pairing, the projections, abstraction,
    application, renaming and instantiating the last variable pass to
    the quotient, and on classes the β- and η-rules hold as equalities:
    [(λ b) a = b[a]], [π₁ ⟨x, y⟩ = x], [π₂ ⟨x, y⟩ = y],
    [λ (c[p] q) = c], [⟨π₁ x, π₂ x⟩ = x], and every class of [⊤] is
    [⋆].

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, p. 70, the
    conversions read as equations; the quotient is HoTT's set quotient,
    as in section 17's [TypeTheory/SimpleLambdaQuot].

    Contents:
    1. Terms up to conversion
    2. The term formers on classes
    3. Renaming and instantiation on classes
    4. β and η

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst, ProductConversion;
    TypeTheory FreeSCwF; Hierarchy List; HoTT Basics, Types,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion.

Section Quot.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).

  (** * 1. Terms up to conversion *)

  Definition pqtm (Γ : list T) (A : T) : Type := Quotient (@pconv B Γ A).

  Global Instance ishset_pqtm (Γ : list T) (A : T) : IsHSet (pqtm Γ A) := _.

  Definition pqcl {Γ : list T} {A : T} (t : Tm Γ A) : pqtm Γ A := class_of _ t.

  Definition pqcl_conv {Γ : list T} {A : T} {t t' : Tm Γ A} (h : pconv t t')
    : pqcl t = pqcl t'
    := qglue h.

  (** * 2. The term formers on classes *)

  Definition pqstar {Γ : list T} : pqtm Γ punit := pqcl pstar.

  Definition pqfst {Γ : list T} {A A' : T} : pqtm Γ (pprod A A') -> pqtm Γ A
    := Quotient_rec _ _ (fun t => pqcl (pfst t)) (fun t t' h => pqcl_conv (pc_fst h)).

  Definition pqsnd {Γ : list T} {A A' : T} : pqtm Γ (pprod A A') -> pqtm Γ A'
    := Quotient_rec _ _ (fun t => pqcl (psnd t)) (fun t t' h => pqcl_conv (pc_snd h)).

  Example pqfst_pqcl {Γ : list T} {A A' : T} (t : Tm Γ (pprod A A'))
    : pqfst (pqcl t) = pqcl (pfst t)
    := idpath.

  Definition pqlam {Γ : list T} {A A' : T} : pqtm (cons A Γ) A' -> pqtm Γ (parr A A')
    := Quotient_rec _ _ (fun t => pqcl (plam t)) (fun t t' h => pqcl_conv (pc_lam h)).

  Example pqlam_pqcl {Γ : list T} {A A' : T} (t : Tm (cons A Γ) A')
    : pqlam (pqcl t) = pqcl (plam t)
    := idpath.

  Definition pqpair {Γ : list T} {A A' : T} (x : pqtm Γ A) (y : pqtm Γ A')
    : pqtm Γ (pprod A A').
  Proof.
    revert x. srefine (Quotient_rec _ _ (fun t => _) _).
    - exact (Quotient_rec _ _ (fun u => pqcl (ppair t u))
               (fun u u' h => pqcl_conv (pc_pair (pc_refl t) h)) y).
    - intros t t' h. revert y. srapply Quotient_ind_hprop. intro u.
      exact (pqcl_conv (pc_pair h (pc_refl u))).
  Defined. (* computes: [pqpair_pqcl] *)

  Example pqpair_pqcl {Γ : list T} {A A' : T} (t : Tm Γ A) (u : Tm Γ A')
    : pqpair (pqcl t) (pqcl u) = pqcl (ppair t u)
    := idpath.

  Definition pqapp {Γ : list T} {A A' : T} (c : pqtm Γ (parr A A')) (a : pqtm Γ A)
    : pqtm Γ A'.
  Proof.
    revert c. srefine (Quotient_rec _ _ (fun t => _) _).
    - exact (Quotient_rec _ _ (fun u => pqcl (papp t u))
               (fun u u' h => pqcl_conv (pc_app (pc_refl t) h)) a).
    - intros t t' h. revert a. srapply Quotient_ind_hprop. intro u.
      exact (pqcl_conv (pc_app h (pc_refl u))).
  Defined. (* computes: [pqapp_pqcl] *)

  Example pqapp_pqcl {Γ : list T} {A A' : T} (c : Tm Γ (parr A A')) (a : Tm Γ A)
    : pqapp (pqcl c) (pqcl a) = pqcl (papp c a)
    := idpath.

  (** * 3. Renaming and instantiation on classes *)

  Definition pqren {Γ Δ : list T} {A : T} (t : pqtm Γ A) (ρ : PRen Γ Δ) : pqtm Δ A
    := Quotient_rec _ _ (fun t => pqcl (pren t ρ)) (fun t t' h => pqcl_conv (pconv_ren h ρ)) t.

  Example pqren_pqcl {Γ Δ : list T} {A : T} (t : Tm Γ A) (ρ : PRen Γ Δ)
    : pqren (pqcl t) ρ = pqcl (pren t ρ)
    := idpath.

  (** [s[u]] on classes. *)
  Definition pqinst {Γ : list T} {A A'' : T} (s : pqtm (cons A'' Γ) A) (u : pqtm Γ A'')
    : pqtm Γ A.
  Proof.
    revert s. srefine (Quotient_rec _ _ (fun s => _) _).
    - exact (Quotient_rec _ _ (fun u => pqcl (pinst s u))
               (fun u u' h => pqcl_conv (pconv_inst (pc_refl s) h)) u).
    - intros s s' h. revert u. srapply Quotient_ind_hprop. intro u.
      exact (pqcl_conv (pconv_inst h (pc_refl u))).
  Defined. (* computes: [pqinst_pqcl] *)

  Example pqinst_pqcl {Γ : list T} {A A'' : T} (s : Tm (cons A'' Γ) A) (u : Tm Γ A'')
    : pqinst (pqcl s) (pqcl u) = pqcl (pinst s u)
    := idpath.

  (** * 4. β and η *)

  Theorem pqbeta {Γ : list T} {A A' : T} (b : pqtm (cons A Γ) A') (a : pqtm Γ A)
    : pqapp (pqlam b) a = pqinst b a.
  Proof.
    revert b. srapply Quotient_ind_hprop. intro b.
    revert a. srapply Quotient_ind_hprop. intro a.
    exact (pqcl_conv (pc_beta b a)).
  Qed.

  Theorem pqeta {Γ : list T} {A A' : T} (c : pqtm Γ (parr A A'))
    : pqlam (pqapp (pqren c (pwk_ren Γ A)) (pqcl pzero)) = c.
  Proof. revert c. srapply Quotient_ind_hprop. intro c. exact (pqcl_conv (pc_eta c)). Qed.

  Theorem pqfst_beta {Γ : list T} {A A' : T} (x : pqtm Γ A) (y : pqtm Γ A')
    : pqfst (pqpair x y) = x.
  Proof.
    revert x. srapply Quotient_ind_hprop. intro t.
    revert y. srapply Quotient_ind_hprop. intro u.
    exact (pqcl_conv (pc_fst_beta t u)).
  Qed.

  Theorem pqsnd_beta {Γ : list T} {A A' : T} (x : pqtm Γ A) (y : pqtm Γ A')
    : pqsnd (pqpair x y) = y.
  Proof.
    revert x. srapply Quotient_ind_hprop. intro t.
    revert y. srapply Quotient_ind_hprop. intro u.
    exact (pqcl_conv (pc_snd_beta t u)).
  Qed.

  Theorem pqpair_eta {Γ : list T} {A A' : T} (x : pqtm Γ (pprod A A'))
    : pqpair (pqfst x) (pqsnd x) = x.
  Proof. revert x. srapply Quotient_ind_hprop. intro t. exact (pqcl_conv (pc_pair_eta t)). Qed.

  (** [⊤] has one class in each context. *)
  Theorem pqunit_eta {Γ : list T} (x : pqtm Γ punit) : x = pqstar.
  Proof. revert x. srapply Quotient_ind_hprop. intro t. exact (pqcl_conv (pc_unit_eta t)). Qed.

  Global Instance contr_pqtm_unit (Γ : list T) : Contr (pqtm Γ punit)
    := Build_Contr _ pqstar (fun x => (pqunit_eta x)^).

End Quot.

Arguments pqtm B Γ A : clear implicits.

(** Over [Unit], [π₁ ⟨x, ⋆⟩] and [x] are one class. *)
Example pqtm_fst_pair
  : pqcl (B := Build_HSet Unit) (Γ := cons (pbase tt) nil) (pfst (ppair pzero pstar))
    = pqcl pzero
  := pqcl_conv (pc_fst_beta pzero pstar).
