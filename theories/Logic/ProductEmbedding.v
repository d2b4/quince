(** Section 17's arrow-only λ-calculus inside the calculus with unit,
    products and functions. A simple type is read as a type with the
    same base types and arrows, a context as the list of its types, a
    variable as the variable at the same place, and a term as the term
    with the same variables, abstractions and applications. The reading
    commutes with renaming and with substitution, so it sends β and η
    to β and η and preserves conversion; it therefore passes to terms
    up to conversion. This is the agreement of the two definitions
    where they overlap.

    Original. Both calculi are section 17's [TypeTheory/SimpleLambda]
    and this section's [Logic/ProductLambda], the second following
    Abramsky and Tzevelekos, "Introduction to categories and
    categorical logic", arXiv 1102.1313v1, Definition 89 (p. 63) and
    p. 70.

    Contents:
    1. Types and variables
    2. Terms
    3. Renaming and substitution
    4. Conversion

    Layer: Logic.
    Dependencies: ProductLambda, ProductLambdaSubst, ProductConversion,
    ProductLambdaQuot; TypeTheory SimpleTypes, FreeSCwF, SimpleLambda,
    SimpleLambdaSubst, SimpleConversion, SimpleLambdaQuot; Hierarchy
    List; HoTT Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda SimpleLambdaSubst
  SimpleConversion SimpleLambdaQuot.
From Quince.Logic Require Import ProductLambda ProductLambdaSubst ProductConversion
  ProductLambdaQuot.

(** * 1. Types and variables *)

Fixpoint ptype_of_stype {B : Type} (A : stype B) : ptype B
  := match A with
     | tbase b => pbase b
     | tarr A A' => parr (ptype_of_stype A) (ptype_of_stype A')
     end.

Example ptype_of_stype_arr {B : Type} (b : B)
  : ptype_of_stype (tarr (tbase b) (tbase b)) = parr (pbase b) (pbase b)
  := idpath.

(** A variable of [A] in [Γ] is one of [f A] in [f Γ]. *)
Fixpoint fvar_map {X Y : HSet} (f : X -> Y) {Γ : list X} {A : X}
  : fvar Γ A -> fvar (B := Y) (list_map f Γ) (f A)
  := match Γ with
     | nil => fun v => v
     | cons A' Γ => fun v => match v with
                             | inl v => inl (fvar_map f v)
                             | inr e => inr (ap f e)
                             end
     end.

Example fvar_map_last {X Y : HSet} (f : X -> Y) (Γ : list X) (A : X)
  : fvar_map f (inr idpath : fvar (cons A Γ) A) = inr idpath
  := idpath.

Section Embed.

  Context {B : HSet}.

  Local Notation S := (stype_hset B).
  Local Notation T := (ptype_hset B).
  Local Notation f := (ptype_of_stype (B := B) : S -> T).
  Local Notation fΓ Γ := (list_map f Γ).

  (** * 2. Terms *)

  Fixpoint ptm_of_ltm {Γ : list S} {A : S} (t : ltm B Γ A) : ptm B (fΓ Γ) (f A)
    := match t with
       | lvar _ _ v => pvar (fvar_map f v)
       | llam _ _ _ t => plam (ptm_of_ltm t)
       | lapp _ _ _ t u => papp (ptm_of_ltm t) (ptm_of_ltm u)
       end.

  Example ptm_of_ltm_id (A : S) : ptm_of_ltm (ltm_id A) = plam pzero := idpath.

  (** * 3. Renaming and substitution *)

  (** Renaming by [ρ] is read as renaming by any [ρ'] that agrees with
      [ρ] on the image of the variables. *)
  Theorem ptm_of_ltm_ren {Γ : list S} {A : S} (t : ltm B Γ A) {Δ : list S} (ρ : Ren Γ Δ)
    (ρ' : PRen (fΓ Γ) (fΓ Δ)) (h : forall A v, ρ' (f A) (fvar_map f v) = fvar_map f (ρ A v))
    : ptm_of_ltm (lren t ρ) = pren (ptm_of_ltm t) ρ'.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, ρ, ρ', h |- *; cbn.
    - exact (ap pvar (h A v)^).
    - refine (ap plam (IH (cons A Δ) (llift_ren ρ A) (plift_ren ρ' (f A)) _)).
      intros A0 [v | e]; cbn.
      + exact (ap inl (h A0 v)).
      + reflexivity.
    - exact (ap011 papp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  Corollary ptm_of_ltm_wk {Γ : list S} {A A'' : S} (t : ltm B Γ A)
    : ptm_of_ltm (lren t (wk_ren Γ A'')) = pwk (ptm_of_ltm t).
  Proof. exact (ptm_of_ltm_ren t _ _ (fun A v => idpath)). Qed.

  Theorem ptm_of_ltm_subst {Γ : list S} {A : S} (t : ltm B Γ A) {Δ : list S} (σ : Sub Γ Δ)
    (σ' : PSub (fΓ Γ) (fΓ Δ)) (h : forall A v, σ' (f A) (fvar_map f v) = ptm_of_ltm (σ A v))
    : ptm_of_ltm (lsubst t σ) = psubst (ptm_of_ltm t) σ'.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, σ, σ', h |- *; cbn.
    - exact (h A v)^.
    - refine (ap plam (IH (cons A Δ) (llift_sub σ A) (plift_sub σ' (f A)) _)).
      intros A0 [v | e]; cbn.
      + exact (ap (fun t => pren t _) (h A0 v) @ (ptm_of_ltm_wk _)^).
      + reflexivity.
    - exact (ap011 papp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  Corollary ptm_of_ltm_inst {Γ : list S} {A A'' : S} (s : ltm B (cons A'' Γ) A)
    (u : ltm B Γ A'')
    : ptm_of_ltm (linst s u) = pinst (ptm_of_ltm s) (ptm_of_ltm u).
  Proof.
    refine (ptm_of_ltm_subst s (linst_sub u) (pinst_sub (ptm_of_ltm u)) _).
    intros A0 [v | e]; cbn.
    - reflexivity.
    - destruct e. reflexivity.
  Qed.

  (** * 4. Conversion *)

  Theorem pconv_of_lconv {Γ : list S} {A : S} {t t' : ltm B Γ A} (h : lconv t t')
    : pconv (ptm_of_ltm t) (ptm_of_ltm t').
  Proof.
    induction h as [Γ A t | Γ A t t' h IH | Γ A t t' t'' h IH h' IH' | Γ A A' t t' h IH
                   | Γ A A' t t' u u' h IH h' IH' | Γ A A' b a | Γ A A' c]; cbn.
    - exact (pc_refl _).
    - exact (pc_sym IH).
    - exact (pc_trans IH IH').
    - exact (pc_lam IH).
    - exact (pc_app IH IH').
    - exact (pc_trans (pc_beta _ _) (pconv_path (ptm_of_ltm_inst b a)^)).
    - refine (pc_trans (pconv_path _) (pc_eta (ptm_of_ltm c))).
      exact (ap (fun x => plam (papp x pzero)) (ptm_of_ltm_wk c)).
  Qed.

  (** The reading on terms up to conversion. *)
  Definition pqtm_of_qtm {Γ : list S} {A : S} : qtm B Γ A -> pqtm B (fΓ Γ) (f A)
    := Quotient_rec _ _ (fun t => pqcl (ptm_of_ltm t))
         (fun t t' h => pqcl_conv (pconv_of_lconv h)).

  Example pqtm_of_qtm_qcl {Γ : list S} {A : S} (t : ltm B Γ A)
    : pqtm_of_qtm (qcl t) = pqcl (ptm_of_ltm t)
    := idpath.

  Corollary pqtm_of_qtm_qlam {Γ : list S} {A A' : S} (t : qtm B (cons A Γ) A')
    : pqtm_of_qtm (qlam t) = pqlam (pqtm_of_qtm t).
  Proof. revert t. srapply Quotient_ind_hprop. intro t. reflexivity. Qed.

  Corollary pqtm_of_qtm_qapp {Γ : list S} {A A' : S} (c : qtm B Γ (tarr A A')) (a : qtm B Γ A)
    : pqtm_of_qtm (qapp c a) = pqapp (pqtm_of_qtm c) (pqtm_of_qtm a).
  Proof.
    revert c. srapply Quotient_ind_hprop. intro c.
    revert a. srapply Quotient_ind_hprop. intro a. reflexivity.
  Qed.

End Embed.

(** Over [Unit], the reading of [λ f x. f x] at [b ⇒ b]. *)
Example ptm_of_ltm_apply
  : let b := tbase (B := Build_HSet Unit) tt in
    let Γ := cons b (cons (tarr b b) nil) in
    let b' := pbase (B := Build_HSet Unit) tt in
    let Γ' := cons b' (cons (parr b' b') nil) in
    ptm_of_ltm (Γ := nil) (A := tarr (tarr b b) (tarr b b))
      (llam (llam (lapp (lvar (inl (inr idpath) : fvar Γ (tarr b b))) lzero)))
    = plam (plam (papp (pvar (inl (inr idpath) : fvar (B := ptype_hset _) Γ' (parr b' b')))
                    pzero))
  := idpath.
