(** The simply typed λ-terms interpreted in a category with families
    with a ⇒-structure. Given a closed type [I b] for each base type
    [b], a simple type is interpreted as a closed type, [A ⇒ A'] as
    [⟦A⟧ ⇒ ⟦A'⟧]; a context as the iterated comprehension
    ([SimplyTypedTuples]); a term of [A] in [Γ] as a term of [⟦A⟧] in
    [⟦Γ⟧]: a variable as its projection, [λ t] as [λ ⟦t⟧] and [t u] as
    [ap(⟦t⟧, ⟦u⟧)]. Renaming and substitution are interpreted as the
    tuples of the images of the variables, and the interpretation
    commutes with them: [⟦t[σ]⟧ = ⟦t⟧[⟦σ⟧]], the binder case being the
    weakening of a tuple by a closed type. Convertible terms have equal
    interpretations: β and η hold in the target.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 7 (pages 27-28): the interpretation that
    makes the λ-terms up to βη the initial simply typed cwf with
    ⇒-structure over [B]; the substitution lemma and soundness for βη
    are the steps the paper leaves to the reader.

    Contents:
    1. Types and terms
    2. Weakening a tuple
    3. The renaming and substitution lemmas
    4. Soundness for βη-conversion

    Layer: TypeTheory.
    Dependencies: CwF, SimplyTyped, NaturalModelCwF, CwFWeaken,
    CwFTransport, CwFArrow, CwFArrowLaws, SimplyTypedTuples, FreeSCwF,
    SimpleTypes, SimpleLambda, SimpleLambdaSubst, SimpleConversion;
    Categories Category, Functor, Elements; Hierarchy Operations,
    Notations; HoTT Basics, Types, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF SimplyTyped NaturalModelCwF CwFWeaken CwFTransport
  CwFArrow CwFArrowLaws FreeSCwF SimplyTypedTuples SimpleTypes SimpleLambda SimpleLambdaSubst
  SimpleConversion.

Section Interp.

  Context `{Funext} {C : PreCategory} (M : CwF C) (P : ArrowStr M) {B : HSet}
    (I : B -> cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation T := (stype_hset B).

  (** * 1. Types and terms *)

  Fixpoint ity (A : stype B) : Ty (cwf_empty M)
    := match A with
       | tbase b => I b
       | tarr A A' => arr_ty P (ity A) (ity A')
       end.

  Example ity_arr (A A' : stype B) : ity (tarr A A') = arr_ty P (ity A) (ity A') := idpath.

  Local Notation sty X A := (closed_ty M X (ity A)).
  Local Notation sctx := (sctx M (B := T) ity).
  Local Notation svar := (svar M (B := T) ity).
  Local Notation stuple := (stuple M (B := T) ity).
  Local Notation stot := (stot M (B := T) ity).
  Local Notation sp := (sp M (B := T) ity).

  Fixpoint interp {Γ : list T} {A : T} (t : ltm B Γ A) : Tm (sctx Γ; sty (sctx Γ) A)
    := match t with
       | lvar Γ A v => svar Γ A v
       | llam _ _ _ t => arr_lam P (interp t)
       | lapp _ _ _ t u => arr_app P (interp t) (interp u)
       end.

  Example interp_lam {Γ : list T} {A A' : T} (t : ltm B (cons A Γ) A')
    : interp (llam t) = arr_lam P (interp t) := idpath.

  (** A renaming and a substitution as tuples. *)
  Definition iren {Γ Δ : list T} (ρ : Ren Γ Δ) : hom (sctx Δ) (sctx Γ)
    := stuple Γ (fun A v => svar Δ A (ρ A v)).

  Definition isub {Γ Δ : list T} (σ : Sub Γ Δ) : hom (sctx Δ) (sctx Γ)
    := stuple Γ (fun A v => interp (σ A v)).

  Example isub_nil {Δ : list T} (σ : Sub nil Δ) : isub σ = cwf_bang M (sctx Δ) := idpath.

  Lemma stuple_ext {X : C} (Γ : list T) (f g : forall A, fvar Γ A -> Tm (X; sty X A))
    (h : forall A v, f A v = g A v)
    : stuple Γ f = stuple Γ g.
  Proof. apply ap. apply path_forall; intro A; apply path_forall; intro v. exact (h A v). Qed.

  (** * 2. Weakening a tuple *)

  (** The family [f] under a binder: [f] weakened, and [q]. *)
  Definition flift {X : C} {Γ : list T} (f : forall A, fvar Γ A -> Tm (X; sty X A)) (A'' : T)
    : forall A, fvar (cons A'' Γ) A -> Tm (cext M X (ity A''); sty (cext M X (ity A'')) A)
    := fun A v => match v with
                  | inl v => closed_tm_subst M (cwf_p M X (sty X A'')) (f A v)
                  | inr e => transport (fun A0 => Tm (cext M X (ity A''); sty (cext M X (ity A'')) A0)) e (cq M X (ity A''))
                  end.

  Example flift_last {X : C} {Γ : list T} (f : forall A, fvar Γ A -> Tm (X; sty X A)) (A : T)
    : flift f A A (inr idpath) = cq M X (ity A) := idpath.

  Theorem stuple_flift {X : C} {Γ : list T} (f : forall A, fvar Γ A -> Tm (X; sty X A)) (A'' : T)
    : stuple (cons A'' Γ) (flift f A'') = cweaken M (stuple Γ f) (ity A'').
  Proof.
    symmetry. apply stuple_unique. intros A [v | e].
    - cbn. refine (ap (sub _) (stot_subst M ity _ _) @ (total_tm_fmor_comp M _ _ _)^ @ _).
      refine (ap (fun u => sub u _) (cweaken_p M (stuple Γ f) (ity A'')) @ _).
      refine (total_tm_fmor_comp M _ _ _ @ ap (sub _) (stuple_svar M ity Γ f A v) @ _).
      exact (stot_subst M ity _ _)^.
    - destruct e. exact (cweaken_q M (stuple Γ f) (ity A'')).
  Qed.

  (** * 3. The renaming and substitution lemmas *)

  Lemma closed_tm_subst_stuple {X : C} {Γ : list T} (f : forall A, fvar Γ A -> Tm (X; sty X A))
    (A : T) (v : fvar Γ A)
    : closed_tm_subst M (stuple Γ f) (svar Γ A v) = f A v.
  Proof. apply (stot_inj M ity). exact (stot_subst M ity _ _ @ stuple_svar M ity Γ f A v). Qed.

  Theorem interp_lren {Γ : list T} {A : T} (t : ltm B Γ A) {Δ : list T} (ρ : Ren Γ Δ)
    : interp (lren t ρ) = closed_tm_subst M (iren ρ) (interp t).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, ρ |- *; cbn.
    - exact (closed_tm_subst_stuple _ A v)^.
    - refine (ap (arr_lam P) (IH (cons A Δ) _) @ _ @ (arr_lam_subst M P _ _ _ _ _ _)^).
      apply (ap (fun x => arr_lam P x)). apply (ap (fun u => closed_tm_subst M u _)).
      refine (_ @ stuple_flift _ A). apply stuple_ext. intros A0 [v | e]; reflexivity.
    - exact (ap011 (arr_app P) (IHt _ _) (IHu _ _) @ (arr_app_subst M P _ _ _)^).
  Qed.

  (** The weakening [p] is the renaming [wk]. *)
  Lemma iren_wk (Γ : list T) (A : T) : iren (wk_ren Γ A) = sp Γ A.
  Proof. exact (sp_stuple M ity Γ A)^. Qed.

  Theorem interp_lsubst {Γ : list T} {A : T} (t : ltm B Γ A) {Δ : list T} (σ : Sub Γ Δ)
    : interp (lsubst t σ) = closed_tm_subst M (isub σ) (interp t).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, σ |- *; cbn.
    - exact (closed_tm_subst_stuple _ A v)^.
    - refine (ap (arr_lam P) (IH (cons A Δ) _) @ _ @ (arr_lam_subst M P _ _ _ _ _ _)^).
      apply (ap (fun x => arr_lam P x)). apply (ap (fun u => closed_tm_subst M u _)).
      refine (_ @ stuple_flift _ A). apply stuple_ext. intros A0 [v | e]; cbn.
      + exact (interp_lren _ _ @ ap (fun u => closed_tm_subst M u _) (iren_wk Δ A)).
      + reflexivity.
    - exact (ap011 (arr_app P) (IHt _ _) (IHu _ _) @ (arr_app_subst M P _ _ _)^).
  Qed.

  (** * 4. Soundness for βη-conversion *)

  (** [⟦⟨id, a⟩⟧ = ⟨id, ⟦a⟧⟩]. *)
  Lemma isub_linst {Γ : list T} {A : T} (a : ltm B Γ A)
    : isub (linst_sub a) = cinst M (interp a).
  Proof.
    symmetry. apply stuple_unique. intros A0 [v | e]; cbn.
    - refine (ap (sub _) (stot_subst M ity _ _) @ (total_tm_fmor_comp M _ _ _)^ @ _).
      refine (ap (fun u => sub u _) (cwf_p_inst M _) @ total_tm_fmor_id M _ _).
    - destruct e. refine (ap (sub _) (stot_sq M ity Γ A) @ (cwf_ext_tm_subst M _)^ @ _).
      exact (cwf_ext_tm_inst M _).
  Qed.

  Theorem interp_conv {Γ : list T} {A : T} {t t' : ltm B Γ A} (h : lconv t t')
    : interp t = interp t'.
  Proof.
    induction h as [Γ A t | Γ A t t' h IH | Γ A t t' t'' h IH h' IH' | Γ A A' t t' h IH
                   | Γ A A' t t' u u' h IH h' IH' | Γ A A' b a | Γ A A' c]; cbn.
    - reflexivity.
    - exact IH^.
    - exact (IH @ IH').
    - exact (ap (arr_lam P) IH).
    - exact (ap011 (arr_app P) IH IH').
    - refine (arr_beta M P _ _ @ _). unfold linst.
      exact (ap (fun u => closed_tm_subst M u _) (isub_linst a)^ @ (interp_lsubst b _)^).
    - refine (_ @ arr_eta M P (interp c)).
      refine (ap (fun x => arr_lam P (arr_app P x _)) _).
      exact (interp_lren c _ @ ap (fun u => closed_tm_subst M u _) (iren_wk Γ A)).
  Qed.

End Interp.

Arguments ity {_ C M} P {B} I A.
Arguments interp {_ C M} P {B} I {Γ A} t.
