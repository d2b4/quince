(** Substitution in the simply typed λ-calculus with unit, products and
    functions. A substitution from [Γ] to [Δ] sends each variable of
    [Γ] to a term of [Δ] of its type; under a binder it is lifted,
    weakening the terms and keeping the new variable. Substitution is
    extensional and fuses with renaming on either side; substituting
    the variables is the identity, renaming is substituting variables,
    and substituting twice is substituting the composite. Instantiating
    the last variable with [u] commutes with substitution:
    [s[u][σ] = s[σ⁺][u[σ]]], the stability the β-rule needs.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, Table 1.5
    and Exercise 91 (p. 63), cut as substitution of a term for a
    variable; the proofs follow section 17's
    [TypeTheory/SimpleLambdaSubst].

    Contents:
    1. Substitution
    2. Fusion with renaming
    3. Identity and composition
    4. Instantiating the last variable

    Layer: Logic.
    Dependencies: ProductLambda; TypeTheory FreeSCwF; Hierarchy List;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import FreeSCwF.
From Quince.Logic Require Import ProductLambda.

Section Subst.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).
  Local Notation Tm := (ptm B).

  (** * 1. Substitution *)

  Definition PSub (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> Tm Δ A.

  Definition plift_sub {Γ Δ : list T} (σ : PSub Γ Δ) (A'' : T) : PSub (cons A'' Γ) (cons A'' Δ)
    := fun A v => match v with
                  | inl v => pren (σ A v) (pwk_ren Δ A'')
                  | inr e => pvar (inr e : fvar (cons A'' Δ) A)
                  end.

  Fixpoint psubst {Γ : list T} {A : T} (t : Tm Γ A) : forall {Δ : list T}, PSub Γ Δ -> Tm Δ A
    := match t with
       | pvar _ _ v => fun Δ σ => σ _ v
       | pstar _ => fun Δ σ => pstar
       | ppair _ _ _ t u => fun Δ σ => ppair (psubst t σ) (psubst u σ)
       | pfst _ _ _ t => fun Δ σ => pfst (psubst t σ)
       | psnd _ _ _ t => fun Δ σ => psnd (psubst t σ)
       | plam _ _ _ t => fun Δ σ => plam (psubst t (plift_sub σ _))
       | papp _ _ _ t u => fun Δ σ => papp (psubst t σ) (psubst u σ)
       end.

  Example psubst_pair {Γ Δ : list T} {A A' : T} (t : Tm Γ A) (u : Tm Γ A') (σ : PSub Γ Δ)
    : psubst (ppair t u) σ = ppair (psubst t σ) (psubst u σ) := idpath.

  Lemma plift_sub_ext {Γ Δ : list T} (σ σ' : PSub Γ Δ) (h : forall A v, σ A v = σ' A v)
    (A'' : T) : forall A v, plift_sub σ A'' A v = plift_sub σ' A'' A v.
  Proof. intros A [v | e]; cbn; [exact (ap (fun t => pren t _) (h A v)) | reflexivity]. Qed.

  Lemma psubst_ext {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (σ σ' : PSub Γ Δ)
    (h : forall A v, σ A v = σ' A v)
    : psubst t σ = psubst t σ'.
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, σ, σ', h |- *; cbn.
    - exact (h A v).
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ h) (IHu _ _ _ h)).
    - exact (ap pfst (IH _ _ _ h)).
    - exact (ap psnd (IH _ _ _ h)).
    - exact (ap plam (IH _ _ _ (plift_sub_ext σ σ' h A))).
    - exact (ap011 papp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  (** * 2. Fusion with renaming *)

  Theorem psubst_pren {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (ρ : PRen Γ Δ)
    (σ : PSub Δ Θ)
    : psubst (pren t ρ) σ = psubst t (fun A v => σ A (ρ A v)).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, ρ, σ |- *; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ _) (IHu _ _ _ _)).
    - exact (ap pfst (IH _ _ _ _)).
    - exact (ap psnd (IH _ _ _ _)).
    - refine (ap plam (IH _ _ _ _ @ _)). apply psubst_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 papp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  Theorem pren_psubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (σ : PSub Γ Δ)
    (ρ : PRen Δ Θ)
    : pren (psubst t σ) ρ = psubst t (fun A v => pren (σ A v) ρ).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, σ, ρ |- *; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ _) (IHu _ _ _ _)).
    - exact (ap pfst (IH _ _ _ _)).
    - exact (ap psnd (IH _ _ _ _)).
    - refine (ap plam (IH _ _ _ _ @ _)). apply psubst_ext. intros A'' [v | e]; cbn.
      + exact (pren_pren _ (pwk_ren _ _) (plift_ren ρ _) @ (pren_pren _ ρ (pwk_ren _ _))^).
      + reflexivity.
    - exact (ap011 papp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  (** * 3. Identity and composition *)

  Theorem psubst_pvar {Γ : list T} {A : T} (t : Tm Γ A) : psubst t (fun A v => pvar v) = t.
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu]; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair IHt IHu).
    - exact (ap pfst IH).
    - exact (ap psnd IH).
    - refine (ap plam (_ @ IH)). apply psubst_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 papp IHt IHu).
  Qed.

  Corollary pren_as_psubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (ρ : PRen Γ Δ)
    : pren t ρ = psubst t (fun A v => pvar (ρ A v)).
  Proof. exact ((psubst_pvar _)^ @ psubst_pren t ρ _). Qed.

  Theorem psubst_psubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (σ : PSub Γ Δ)
    (τ : PSub Δ Θ)
    : psubst (psubst t σ) τ = psubst t (fun A v => psubst (σ A v) τ).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, σ, τ |- *; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ _) (IHu _ _ _ _)).
    - exact (ap pfst (IH _ _ _ _)).
    - exact (ap psnd (IH _ _ _ _)).
    - refine (ap plam (IH _ _ _ _ @ _)). apply psubst_ext. intros A'' [v | e]; cbn.
      + exact (psubst_pren _ (pwk_ren _ _) (plift_sub τ _) @ (pren_psubst _ τ (pwk_ren _ _))^).
      + reflexivity.
    - exact (ap011 papp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  (** Weakening commutes with substitution: [(↑t)[σ⁺] = ↑(t[σ])]. *)
  Corollary psubst_pwk {Γ Δ : list T} {A A'' : T} (t : Tm Γ A) (σ : PSub Γ Δ)
    : psubst (pwk (A'' := A'') t) (plift_sub σ A'') = pwk (psubst t σ).
  Proof.
    unfold pwk. exact (psubst_pren _ _ _ @ (pren_psubst _ _ _)^).
  Qed.

  (** * 4. Instantiating the last variable *)

  (** [⟨id, u⟩]. *)
  Definition pinst_sub {Γ : list T} {A'' : T} (u : Tm Γ A'') : PSub (cons A'' Γ) Γ
    := fun A v => match v with
                  | inl v => pvar v
                  | inr e => transport (Tm Γ) e u
                  end.

  Definition pinst {Γ : list T} {A A'' : T} (s : Tm (cons A'' Γ) A) (u : Tm Γ A'') : Tm Γ A
    := psubst s (pinst_sub u).

  Example pinst_pzero {Γ : list T} {A : T} (u : Tm Γ A) : pinst pzero u = u := idpath.

  (** Instantiating a weakened term gives it back. *)
  Lemma pinst_pwk {Γ : list T} {A A'' : T} (t : Tm Γ A) (u : Tm Γ A'')
    : pinst (pwk t) u = t.
  Proof.
    unfold pinst, pwk. exact (psubst_pren _ _ _ @ psubst_pvar t).
  Qed.

  Theorem psubst_pinst {Γ Δ : list T} {A A'' : T} (s : Tm (cons A'' Γ) A) (u : Tm Γ A'')
    (σ : PSub Γ Δ)
    : psubst (pinst s u) σ = pinst (psubst s (plift_sub σ A'')) (psubst u σ).
  Proof.
    unfold pinst. refine (psubst_psubst _ _ _ @ _ @ (psubst_psubst _ _ _)^).
    apply psubst_ext. intros A0 [v | e]; cbn.
    - refine (_ @ (psubst_pren _ _ _)^). exact (psubst_pvar _)^.
    - destruct e. reflexivity.
  Qed.

End Subst.

Arguments PSub {B} Γ Δ.

(** Over [Unit], [π₁ ⟨x, ⋆⟩] with [x] instantiated by the variable [z]. *)
Example pinst_example
  : pinst (B := Build_HSet Unit) (Γ := cons (pbase tt) nil)
      (pfst (ppair pzero pstar)) pzero
    = pfst (ppair pzero pstar)
  := idpath.
