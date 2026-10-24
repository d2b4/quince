(** Substitution in simply typed λ-terms. A substitution from [Γ] to [Δ]
    sends each variable of [Γ] to a term of [Δ] of its type; under a
    binder it is lifted, weakening the terms and keeping the new
    variable. Substitution is extensional, and fuses with renaming on
    either side; substituting the variables is the identity, renaming is
    substituting variables, and substituting twice is substituting the
    composite, so substitutions form a category. Instantiating the last
    variable with [u], [s[u]], commutes with substitution:
    [s[u][σ] = s[σ⁺][u[σ]]], the stability the β-rule needs.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 7, Construction 2 (page 28): substitution
    extended by [λ(b)[γ] = λ(b[⟨γ ∘ p, q⟩])] and
    [ap(c, a)[γ] = ap(c[γ], a[γ])], and [b[⟨id, a⟩]] in the β-rule; the
    statements are those of [Substitution] for untyped syntax.

    Contents:
    1. Substitution
    2. Fusion with renaming
    3. Identity and composition
    4. Instantiating the last variable

    Layer: TypeTheory.
    Dependencies: SimpleTypes, SimpleLambda, FreeSCwF; Hierarchy List;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF SimpleLambda.

Section Subst.

  Context {B : HSet}.

  Local Notation T := (stype_hset B).
  Local Notation Tm := (ltm B).

  (** * 1. Substitution *)

  Definition Sub (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> Tm Δ A.

  Definition llift_sub {Γ Δ : list T} (σ : Sub Γ Δ) (A'' : T) : Sub (cons A'' Γ) (cons A'' Δ)
    := fun A v => match v with
                  | inl v => lren (σ A v) (wk_ren Δ A'')
                  | inr e => lvar (inr e : fvar (cons A'' Δ) A)
                  end.

  Fixpoint lsubst {Γ : list T} {A : T} (t : Tm Γ A) : forall {Δ : list T}, Sub Γ Δ -> Tm Δ A
    := match t with
       | lvar _ _ v => fun Δ σ => σ _ v
       | llam _ _ _ t => fun Δ σ => llam (lsubst t (llift_sub σ _))
       | lapp _ _ _ t u => fun Δ σ => lapp (lsubst t σ) (lsubst u σ)
       end.

  Example lsubst_app {Γ Δ : list T} {A A' : T} (t : Tm Γ (tarr A A')) (u : Tm Γ A) (σ : Sub Γ Δ)
    : lsubst (lapp t u) σ = lapp (lsubst t σ) (lsubst u σ) := idpath.

  Lemma llift_sub_ext {Γ Δ : list T} (σ σ' : Sub Γ Δ) (h : forall A v, σ A v = σ' A v) (A'' : T)
    : forall A v, llift_sub σ A'' A v = llift_sub σ' A'' A v.
  Proof. intros A [v | e]; cbn; [exact (ap (fun t => lren t _) (h A v)) | reflexivity]. Qed.

  Lemma lsubst_ext {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (σ σ' : Sub Γ Δ)
    (h : forall A v, σ A v = σ' A v)
    : lsubst t σ = lsubst t σ'.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, σ, σ', h |- *; cbn.
    - exact (h A v).
    - exact (ap llam (IH _ _ _ (llift_sub_ext σ σ' h A))).
    - exact (ap011 lapp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  (** * 2. Fusion with renaming *)

  Theorem lsubst_lren {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (ρ : Ren Γ Δ)
    (σ : Sub Δ Θ)
    : lsubst (lren t ρ) σ = lsubst t (fun A v => σ A (ρ A v)).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, ρ, σ |- *; cbn.
    - reflexivity.
    - refine (ap llam (IH _ _ _ _ @ _)). apply lsubst_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 lapp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  Theorem lren_lsubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (σ : Sub Γ Δ)
    (ρ : Ren Δ Θ)
    : lren (lsubst t σ) ρ = lsubst t (fun A v => lren (σ A v) ρ).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, σ, ρ |- *; cbn.
    - reflexivity.
    - refine (ap llam (IH _ _ _ _ @ _)). apply lsubst_ext. intros A'' [v | e]; cbn.
      + exact (lren_lren _ (wk_ren _ _) (llift_ren ρ _) @ (lren_lren _ ρ (wk_ren _ _))^).
      + reflexivity.
    - exact (ap011 lapp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  (** * 3. Identity and composition *)

  Theorem lsubst_lvar {Γ : list T} {A : T} (t : Tm Γ A) : lsubst t (fun A v => lvar v) = t.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu]; cbn.
    - reflexivity.
    - refine (ap llam (_ @ IH)). apply lsubst_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 lapp IHt IHu).
  Qed.

  Corollary lren_as_lsubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ : list T} (ρ : Ren Γ Δ)
    : lren t ρ = lsubst t (fun A v => lvar (ρ A v)).
  Proof. exact ((lsubst_lvar _)^ @ lsubst_lren t ρ _). Qed.

  Theorem lsubst_lsubst {Γ : list T} {A : T} (t : Tm Γ A) {Δ Θ : list T} (σ : Sub Γ Δ)
    (τ : Sub Δ Θ)
    : lsubst (lsubst t σ) τ = lsubst t (fun A v => lsubst (σ A v) τ).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, σ, τ |- *; cbn.
    - reflexivity.
    - refine (ap llam (IH _ _ _ _ @ _)). apply lsubst_ext. intros A'' [v | e]; cbn.
      + exact (lsubst_lren _ (wk_ren _ _) (llift_sub τ _) @ (lren_lsubst _ τ (wk_ren _ _))^).
      + reflexivity.
    - exact (ap011 lapp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

  (** * 4. Instantiating the last variable *)

  (** [⟨id, u⟩]. *)
  Definition linst_sub {Γ : list T} {A'' : T} (u : Tm Γ A'') : Sub (cons A'' Γ) Γ
    := fun A v => match v with
                  | inl v => lvar v
                  | inr e => transport (Tm Γ) e u
                  end.

  Definition linst {Γ : list T} {A A'' : T} (s : Tm (cons A'' Γ) A) (u : Tm Γ A'') : Tm Γ A
    := lsubst s (linst_sub u).

  Example linst_lzero {Γ : list T} {A : T} (u : Tm Γ A) : linst lzero u = u := idpath.

  Theorem lsubst_linst {Γ Δ : list T} {A A'' : T} (s : Tm (cons A'' Γ) A) (u : Tm Γ A'')
    (σ : Sub Γ Δ)
    : lsubst (linst s u) σ = linst (lsubst s (llift_sub σ A'')) (lsubst u σ).
  Proof.
    unfold linst. refine (lsubst_lsubst _ _ _ @ _ @ (lsubst_lsubst _ _ _)^).
    apply lsubst_ext. intros A0 [v | e]; cbn.
    - refine (_ @ (lsubst_lren _ _ _)^). exact (lsubst_lvar _)^.
    - destruct e. reflexivity.
  Qed.

End Subst.

Arguments Sub {B} Γ Δ.

(** Over [Unit], [(λ x. x) y] with [y] instantiated by the variable [z]. *)
Example linst_example
  : linst (B := Build_HSet Unit) (Γ := cons (tbase tt) nil)
      (lapp (llam lzero) lzero) lzero
    = lapp (llam lzero) lzero
  := idpath.
