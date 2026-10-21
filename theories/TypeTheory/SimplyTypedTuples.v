(** Contexts, variables and tuples over an interpretation of base types.
    Let [M] be a category with families and [I] send each element of a
    set [B] to a closed type of [M]. A list [Γ] of elements of [B] gives
    the context [⟦Γ⟧], the empty context extended by the closed types
    [I A] of the list; a variable of type [A] in [Γ] gives a term of
    [I A] in [⟦Γ⟧], [q] weakened along projections; and a family of
    terms of [I A] in [Δ], one for each variable of type [A] in [Γ],
    gives the tuple [Δ -> ⟦Γ⟧] by substitution extension. The projection
    law holds: substituting the tuple in a variable gives its term. A
    substitution into [⟦Γ⟧] is the tuple of the variables substituted
    along it, so tuples compose by substituting and the tuple of the
    variables is the identity.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, section 4.1 (pages 17-18), the typed form of the
    tuples [⟨a₁, ..., aₙ⟩] and projections of section 3.1 (pages
    11-12).

    Contents:
    1. Terms of closed types with their types
    2. Contexts, variables and tuples
    3. The projection law and the uniqueness of tuples

    Layer: TypeTheory.
    Dependencies: CwF, CwFTransport, CwFWeaken, NaturalModelCwF,
    SimplyTyped, FreeSCwF; Categories Category, Functor, Elements; HoTT
    Basics, Types, Spaces.List.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFTransport CwFWeaken NaturalModelCwF SimplyTyped
  FreeSCwF.

Section Tuples.

  Context `{Funext} {C : PreCategory} (M : CwF C) {B : HSet} (I : B -> cwf_ty M (cwf_empty M)).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).
  Local Notation TT := (total_tm_ob M).
  Local Notation sub := (total_tm_fmor M).
  Local Notation sty Γ A := (closed_ty M Γ (I A)).

  (** * 1. Terms of closed types with their types *)

  Definition stot {Δ : C} {A : B} (a : Tm (Δ; sty Δ A)) : TT Δ := (sty Δ A; a).

  Lemma stot_subst {Γ Δ : C} (s : hom Δ Γ) {A : B} (a : Tm (Γ; sty Γ A))
    : stot (closed_tm_subst M s a) = sub s (stot a).
  Proof. exact (total_transport_fwd M _ _). Qed.

  Lemma stot_inj {Δ : C} {A : B} (a b : Tm (Δ; sty Δ A)) (e : stot a = stot b) : a = b.
  Proof. exact (total_path_transport M idpath a b e). Qed.

  (** * 2. Contexts, variables and tuples *)

  (** [⟦Γ⟧]. *)
  Fixpoint sctx (Γ : list B) : C
    := match Γ with
       | nil => cwf_empty M
       | cons A Γ => cwf_ext M (sctx Γ) (sty (sctx Γ) A)
       end.

  Definition sp (Γ : list B) (A : B) : hom (sctx (cons A Γ)) (sctx Γ)
    := cwf_p M (sctx Γ) (sty (sctx Γ) A).

  (** [q] at the closed type [I A]. *)
  Definition sq (Γ : list B) (A : B) : Tm (sctx (cons A Γ); sty (sctx (cons A Γ)) A)
    := transport (fun T => Tm (_; T)) (closed_ty_subst M (sp Γ A) (I A)) (cwf_q M _ _).

  Lemma stot_sq (Γ : list B) (A : B) : stot (sq Γ A) = cwf_total_el M (sctx Γ) (sty (sctx Γ) A).
  Proof. exact (total_transport_fwd M _ _). Qed.

  Fixpoint svar (Γ : list B) (A : B) : fvar Γ A -> Tm (sctx Γ; sty (sctx Γ) A)
    := match Γ return fvar Γ A -> Tm (sctx Γ; sty (sctx Γ) A) with
       | nil => Empty_rec
       | cons A' Γ => fun v =>
           match v with
           | inl v => closed_tm_subst M (sp Γ A') (svar Γ A v)
           | inr e => transport (fun A'' => Tm (sctx (cons A' Γ); sty _ A'')) e (sq Γ A')
           end
       end.

  Example svar_last (Γ : list B) (A : B) : svar (cons A Γ) A (inr idpath) = sq Γ A := idpath.

  (** The tuple of a family of terms, one for each variable of [Γ]. *)
  Fixpoint stuple {Δ : C} (Γ : list B)
    : (forall A, fvar Γ A -> Tm (Δ; sty Δ A)) -> hom Δ (sctx Γ)
    := match Γ return (forall A, fvar Γ A -> Tm (Δ; sty Δ A)) -> hom Δ (sctx Γ) with
       | nil => fun _ => cwf_bang M Δ
       | cons A Γ => fun f =>
           cwf_pair M (stuple Γ (fun A' v => f A' (inl v)))
             (transport (fun T => Tm (Δ; T)) (closed_ty_subst M _ (I A))^ (f A (inr idpath)))
       end.

  Example stuple_nil {Δ : C} (f : forall A, fvar nil A -> Tm (Δ; sty Δ A))
    : stuple nil f = cwf_bang M Δ := idpath.

  (** * 3. The projection law and the uniqueness of tuples *)

  Theorem stuple_svar {Δ : C} (Γ : list B) (f : forall A, fvar Γ A -> Tm (Δ; sty Δ A)) (A : B)
    (v : fvar Γ A)
    : sub (stuple Γ f) (stot (svar Γ A v)) = stot (f A v).
  Proof.
    induction Γ as [|A' Γ IH].
    - destruct v.
    - destruct v as [v | e]; cbn.
      + refine (ap (sub _) (stot_subst _ _) @ (total_tm_fmor_comp M _ _ _)^ @ _).
        refine (ap (fun s => sub s _) (cwf_p_pair M _ _) @ _).
        exact (IH (fun A v => f A (inl v)) v).
      + destruct e. cbn. refine (ap (sub _) (stot_sq Γ A') @ _).
        refine ((cwf_ext_tm_subst M _)^ @ cwf_ext_tm_pair M _ _ @ _).
        exact (total_transport M _ _).
  Qed.

  (** A substitution into [⟦Γ⟧] is the tuple of the variables substituted along it. *)
  Theorem stuple_unique {Δ : C} (Γ : list B) (f : forall A, fvar Γ A -> Tm (Δ; sty Δ A))
    (g : hom Δ (sctx Γ)) (e : forall A v, sub g (stot (svar Γ A v)) = stot (f A v))
    : g = stuple Γ f.
  Proof.
    induction Γ as [|A Γ IH].
    - exact (cwf_bang_unique M g).
    - apply (path_cwf_ext M).
      + refine (_ @ (cwf_p_pair M _ _)^). apply IH. intros A' v.
        refine (total_tm_fmor_comp M _ _ _ @ _ @ e A' (inl v)).
        exact (ap (sub g) (stot_subst _ _)^).
      + refine (cwf_ext_tm_subst M g @ ap (sub g) (stot_sq Γ A)^ @ e A (inr idpath) @ _).
        exact ((cwf_ext_tm_pair M _ _ @ total_transport M _ _)^).
  Qed.

  Corollary stuple_comp {Θ Δ : C} (Γ : list B) (u : hom Θ Δ)
    (f : forall A, fvar Γ A -> Tm (Δ; sty Δ A))
    : cat_comp u (stuple Γ f) = stuple Γ (fun A v => closed_tm_subst M u (f A v)).
  Proof.
    apply stuple_unique. intros A v.
    refine (total_tm_fmor_comp M _ _ _ @ ap (sub u) (stuple_svar Γ f A v) @ _).
    exact (stot_subst u _)^.
  Qed.

  Corollary stuple_svar_id (Γ : list B) : stuple Γ (svar Γ) = cat_id (sctx Γ).
  Proof. symmetry. apply stuple_unique. intros A v. exact (total_tm_fmor_id M _ _). Qed.

  Corollary sp_stuple (Γ : list B) (A : B)
    : sp Γ A = stuple Γ (fun A' v => svar (cons A Γ) A' (inl v)).
  Proof. apply stuple_unique. intros A' v. exact (stot_subst _ _)^. Qed.

End Tuples.

Arguments stot {_ C} M {B} I {Δ A} a.
Arguments sctx {_ C} M {B} I Γ.
Arguments sp {_ C} M {B} I Γ A.
Arguments sq {_ C} M {B} I Γ A.
Arguments svar {_ C} M {B} I Γ A v.
Arguments stuple {_ C} M {B} I {Δ} Γ f.
