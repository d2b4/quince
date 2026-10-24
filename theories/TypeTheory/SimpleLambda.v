(** Well-scoped, well-typed simply typed λ-terms. Over a set [B] of base
    types, a term of type [A] in a context [Γ], a list of simple types,
    is a variable of type [A] in [Γ] ([FreeSCwF.fvar]), an abstraction
    [λ t] of a term of [A'] in [A :: Γ], of type [A ⇒ A'], or an
    application [t u] of a term of [A ⇒ A'] to a term of [A]. A renaming
    from [Γ] to [Δ] sends each variable of [Γ] to one of [Δ] of the same
    type; under a binder it is lifted, keeping the new variable. Renaming
    a term is extensional in the renaming, and functorial: the identity
    renaming fixes a term and renaming twice is renaming by the
    composite.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Proposition 7, Construction 2 (pages 27-28): the terms
    [var], [λ] and [ap], well-scoped over lists of types; the shapes of
    the laws are those of [Binding] for untyped syntax.

    Contents:
    1. Terms
    2. Renaming
    3. The functor laws of renaming

    Layer: TypeTheory.
    Dependencies: SimpleTypes, FreeSCwF; HoTT Basics, Types,
    Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import SimpleTypes FreeSCwF.

(** * 1. Terms *)

Section Terms.

  Context {B : HSet}.

  Local Notation T := (stype_hset B).

  Inductive ltm : list T -> T -> Type :=
  | lvar {Γ : list T} {A : T} : fvar Γ A -> ltm Γ A
  | llam {Γ : list T} {A A' : T} : ltm (cons A Γ) A' -> ltm Γ (tarr A A')
  | lapp {Γ : list T} {A A' : T} : ltm Γ (tarr A A') -> ltm Γ A -> ltm Γ A'.

  (** The variable [A] last added to [A :: Γ]. *)
  Definition lzero {Γ : list T} {A : T} : ltm (cons A Γ) A
    := lvar (inr idpath : fvar (cons A Γ) A).

  (** [λ x. x], the identity at [A]. *)
  Example ltm_id (A : T) : ltm nil (tarr A A) := llam lzero.

  (** * 2. Renaming *)

  Definition Ren (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> fvar Δ A.

  (** A renaming under a binder for [A'']: the new variable is kept. *)
  Definition llift_ren {Γ Δ : list T} (ρ : Ren Γ Δ) (A'' : T) : Ren (cons A'' Γ) (cons A'' Δ)
    := fun A v => match v with
                  | inl v => inl (ρ A v)
                  | inr e => inr e
                  end.

  (** The weakening of [Γ] into [A'' :: Γ]. *)
  Definition wk_ren (Γ : list T) (A'' : T) : Ren Γ (cons A'' Γ) := fun A v => inl v.

  Fixpoint lren {Γ : list T} {A : T} (t : ltm Γ A) : forall {Δ : list T}, Ren Γ Δ -> ltm Δ A
    := match t with
       | lvar _ _ v => fun Δ ρ => lvar (ρ _ v)
       | llam _ _ _ t => fun Δ ρ => llam (lren t (llift_ren ρ _))
       | lapp _ _ _ t u => fun Δ ρ => lapp (lren t ρ) (lren u ρ)
       end.

  Example lren_weaken (A A'' : T) : lren (ltm_id A) (wk_ren nil A'') = llam lzero := idpath.

  (** * 3. The functor laws of renaming *)

  Lemma llift_ren_ext {Γ Δ : list T} (ρ ρ' : Ren Γ Δ) (h : forall A v, ρ A v = ρ' A v) (A'' : T)
    : forall A v, llift_ren ρ A'' A v = llift_ren ρ' A'' A v.
  Proof. intros A [v | e]; cbn; [exact (ap inl (h A v)) | reflexivity]. Qed.

  Lemma lren_ext {Γ : list T} {A : T} (t : ltm Γ A) {Δ : list T} (ρ ρ' : Ren Γ Δ)
    (h : forall A v, ρ A v = ρ' A v)
    : lren t ρ = lren t ρ'.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, ρ, ρ', h |- *; cbn.
    - exact (ap lvar (h A v)).
    - exact (ap llam (IH _ _ _ (llift_ren_ext ρ ρ' h A))).
    - exact (ap011 lapp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  Theorem lren_id {Γ : list T} {A : T} (t : ltm Γ A) : lren t (fun A v => v) = t.
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu]; cbn.
    - reflexivity.
    - refine (ap llam (_ @ IH)). apply lren_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 lapp IHt IHu).
  Qed.

  Theorem lren_lren {Γ : list T} {A : T} (t : ltm Γ A) {Δ Θ : list T} (ρ : Ren Γ Δ)
    (ρ' : Ren Δ Θ)
    : lren (lren t ρ) ρ' = lren t (fun A v => ρ' A (ρ A v)).
  Proof.
    induction t as [Γ A v | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, ρ, ρ' |- *; cbn.
    - reflexivity.
    - refine (ap llam (IH _ _ _ _ @ _)). apply lren_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 lapp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

End Terms.

Arguments ltm B Γ A : clear implicits.
Arguments Ren {B} Γ Δ.

(** Over [Unit], [λ f. λ x. f x] at the base type. *)
Example ltm_apply
  : ltm (Build_HSet Unit) nil
      (tarr (tarr (tbase tt) (tbase tt)) (tarr (tbase tt) (tbase tt)))
  := llam (llam (lapp (lvar (inl (inr idpath) : fvar (cons _ (cons _ nil)) _)) lzero)).
