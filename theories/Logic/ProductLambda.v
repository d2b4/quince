(** The simply typed λ-calculus with unit, products and functions, the
    proof terms of the [⊤, ∧, →] fragment of natural deduction. Over a
    set [B] of base types, a type is a base type, [⊤], a product
    [A × A'] or an arrow [A ⇒ A'], and the types form a set. A term of
    type [A] in a context [Γ], a list of types, is a variable of type
    [A] in [Γ] ([FreeSCwF.fvar]), the unit [⋆], a pair, a projection,
    an abstraction or an application. A renaming from [Γ] to [Δ] sends
    each variable of [Γ] to one of [Δ] of the same type; renaming a
    term is extensional and functorial.

    Original, following Abramsky and Tzevelekos, "Introduction to
    categories and categorical logic", arXiv 1102.1313v1, Definition 89
    and Table 1.5 (p. 63), with [⊤] added as a type; the proofs follow
    section 17's arrow-only calculus, [TypeTheory/SimpleTypes] and
    [SimpleLambda].

    Contents:
    1. Types
    2. The set of types
    3. Terms
    4. Renaming
    5. The functor laws of renaming

    Layer: Logic.
    Dependencies: TypeTheory FreeSCwF; Hierarchy List; HoTT Basics,
    Types, Universes.HSet.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet.
From Quince.Hierarchy Require Import List.
From Quince.TypeTheory Require Import FreeSCwF.

(** * 1. Types *)

Inductive ptype (B : Type) : Type :=
| pbase : B -> ptype B
| punit : ptype B
| pprod : ptype B -> ptype B -> ptype B
| parr : ptype B -> ptype B -> ptype B.

Arguments pbase {B} b.
Arguments punit {B}.
Arguments pprod {B} A A'.
Arguments parr {B} A A'.

(** [b × b ⇒ b], the type of a binary operation on [b]. *)
Example ptype_binop {B : Type} (b : B) : ptype B := parr (pprod (pbase b) (pbase b)) (pbase b).

(** * 2. The set of types *)

Section Code.

  Context {B : Type}.

  Fixpoint ptype_code (A A' : ptype B) : Type
    := match A, A' with
       | pbase b, pbase b' => b = b'
       | punit, punit => Unit
       | pprod A1 A2, pprod A1' A2' => ptype_code A1 A1' * ptype_code A2 A2'
       | parr A1 A2, parr A1' A2' => ptype_code A1 A1' * ptype_code A2 A2'
       | _, _ => Empty
       end.

  Fixpoint ptype_code_refl (A : ptype B) : ptype_code A A
    := match A with
       | pbase b => idpath
       | punit => tt
       | pprod A1 A2 => (ptype_code_refl A1, ptype_code_refl A2)
       | parr A1 A2 => (ptype_code_refl A1, ptype_code_refl A2)
       end.

  Fixpoint ptype_decode (A A' : ptype B) : ptype_code A A' -> A = A'
    := match A, A' with
       | pbase b, pbase b' => fun c => ap pbase c
       | punit, punit => fun _ => idpath
       | pprod A1 A2, pprod A1' A2' => fun c =>
           ap011 pprod (ptype_decode A1 A1' (fst c)) (ptype_decode A2 A2' (snd c))
       | parr A1 A2, parr A1' A2' => fun c =>
           ap011 parr (ptype_decode A1 A1' (fst c)) (ptype_decode A2 A2' (snd c))
       | _, _ => fun c => Empty_rec c
       end.

  Global Instance ishprop_ptype_code `{IsHSet B} (A A' : ptype B) : IsHProp (ptype_code A A').
  Proof.
    revert A'.
    induction A as [b | | A1 IH1 A2 IH2 | A1 IH1 A2 IH2];
      intros [b' | | A1' A2' | A1' A2']; cbn; exact _.
  Qed.

End Code.

Example ptype_code_prod {B : Type} (b : B)
  : ptype_code (pprod (pbase b) punit) (pprod (pbase b) punit) = ((b = b) * Unit)%type
  := idpath.

Global Instance ishset_ptype {B : Type} `{IsHSet B} : IsHSet (ptype B).
Proof.
  exact (@ishset_hrel_subpaths _ ptype_code ptype_code_refl ishprop_ptype_code ptype_decode).
Qed.

Definition ptype_hset (B : HSet) : HSet := Build_HSet (ptype B).

Example ptype_hset_unit (B : HSet) : ptype_hset B := punit.

(** * 3. Terms *)

Section Terms.

  Context {B : HSet}.

  Local Notation T := (ptype_hset B).

  Inductive ptm : list T -> T -> Type :=
  | pvar {Γ : list T} {A : T} : fvar Γ A -> ptm Γ A
  | pstar {Γ : list T} : ptm Γ punit
  | ppair {Γ : list T} {A A' : T} : ptm Γ A -> ptm Γ A' -> ptm Γ (pprod A A')
  | pfst {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A
  | psnd {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A'
  | plam {Γ : list T} {A A' : T} : ptm (cons A Γ) A' -> ptm Γ (parr A A')
  | papp {Γ : list T} {A A' : T} : ptm Γ (parr A A') -> ptm Γ A -> ptm Γ A'.

  (** The variable [A] last added to [A :: Γ]. *)
  Definition pzero {Γ : list T} {A : T} : ptm (cons A Γ) A
    := pvar (inr idpath : fvar (cons A Γ) A).

  (** [λ p. ⟨π₂ p, π₁ p⟩], the swap, a proof of [A ∧ A' → A' ∧ A]. *)
  Example ptm_swap (A A' : T) : ptm nil (parr (pprod A A') (pprod A' A))
    := plam (ppair (psnd pzero) (pfst pzero)).

  (** * 4. Renaming *)

  Definition PRen (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> fvar Δ A.

  (** A renaming under a binder for [A'']: the new variable is kept. *)
  Definition plift_ren {Γ Δ : list T} (ρ : PRen Γ Δ) (A'' : T) : PRen (cons A'' Γ) (cons A'' Δ)
    := fun A v => match v with
                  | inl v => inl (ρ A v)
                  | inr e => inr e
                  end.

  (** The weakening of [Γ] into [A'' :: Γ]. *)
  Definition pwk_ren (Γ : list T) (A'' : T) : PRen Γ (cons A'' Γ) := fun A v => inl v.

  Fixpoint pren {Γ : list T} {A : T} (t : ptm Γ A) : forall {Δ : list T}, PRen Γ Δ -> ptm Δ A
    := match t with
       | pvar _ _ v => fun Δ ρ => pvar (ρ _ v)
       | pstar _ => fun Δ ρ => pstar
       | ppair _ _ _ t u => fun Δ ρ => ppair (pren t ρ) (pren u ρ)
       | pfst _ _ _ t => fun Δ ρ => pfst (pren t ρ)
       | psnd _ _ _ t => fun Δ ρ => psnd (pren t ρ)
       | plam _ _ _ t => fun Δ ρ => plam (pren t (plift_ren ρ _))
       | papp _ _ _ t u => fun Δ ρ => papp (pren t ρ) (pren u ρ)
       end.

  (** A term weakened by one variable. *)
  Definition pwk {Γ : list T} {A A'' : T} (t : ptm Γ A) : ptm (cons A'' Γ) A
    := pren t (pwk_ren Γ A'').

  Example pren_weaken (A A' A'' : T)
    : pwk (A'' := A'') (ptm_swap A A') = plam (ppair (psnd pzero) (pfst pzero))
    := idpath.

  (** * 5. The functor laws of renaming *)

  Lemma plift_ren_ext {Γ Δ : list T} (ρ ρ' : PRen Γ Δ) (h : forall A v, ρ A v = ρ' A v)
    (A'' : T) : forall A v, plift_ren ρ A'' A v = plift_ren ρ' A'' A v.
  Proof. intros A [v | e]; cbn; [exact (ap inl (h A v)) | reflexivity]. Qed.

  Lemma pren_ext {Γ : list T} {A : T} (t : ptm Γ A) {Δ : list T} (ρ ρ' : PRen Γ Δ)
    (h : forall A v, ρ A v = ρ' A v)
    : pren t ρ = pren t ρ'.
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, ρ, ρ', h |- *; cbn.
    - exact (ap pvar (h A v)).
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ h) (IHu _ _ _ h)).
    - exact (ap pfst (IH _ _ _ h)).
    - exact (ap psnd (IH _ _ _ h)).
    - exact (ap plam (IH _ _ _ (plift_ren_ext ρ ρ' h A))).
    - exact (ap011 papp (IHt _ _ _ h) (IHu _ _ _ h)).
  Qed.

  Theorem pren_id {Γ : list T} {A : T} (t : ptm Γ A) : pren t (fun A v => v) = t.
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu]; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair IHt IHu).
    - exact (ap pfst IH).
    - exact (ap psnd IH).
    - refine (ap plam (_ @ IH)). apply pren_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 papp IHt IHu).
  Qed.

  Theorem pren_pren {Γ : list T} {A : T} (t : ptm Γ A) {Δ Θ : list T} (ρ : PRen Γ Δ)
    (ρ' : PRen Δ Θ)
    : pren (pren t ρ) ρ' = pren t (fun A v => ρ' A (ρ A v)).
  Proof.
    induction t as [Γ A v | Γ | Γ A A' t IHt u IHu | Γ A A' t IH | Γ A A' t IH
                   | Γ A A' t IH | Γ A A' t IHt u IHu] in Δ, Θ, ρ, ρ' |- *; cbn.
    - reflexivity.
    - reflexivity.
    - exact (ap011 ppair (IHt _ _ _ _) (IHu _ _ _ _)).
    - exact (ap pfst (IH _ _ _ _)).
    - exact (ap psnd (IH _ _ _ _)).
    - refine (ap plam (IH _ _ _ _ @ _)). apply pren_ext. intros A'' [v | e]; reflexivity.
    - exact (ap011 papp (IHt _ _ _ _) (IHu _ _ _ _)).
  Qed.

End Terms.

Arguments ptm B Γ A : clear implicits.
Arguments PRen {B} Γ Δ.

(** Over [Unit], [λ x. ⟨x, ⋆⟩] at the base type. *)
Example ptm_pair_unit
  : ptm (Build_HSet Unit) nil (parr (pbase tt) (pprod (pbase tt) punit))
  := plam (ppair pzero pstar).
