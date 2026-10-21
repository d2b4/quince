(** Σ-types in a category with families. A Σ-structure gives, for a
    type [A] in [Γ] and a type [B] in [Γ.A], a type [Σ(A, B)] in [Γ]
    and a pairing [⟨a, b⟩] of a term [a] of [A] with a term [b] of
    [B[⟨id, a⟩]], an equivalence onto the terms of [Σ(A, B)]; the type
    is stable under substitution, [Σ(A, B)[s] = Σ(A[s], B[s⁺])], and so
    is pairing, [⟨a, b⟩[s] = ⟨a[s], b[s]⟩]. The inverse of pairing gives
    the projections [fst] and [snd], with [fst ⟨a, b⟩ = a],
    [snd ⟨a, b⟩ = b], [⟨fst c, snd c⟩ = c], and [fst] stable under
    substitution.

    Original, following Castellan, Clairambault and Dybjer, "Categories
    with families: unityped, simply typed, dependently typed", arXiv
    1904.00827v2, Definition 26 (page 36), with the equations of
    Definition 12 that it names: the term formers and their first three
    equations are stated as pairing being an equivalence, the
    isomorphism the paragraph after Definition 26 describes.

    Contents:
    1. Σ-structures
    2. Projections

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken; Categories Category, Functor,
    Elements; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken.

Section Sigma.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Σ-structures *)

  (** Pairs of a term [a] of [A] and a term of [B[⟨id, a⟩]]. *)
  Definition sig_tm_pairs {Γ : C} (A : Ty Γ) (B : Ty (cwf_ext M Γ A)) : Type
    := {a : Tm (Γ; A) & Tm (Γ; ty_subst Ty (cwf_inst M a) B)}.

  (** [(a, b) ↦ (a[s], b[s])], a pair for [A[s]] and [B[s⁺]]. *)
  Definition sig_tm_pairs_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (x : sig_tm_pairs A B) : sig_tm_pairs (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B)
    := (tm_subst Ty Tm s x.1;
        transport (fun B' => Tm (Δ; B')) (cwf_inst_subst_ty M s x.1 B) (tm_subst Ty Tm s x.2)).

  Example sig_tm_pairs_subst_fst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (x : sig_tm_pairs A B) : (sig_tm_pairs_subst s x).1 = tm_subst Ty Tm s x.1 := idpath.

  Record SigmaStr := {
    sig_ty : forall (Γ : C) (A : Ty Γ), Ty (cwf_ext M Γ A) -> Ty Γ ;
    sig_pair : forall (Γ : C) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)),
      sig_tm_pairs A B -> Tm (Γ; sig_ty Γ A B) ;
    sig_pair_equiv : forall (Γ : C) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)),
      IsEquiv (sig_pair Γ A B) ;
    sig_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A)),
      ty_subst Ty s (sig_ty Γ A B)
      = sig_ty Δ (ty_subst Ty s A) (ty_subst Ty (cwf_weaken M s A) B) ;
    sig_pair_subst : forall (Γ Δ : C) (s : hom Δ Γ) (A : Ty Γ) (B : Ty (cwf_ext M Γ A))
      (x : sig_tm_pairs A B),
      transport (fun B' => Tm (Δ; B')) (sig_ty_subst Γ Δ s A B)
        (tm_subst Ty Tm s (sig_pair Γ A B x))
      = sig_pair Δ _ _ (sig_tm_pairs_subst s x) }.

  Context (S : SigmaStr).

  (** * 2. Projections *)

  Definition sig_unpair {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    : Tm (Γ; sig_ty S Γ A B) -> sig_tm_pairs A B
    := @equiv_inv _ _ _ (sig_pair_equiv S Γ A B).

  (** [fst c] and [snd c], a term of [B[⟨id, fst c⟩]]. *)
  Definition sig_fst {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; sig_ty S Γ A B))
    : Tm (Γ; A)
    := (sig_unpair c).1.

  Definition sig_snd {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; sig_ty S Γ A B))
    : Tm (Γ; ty_subst Ty (cwf_inst M (sig_fst c)) B)
    := (sig_unpair c).2.

  Example sig_fst_snd {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; sig_ty S Γ A B))
    : ((sig_fst c; sig_snd c) : sig_tm_pairs A B) = sig_unpair c := idpath.

  (** [fst ⟨a, b⟩ = a]. *)
  Definition sig_fst_pair {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (x : sig_tm_pairs A B)
    : sig_fst (sig_pair S Γ A B x) = x.1
    := (eissect _ x)..1.

  (** [snd ⟨a, b⟩ = b], along [fst ⟨a, b⟩ = a]. *)
  Lemma sig_snd_pair {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (x : sig_tm_pairs A B)
    : transport (fun a => Tm (Γ; ty_subst Ty (cwf_inst M a) B)) (sig_fst_pair x)
        (sig_snd (sig_pair S Γ A B x))
      = x.2.
  Proof. exact (eissect _ x)..2. Qed.

  (** [⟨fst c, snd c⟩ = c]. *)
  Lemma sig_pair_eta {Γ : C} {A : Ty Γ} {B : Ty (cwf_ext M Γ A)} (c : Tm (Γ; sig_ty S Γ A B))
    : sig_pair S Γ A B (sig_fst c; sig_snd c) = c.
  Proof. exact (eisretr _ c). Qed.

  (** [fst(c)[s] = fst(c[s])]. *)
  Theorem sig_fst_subst {Γ Δ : C} (s : hom Δ Γ) {A : Ty Γ} {B : Ty (cwf_ext M Γ A)}
    (c : Tm (Γ; sig_ty S Γ A B))
    : sig_fst (transport (fun B' => Tm (Δ; B')) (sig_ty_subst S Γ Δ s A B) (tm_subst Ty Tm s c))
      = tm_subst Ty Tm s (sig_fst c).
  Proof.
    refine (ap (fun c' => sig_fst (transport (fun B' => Tm (Δ; B')) (sig_ty_subst S Γ Δ s A B)
                                     (tm_subst Ty Tm s c'))) (sig_pair_eta c)^ @ _).
    exact (ap sig_fst (sig_pair_subst S Γ Δ s A B _) @ sig_fst_pair _).
  Qed.

End Sigma.

Arguments sig_ty {_ C M} S {Γ} A B : rename.
Arguments sig_pair {_ C M} S {Γ A B} x : rename.
Arguments sig_fst {_ C M} S {Γ A B} c : rename.
Arguments sig_snd {_ C M} S {Γ A B} c : rename.
