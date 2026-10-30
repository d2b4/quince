(** Inclusion of hypothesis lists, [ctx_incl Γ Δ]: every hypothesis
    of [Γ] is one of [Δ], with its proof of membership. It is a
    preorder with the empty list least, and is kept by adding a
    hypothesis at the head, under the head or on the right, by
    swapping the first two, by dropping a head that occurs again, and
    by shifting the free variables. Every Logic file that weakens a
    derivation uses it.

    Original. Moved here on 2026-10-30 from [Logic/NaturalDeduction]
    ([ctx_incl], [ctx_incl_cons], [ctx_incl_tl], [ctx_incl_shift]),
    [Logic/ClassicalG3] ([ctx_incl_refl]), [Logic/Lindenbaum]
    ([ctx_incl_nil]) and [Logic/G3Structural] ([ctx_incl_trans],
    [ctx_incl_absorb], [ctx_incl_under], [ctx_incl_swap]), so that the
    preorder's laws sit beside its definition.

    Contents:
    1. The inclusion
    2. Its laws

    Layer: Logic.
    Dependencies: Logic Syntax; Hierarchy List, ListLength; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength.
From Quince.Logic Require Import Syntax.

Local Open Scope list_scope.

(** * 1. The inclusion *)

Definition ctx_incl {Sg : FolSig} {n : nat} (Γ Δ : list (form Sg n)) : Type
  := forall φ, InList φ Γ -> InList φ Δ.

(** * 2. Its laws *)

Section Laws.

  Context {Sg : FolSig}.

  Definition ctx_incl_refl {n : nat} (Γ : list (form Sg n)) : ctx_incl Γ Γ
    := fun _ i => i.

  Definition ctx_incl_nil {n : nat} (Γ : list (form Sg n)) : ctx_incl nil Γ
    := fun _ e => Empty_rec e.

  Lemma ctx_incl_trans {n : nat} {Γ Δ Θ : list (form Sg n)}
    (h : ctx_incl Γ Δ) (k : ctx_incl Δ Θ) : ctx_incl Γ Θ.
  Proof.
    intros ψ i. exact (k ψ (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_cons {n : nat} (φ : form Sg n) {Γ Δ : list (form Sg n)}
    (h : ctx_incl Γ Δ) : ctx_incl (φ :: Γ) (φ :: Δ).
  Proof.
    intros ψ [p | i].
    - exact (inl p).
    - exact (inr (h ψ i)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_tl {n : nat} (φ : form Sg n) (Γ : list (form Sg n)) : ctx_incl Γ (φ :: Γ).
  Proof.
    intros ψ i. exact (inr i).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_shift {n : nat} {Γ Δ : list (form Sg n)} (h : ctx_incl Γ Δ)
    : ctx_incl (ctx_shift Γ) (ctx_shift Δ).
  Proof.
    intros ψ i.
    destruct (inlist_map' fshift Γ ψ i) as [φ [p j]].
    destruct p. exact (inlist_map fshift Δ φ (h φ j)).
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis already in the list may be dropped from its head. *)
  Lemma ctx_incl_absorb {n : nat} {φ : form Sg n} {Γ : list (form Sg n)} (i : InList φ Γ)
    : ctx_incl (φ :: Γ) Γ.
  Proof.
    intros ψ [p | j].
    - exact (transport (fun x => InList x Γ) p i).
    - exact j.
  Defined. (* data: membership is proof-relevant *)

  (** A hypothesis added under the head. *)
  Lemma ctx_incl_under {n : nat} (φ : form Sg n) {A : form Sg n} {Δ Γ : list (form Sg n)}
    (h : ctx_incl Δ (A :: Γ)) : ctx_incl (φ :: Δ) (A :: φ :: Γ).
  Proof.
    intros ψ [p | i].
    - exact (inr (inl p)).
    - destruct (h ψ i) as [q | j].
      + exact (inl q).
      + exact (inr (inr j)).
  Defined. (* data: membership is proof-relevant *)

  Lemma ctx_incl_swap {n : nat} (φ ψ : form Sg n) (Γ : list (form Sg n))
    : ctx_incl (φ :: ψ :: Γ) (ψ :: φ :: Γ).
  Proof.
    intros χ [p | [p | i]].
    - exact (inr (inl p)).
    - exact (inl p).
    - exact (inr (inr i)).
  Defined. (* data: membership is proof-relevant *)

End Laws.

(** Swapping sends the first hypothesis to the second place. *)
Example ctx_incl_swap_head
  : ctx_incl_swap rel_total fbot nil rel_total (inl idpath) = inr (inl idpath)
  := idpath.

(** Reflexivity followed by adding a head is adding the head. *)
Example ctx_incl_trans_refl_tl
  : ctx_incl_trans (ctx_incl_refl nil) (ctx_incl_tl rel_total nil) = ctx_incl_tl rel_total nil
  := idpath.
