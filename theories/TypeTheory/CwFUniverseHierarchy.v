(** A cumulative hierarchy of universes in a category with families.
    Universes [U₀, U₁, ...] indexed by the naturals, each a Tarski
    universe, with a code [uₙ] of [Uₙ] in [Uₙ₊₁] whose decoding is
    [Uₙ], and a lift of the codes of [Uₙ] to codes of [Uₙ₊₁] that keeps
    their decodings; the codes and the lifts are stable under
    substitution. Lifting [k] times sends codes of [Uₙ] to codes of
    [Uₖ₊ₙ], with the same decoding and stable under substitution, so
    [Uₙ] has a code in every universe above it.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 2.1.6 (pages 12-13): a
    universe closed under another universe; and page 17, the sequence
    of universes of the extended calculus of constructions, each
    containing a code for the one before. The lifts, cumulativity, are
    added here.

    Contents:
    1. Cumulative hierarchies
    2. Iterated lifts

    Layer: TypeTheory.
    Dependencies: CwF, CwFUniverse; Categories Category, Functor,
    Elements; Hierarchy Operations, Notations; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CwF CwFUniverse.

Section Hierarchy.

  Context `{Funext} {C : PreCategory} (M : CwF C).

  Local Notation Ty := (cwf_ty M).
  Local Notation Tm := (cwf_tm M).

  (** * 1. Cumulative hierarchies *)

  Record UnivHierarchy := {
    hier_univ : nat -> UnivStr M ;
    hier_code : forall (n : nat) (Γ : C), Tm (Γ; univ_ty (hier_univ (S n)) Γ) ;
    hier_code_el : forall (n : nat) (Γ : C),
      univ_el (hier_univ (S n)) (hier_code n Γ) = univ_ty (hier_univ n) Γ ;
    hier_code_subst : forall (n : nat) (Γ Δ : C) (s : hom Δ Γ),
      univ_subst (hier_univ (S n)) s (hier_code n Γ) = hier_code n Δ ;
    hier_lift : forall (n : nat) (Γ : C),
      Tm (Γ; univ_ty (hier_univ n) Γ) -> Tm (Γ; univ_ty (hier_univ (S n)) Γ) ;
    hier_lift_el : forall (n : nat) (Γ : C) (a : Tm (Γ; univ_ty (hier_univ n) Γ)),
      univ_el (hier_univ (S n)) (hier_lift n Γ a) = univ_el (hier_univ n) a ;
    hier_lift_subst : forall (n : nat) (Γ Δ : C) (s : hom Δ Γ)
      (a : Tm (Γ; univ_ty (hier_univ n) Γ)),
      univ_subst (hier_univ (S n)) s (hier_lift n Γ a)
      = hier_lift n Δ (univ_subst (hier_univ n) s a) }.

  (** * 2. Iterated lifts *)

  Context (L : UnivHierarchy).

  Local Notation V := (hier_univ L).

  (** A code of [Uₙ] lifted to [Uₖ₊ₙ]. *)
  Fixpoint hier_lift_by (k : nat) {n : nat} {Γ : C} (a : Tm (Γ; univ_ty (V n) Γ))
    : Tm (Γ; univ_ty (V (k + n)%nat) Γ)
    := match k with
       | O => a
       | S k' => hier_lift L (k' + n)%nat Γ (hier_lift_by k' a)
       end.

  Example hier_lift_by_one {n : nat} {Γ : C} (a : Tm (Γ; univ_ty (V n) Γ))
    : hier_lift_by 1 a = hier_lift L n Γ a := idpath.

  Lemma hier_lift_by_el (k : nat) {n : nat} {Γ : C} (a : Tm (Γ; univ_ty (V n) Γ))
    : univ_el (V (k + n)%nat) (hier_lift_by k a) = univ_el (V n) a.
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (hier_lift_el L _ Γ _ @ IH).
  Qed.

  Lemma hier_lift_by_subst (k : nat) {n : nat} {Γ Δ : C} (s : hom Δ Γ)
    (a : Tm (Γ; univ_ty (V n) Γ))
    : univ_subst (V (k + n)%nat) s (hier_lift_by k a) = hier_lift_by k (univ_subst (V n) s a).
  Proof.
    induction k as [|k IH].
    - reflexivity.
    - exact (hier_lift_subst L _ Γ Δ s _ @ ap (hier_lift L _ Δ) IH).
  Qed.

  (** The code of [Uₙ] in [Uₖ₊ₙ₊₁]. *)
  Definition hier_code_by (k n : nat) (Γ : C) : Tm (Γ; univ_ty (V (k + S n)%nat) Γ)
    := hier_lift_by k (hier_code L n Γ).

  Example hier_code_by_zero (n : nat) (Γ : C) : hier_code_by 0 n Γ = hier_code L n Γ := idpath.

  Lemma hier_code_by_el (k n : nat) (Γ : C)
    : univ_el (V (k + S n)%nat) (hier_code_by k n Γ) = univ_ty (V n) Γ.
  Proof. exact (hier_lift_by_el k _ @ hier_code_el L n Γ). Qed.

  Lemma hier_code_by_subst (k n : nat) {Γ Δ : C} (s : hom Δ Γ)
    : univ_subst (V (k + S n)%nat) s (hier_code_by k n Γ) = hier_code_by k n Δ.
  Proof. exact (hier_lift_by_subst k s _ @ ap (hier_lift_by k) (hier_code_subst L n Γ Δ s)). Qed.

End Hierarchy.

Arguments hier_lift_by {_ C M} L k {n Γ} a : rename.
Arguments hier_code_by {_ C M} L k n Γ : rename.
Arguments hier_univ {_ C M} L n : rename.
Arguments hier_code {_ C M} L n Γ : rename.
Arguments hier_code_el {_ C M} L n Γ : rename.
Arguments hier_code_subst {_ C M} L n {Γ Δ} s : rename.
Arguments hier_lift {_ C M} L {n Γ} a : rename.
Arguments hier_lift_el {_ C M} L {n Γ} a : rename.
Arguments hier_lift_subst {_ C M} L {n Γ Δ} s a : rename.
