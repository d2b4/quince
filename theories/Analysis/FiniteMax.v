(** The maximum of a real family over a finite type. The non-negative
    reals under [Rmax] form a commutative monoid with unit [0], so
    Combinatorics/FiniteSum's [fsum] in that monoid is a maximum that
    needs no chosen enumeration of the type. Applied to
    [x ↦ Rmax 0 (f x)] it gives [fmax f], the maximum of [f] and [0]:
    each value of [f] is at most [fmax f], [fmax f] is non-negative,
    and it is at most any non-negative common upper bound. For a
    non-negative family, such as [x ↦ |f x|], it is the maximum.
    Example: over [Fin 2] it is [Rmax 0 (Rmax (f 0) (f 1))].

    Original; Mathlib's [Finset.sup'] and [Finset.sup'_le] gave the
    statement shapes only.

    Contents:
    1. The monoid of non-negative reals under the maximum
    2. The maximum over a finite type
    3. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
Local Open Scope hierarchy_scope.

(** * 1. The monoid of non-negative reals under the maximum *)

(** The carrier of the monoid, formed once. *)
Definition NonNegR : Type := {x : R & 0 ≤ x}.

Definition nonneg_max `{lem : ExcludedMiddle} `{ua : Univalence} (a b : NonNegR) : NonNegR
  := (Rmax a.1 b.1; Rle_trans _ _ _ a.2 (Rmax_l _ _)).

Definition nonneg_zero : NonNegR := (0; Rle_refl 0).

Local Instance plus_nonneg_max `{lem : ExcludedMiddle} `{ua : Univalence}
    : Plus NonNegR := nonneg_max.
Local Instance zero_nonneg_max : Zero NonNegR := nonneg_zero.

Local Instance iscommutativemonoid_nonneg_max `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsCommutativeMonoid (A := NonNegR) plus zero.
Proof.
  repeat split.
  - exact _.
  - intros a b c. apply path_sigma_hprop. exact (Rmax_assoc _ _ _).
  - intros a. apply path_sigma_hprop. exact (Rmax_right _ _ a.2).
  - intros a. apply path_sigma_hprop. exact (Rmax_left _ _ a.2).
  - intros a b. apply path_sigma_hprop. exact (Rmax_comm _ _).
Qed.

Lemma sum_fin_max_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (g : Fin n -> NonNegR) (k : Fin n)
  : (g k).1 ≤ (sum_fin n g).1.
Proof.
  induction n as [| n IH].
  - destruct k.
  - destruct k as [k | []].
    + exact (Rle_trans _ _ _ (IH (fun j => g (inl j)) k) (Rmax_l _ _)).
    + exact (Rmax_r _ _).
Qed.

Lemma sum_fin_max_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (g : Fin n -> NonNegR) (c : R) (hc : 0 ≤ c)
  (h : forall k, (g k).1 ≤ c)
  : (sum_fin n g).1 ≤ c.
Proof.
  induction n as [| n IH].
  - exact hc.
  - exact (Rmax_lub _ _ _ (IH (fun j => g (inl j)) (fun j => h (inl j))) (h (inr tt))).
Qed.

(** * 2. The maximum over a finite type *)

Section FiniteMax.

  Definition fmax_term `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (f : X -> R) (x : X) : NonNegR := (Rmax 0 (f x); Rmax_l 0 (f x)).

  Definition fmax `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (f : X -> R) : R := (fsum (fmax_term f)).1.

  Lemma fmax_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (f : X -> R) : 0 ≤ fmax f.
  Proof. exact (fsum (fmax_term f)).2. Qed.

  Lemma fmax_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (f : X -> R) (x : X) : f x ≤ fmax f.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    unfold fmax. rewrite (fsum_enum _ e). unfold sum_along.
    refine (Rle_trans _ _ _ (Rmax_r 0 (f x)) _).
    refine (transport (fun y => Rmax 0 (f y) ≤ _) (eissect e x) _).
    exact (sum_fin_max_ge _ (fun k => fmax_term f (e^-1 k)) (e x)).
  Qed.

  Lemma fmax_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X}
      (f : X -> R) (c : R) (hc : 0 ≤ c) (h : forall x, f x ≤ c) : fmax f ≤ c.
  Proof.
    pose proof (merely_equiv_fin X) as e. strip_truncations.
    unfold fmax. rewrite (fsum_enum _ e). unfold sum_along.
    exact (sum_fin_max_le _ (fun k => fmax_term f (e^-1 k)) c hc (fun k => Rmax_lub _ _ _ hc (h _))).
  Qed.

  Lemma fmax_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (f g : X -> R) (h : forall x, f x = g x) : fmax f = fmax g.
  Proof.
    apply Rle_antisym; apply fmax_le; try exact (fmax_nonneg _); intros x.
    - exact (transport (fun t => t ≤ _) (h x)^ (fmax_ge g x)).
    - exact (transport (fun t => t ≤ _) (h x) (fmax_ge f x)).
  Qed.

  Lemma fmax_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} (f g : X -> R) (h : forall x, f x ≤ g x) : fmax f ≤ fmax g.
  Proof.
    exact (fmax_le f _ (fmax_nonneg g) (fun x => Rle_trans _ _ _ (h x) (fmax_ge g x))).
  Qed.

  Lemma fmax_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X} : fmax (fun _ => 0) = 0.
  Proof.
    exact (Rle_antisym _ _ (fmax_le _ 0 (Rle_refl 0) (fun _ => Rle_refl 0)) (fmax_nonneg _)).
  Qed.

  (** A non-negative family whose maximum is zero vanishes. *)
  Lemma fmax_eq_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Finite X}
      (f : X -> R) (hf : forall x, 0 ≤ f x) (h : fmax f = 0) (x : X) : f x = 0.
  Proof.
    exact (Rle_antisym _ _ (transport (fun t => f x ≤ t) h (fmax_ge f x)) (hf x)).
  Qed.

End FiniteMax.

(** * 3. Examples *)

Example fmax_fin_two `{lem : ExcludedMiddle} `{ua : Univalence} (f : Fin 2 -> R)
  : fmax f = Rmax 0 (Rmax (f (inl (inr tt))) (f (inr tt))).
Proof.
  apply Rle_antisym.
  - refine (fmax_le f _ (Rmax_l _ _) _). intros [[[] | []] | []].
    + exact (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_r 0 _)).
    + exact (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_r 0 _)).
  - refine (Rmax_lub _ _ _ (fmax_nonneg f) (Rmax_lub _ _ _ (fmax_ge f _) (fmax_ge f _))).
Qed.

Example fmax_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : R) (hc : 0 ≤ c) : fmax (fun _ : Fin 1 => c) = c.
Proof.
  exact (Rle_antisym _ _ (fmax_le _ c hc (fun _ => Rle_refl c)) (fmax_ge _ (inr tt))).
Qed.
