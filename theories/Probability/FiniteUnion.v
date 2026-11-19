(** The union bound over a finite index type. For events [U i] indexed
    by a type [I] with [Finite I], their union [sup U] is measurable and
    its probability is at most [Σ_i P (U i)], the finite sum of
    Combinatorics/FiniteSum. Over [Fin n] by induction, since the union
    over [Fin (S n)] is the union over [Fin n] joined with the last
    event; over any finite type through an enumeration, which exists
    merely, as both conclusions are propositions. UnionBound's
    [prob_union_upto_le] is the same bound for events indexed by
    [0, ..., n]. Example: over [Fin 1], the union is at most the one event.

    Original; nothing copied.

    Contents:
    1. Unions over [Fin n]
    2. Unions over a finite type
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations
  HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure FiniteSpace.
Local Open Scope hierarchy_scope.

Section FiniteUnion.

  (** * 1. Unions over [Fin n] *)

  Lemma sup_fin_zero `{ua : Univalence} {X : Type} (U : Fin 0 -> X -> HProp) : sup U = ⊥.
  Proof.
    apply path_subset.
    - apply subset_sup_least. intros [].
    - intros x [].
  Qed.

  Lemma sup_fin_succ `{ua : Univalence} {X : Type} (n : nat) (U : Fin (S n) -> X -> HProp)
    : sup U = sup (fun k => U (inl k)) ⊔ U (inr tt).
  Proof.
    apply path_subset.
    - apply subset_sup_least. intros [k | []] x u.
      + exact (tr (inl (tr (k; u)))).
      + exact (tr (inr u)).
    - intros x s. strip_truncations. destruct s as [s | u].
      + strip_truncations. destruct s as [k u]. exact (tr (inl k; u)).
      + exact (tr (inr tt; u)).
  Qed.

  Lemma measurable_sup_fin `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (n : nat) (U : Fin n -> X -> HProp)
    (mU : forall k, is_measurable (U k))
    : is_measurable (sup U).
  Proof.
    induction n as [| n IH].
    - rewrite sup_fin_zero. exact measurable_bot.
    - rewrite sup_fin_succ.
      exact (measurable_join _ _ (IH _ (fun k => mU (inl k))) (mU (inr tt))).
  Qed.

  Theorem prob_sup_fin_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (n : nat) (U : Fin n -> X -> HProp)
    (mU : forall k, is_measurable (U k))
    : P (sup U) ≤ sum_fin n (fun k => P (U k)).
  Proof.
    induction n as [| n IH].
    - rewrite sup_fin_zero, measure_bot. exact (Rle_refl _).
    - rewrite sup_fin_succ.
      refine (Rle_trans _ _ _ (prob_join_le P _ _
                                 (measurable_sup_fin n _ (fun k => mU (inl k))) (mU (inr tt))) _).
      exact (Rplus_le_compat _ _ _ _ (IH _ (fun k => mU (inl k))) (Rle_refl _)).
  Qed.

  (** * 2. Unions over a finite type *)

  Lemma sup_equiv `{ua : Univalence}
      {X : Type} {I : Type} (n : nat) (e : I <~> Fin n) (U : I -> X -> HProp)
    : sup U = sup (fun k => U (e^-1 k)).
  Proof.
    apply path_subset.
    - apply subset_sup_least. intros i x u.
      refine (tr (e i; _)). exact (transport (fun j => U j x) (eissect e i)^ u).
    - apply subset_sup_least. intros k x u. exact (tr (e^-1 k; u)).
  Qed.

  Theorem measurable_sup_finite `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {I : Type} `{H1 : !Finite I}
      (U : I -> X -> HProp) (mU : forall i, is_measurable (U i)) : is_measurable (sup U).
  Proof.
    refine (Trunc_rec (fun e => _) (merely_equiv_fin I)).
    rewrite (sup_equiv _ e). exact (measurable_sup_fin _ _ (fun k => mU _)).
  Qed.

  Theorem prob_sup_finite_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} {I : Type} `{H1 : !Finite I}
      (U : I -> X -> HProp) (mU : forall i, is_measurable (U i))
      : P (sup U) ≤ fsum (fun i => P (U i)).
  Proof.
    pose proof (merely_equiv_fin I) as e. strip_truncations.
    rewrite (fsum_enum _ e), (sup_equiv _ e). exact (prob_sup_fin_le P _ _ (fun k => mU _)).
  Qed.

End FiniteUnion.

(** * 3. Examples *)

Example prob_sup_fin_one `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (U : Fin 1 -> X -> HProp)
  (mU : forall k, is_measurable (U k))
  : P (sup U) ≤ 0 + P (U (inr tt)).
Proof. exact (prob_sup_fin_le P 1 U mU). Qed.
