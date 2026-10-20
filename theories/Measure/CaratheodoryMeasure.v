(** Carathéodory's theorem. Under Univalence and [ExcludedMiddle], the
    Carathéodory measurable subsets of an outer measure [nu] form a
    σ-algebra, and [nu] restricted to them is a measure, complete in
    that every subset of a null subset is measurable.

    For a disjoint sequence [E] of measurable subsets, [nu] of [A] met
    with the finite union [union_upto E n] is the partial sum of the
    [nu (A ⊓ E k)]; letting [n] grow, the sum of the [nu (A ⊓ E k)] and
    [nu] of the rest of [A] are at most [nu A], so the union of [E] is
    measurable and, at [A] the union itself, [nu] is countably additive.
    An arbitrary sequence of measurable subsets has the same union as
    the disjoint differences of its finite unions.

    Original; Folland, *Real Analysis*, section 1.4 (theorem 1.11, the
    second half), for the statements, with FormalML's
    [μ_measurable_countable_disjoint_additivity] (ProbTheory/Measures,
    commit 8ee433dc) read for the shape.

    Contents:
    1. Finite unions of a disjoint sequence
    2. Countable unions
    3. Carathéodory's theorem

    Layer: Measure.
    Dependencies: Caratheodory, MeasureLimits, Measure,
    DisjointDifferences, FiniteMeasure, SigmaAlgebra, ExtendedReal,
    ExtendedSup, ExtendedSeries; Hierarchy Operations, Notations,
    Orders, RangeSum, HPropLattice, CompleteLattice, Subsets; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice
  CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure DisjointDifferences ExtendedReal
  ExtendedSup ExtendedSeries Measure MeasureLimits Caratheodory.

Local Open Scope hierarchy_scope.

Section CaratheodoryTheorem.

  Context {X : Type} (nu : (X -> HProp) -> ennreal) `{!IsOuterMeasure nu}
    `{Univalence} `{ExcludedMiddle}.

  (** * 1. Finite unions of a disjoint sequence *)

  Lemma union_upto_member (E : nat -> X -> HProp) (n : nat) (x : X) (w : union_upto E n x)
    : merely {k : nat & ((k <= n)%nat * E k x)%type}.
  Proof.
    revert w. induction n as [| n IH]; intro w.
    - exact (tr (0%nat; (leq_refl 0, w))).
    - cbn in w. strip_truncations. destruct w as [w | e].
      + exact (Trunc_functor (-1) (fun s => (s.1; (leq_succ_r (fst s.2), snd s.2))) (IH w)).
      + exact (tr (S n; (leq_refl _, e))).
  Qed.

  Lemma subset_union_upto_sup (E : nat -> X -> HProp) (n : nat) : subset (union_upto E n) (sup E).
  Proof.
    intros x w. exact (Trunc_functor (-1) (fun s => (s.1; snd s.2)) (union_upto_member E n x w)).
  Qed.

  Lemma caratheodory_union_upto (E : nat -> X -> HProp) (mE : forall n, caratheodory nu (E n))
    (n : nat)
    : caratheodory nu (union_upto E n).
  Proof.
    induction n as [| n IH]; [exact (mE 0%nat) | exact (caratheodory_join nu _ _ IH (mE _))].
  Qed.

  Lemma caratheodory_sum_upto (E : nat -> X -> HProp) (mE : forall n, caratheodory nu (E n))
    (d : Disjoint E) (A : X -> HProp) (n : nat)
    : nu (A ⊓ union_upto E n) = sum_range (fun k => nu (A ⊓ E k)) (S n).
  Proof.
    induction n as [| n IH].
    - exact (ennreal_plus_zero_l _)^.
    - refine (mE (S n) (A ⊓ union_upto E (S n)) @ ennreal_plus_comm _ _ @ ap011 plus (_ @ IH) _).
      + apply (outer_ext nu).
        * intros x [[a w] ne]. refine (a, _). cbn in w. strip_truncations.
          destruct w as [w | e]; [exact w | destruct (ne e)].
        * intros x [a w]. refine ((a, tr (inl w)), fun e => _).
          pose proof (union_upto_member E n x w) as m. strip_truncations.
          destruct m as [k [p ek]].
          exact (lt_irrefl n (transport (fun j => (j <= n)%nat) (d k (S n) x ek e) p)).
      + apply (outer_ext nu).
        * intros x [[a _] e]. exact (a, e).
        * intros x [a e]. exact ((a, tr (inr e)), e).
  Qed.

  (** * 2. Countable unions *)

  Lemma caratheodory_disjoint_le (E : nat -> X -> HProp) (mE : forall n, caratheodory nu (E n))
    (d : Disjoint E) (A : X -> HProp)
    : esum (fun k => nu (A ⊓ E k)) + nu (A ⊓ complement (sup E)) ≤ nu A.
  Proof.
    refine (sup_seq_plus_le _ _ _ _). intros [| n].
    - refine (transport (fun w => w ≤ _) (ennreal_plus_zero_l _)^ _).
      apply outer_mono. intros x [a _]. exact a.
    - rewrite <- (caratheodory_sum_upto E mE d A n).
      refine (transitivity (ennreal_plus_le_compat _ _ _ _ (reflexivity _)
                              (outer_mono _ (A ⊓ complement (union_upto E n)) _)) _).
      + intros x [a nw]. exact (a, fun w => nw (subset_union_upto_sup E n x w)).
      + exact (transport (fun w => _ ≤ w) (caratheodory_union_upto E mE n A)^ (reflexivity _)).
  Qed.

  Lemma caratheodory_disjoint_sup (E : nat -> X -> HProp) (mE : forall n, caratheodory nu (E n))
    (d : Disjoint E)
    : caratheodory nu (sup E).
  Proof.
    apply (caratheodory_of_ge nu). intro A.
    refine (transitivity _ (caratheodory_disjoint_le E mE d A)).
    refine (ennreal_plus_le_compat _ _ _ _ _ (reflexivity _)).
    rewrite (outer_ext nu (A ⊓ sup E) (sup (fun k => A ⊓ E k))).
    - apply outer_sigma_subadditive. intro n. exact (le_esum _ n).
    - intros x [a w]. strip_truncations. destruct w as [k e]. exact (tr (k; (a, e))).
    - intros x w. strip_truncations. destruct w as [k [a e]]. exact (a, tr (k; e)).
  Qed.

  Theorem caratheodory_sup (E : nat -> X -> HProp) (mE : forall n, caratheodory nu (E n))
    : caratheodory nu (sup E).
  Proof.
    pose (B := union_upto E).
    assert (inc : forall n, subset (B n) (B (S n))) by (intros n x w; exact (tr (inl w))).
    assert (mD : forall n, caratheodory nu (seq_diff B n)).
    { intros [| n]; [exact (mE 0%nat) |].
      exact (caratheodory_meet nu _ _ (caratheodory_union_upto E mE (S n))
               (caratheodory_complement_of nu _ _ (caratheodory_union_upto E mE n)
                  (fun x => (idmap, idmap)))). }
    refine (transport (caratheodory nu) _
              (caratheodory_disjoint_sup (seq_diff B) mD (disjoint_seq_diff B inc))).
    refine (_ @ path_sup_union_upto E). apply path_subset.
    - intros x w. strip_truncations. destruct w as [k e]. exact (tr (k; subset_seq_diff B k x e)).
    - intros x w. strip_truncations. destruct w as [k u]. exact (seq_diff_cover B k x u).
  Qed.

  (** * 3. Carathéodory's theorem *)

  Definition issigmaalgebra_caratheodory : @IsSigmaAlgebra X (caratheodory nu).
  Proof.
    snapply Build_IsSigmaAlgebra.
    - intro U. exact _.
    - exact (caratheodory_bot nu).
    - exact (caratheodory_complement_of nu).
    - exact caratheodory_sup.
  Defined.

  Theorem ismeasure_caratheodory : @IsMeasure X (caratheodory nu) nu.
  Proof.
    snapply Build_IsMeasure; [exact outer_bot |].
    intros E mE d.
    assert (e : nu (sup E) = esum (fun n => nu (E n))).
    { apply (antisymmetry (≤)).
      - apply outer_sigma_subadditive. intro n. exact (le_esum _ n).
      - refine (transitivity (esum_mono _ _ (fun k => outer_mono _ (sup E ⊓ E k) _)) _).
        + intros x e. exact (tr (k; e), e).
        + exact (transitivity (ennreal_le_plus_r _ _) (caratheodory_disjoint_le E mE d (sup E))). }
    rewrite e. exact (sup_exists _).2.
  Qed.

  (** Subsets of null subsets are measurable. *)
  Corollary caratheodory_complete (E F : X -> HProp) (p : subset F E) (z : nu E = 0)
    : caratheodory nu F.
  Proof.
    apply (caratheodory_null nu). apply le_zero_eq. rewrite <- z. exact (outer_mono _ _ p).
  Qed.

End CaratheodoryTheorem.

(** For the zero outer measure every subset is measurable. *)
Example caratheodory_zero `{Funext} {X : Type} (E : X -> HProp)
  : caratheodory (fun _ : X -> HProp => 0 : ennreal) E
  := fun A => (ennreal_plus_zero_l 0)^.
