(** Outer measures and Carathéodory measurability. An outer measure on a
    type is a function [nu] from all its subsets to [[0, ∞]], explicit
    as a measure is, which is [0] on the empty subset, monotone, and
    countably subadditive: [nu] of a union is at most every bound of the
    partial sums of the [nu] of its terms, a form that needs no [esum]
    and so no excluded middle. Under Univalence it is finitely
    subadditive.

    A subset [E] is Carathéodory measurable when it splits every subset
    [A] additively: [nu A = nu (A ⊓ E) + nu (A ⊓ complement E)]. Under
    [ExcludedMiddle] the inequality [≤] always holds, so the reverse is
    enough; subsets of outer measure [0] are measurable, as are
    complements and binary unions and meets of measurable subsets.
    [CaratheodoryMeasure] closes them under countable unions.

    Original; Folland, *Real Analysis*, section 1.4 (the definition of
    an outer measure and the first half of theorem 1.11), for the
    statements, with FormalML's [is_outer_measure_alt] and
    [μ_measurable] (ProbTheory/Measures, commit 8ee433dc) read for the
    shape.

    Contents:
    1. Outer measures
    2. Finite subadditivity
    3. Carathéodory measurability
    4. Complements, unions and meets

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice
  CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSup ExtendedSeries.

Local Open Scope hierarchy_scope.

(** * 1. Outer measures *)

Class IsOuterMeasure `{ua : Univalence} {X : Type} (nu : (X -> HProp) -> ennreal) := {
  outer_bot : nu ⊥ = 0 ;
  outer_mono : forall A B : X -> HProp, subset A B -> nu A ≤ nu B ;
  outer_sigma_subadditive : forall (U : nat -> X -> HProp) (t : ennreal),
    (forall n, sum_range (fun k => nu (U k)) n ≤ t) -> nu (sup U) ≤ t }.

Global Instance isoutermeasure_zero `{ua : Univalence} {X : Type}
  : IsOuterMeasure (fun _ : X -> HProp => 0 : ennreal).
Proof.
  snapply Build_IsOuterMeasure.
  - reflexivity.
  - intros. exact (reflexivity _).
  - intros U t _. exact (zero_le t).
Qed.

Example outer_zero_at {X : Type} (A : X -> HProp)
  : (fun _ : X -> HProp => 0 : ennreal) A = 0 := idpath.

Section Outer.

  Context {X : Type} (nu : (X -> HProp) -> ennreal).

  (** * 2. Finite subadditivity *)

  Theorem outer_join_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (A B : X -> HProp) : nu (A ⊔ B) ≤ nu A + nu B.
  Proof.
    assert (z : forall k, (2 <= k)%nat -> nu (seq_two A B k) = 0).
    { intros [| [| k]] p; [destruct (not_lt_zero_r _ p) | destruct (not_lt_zero_r _ (leq_pred' p))
                          | exact outer_bot]. }
    rewrite <- path_sup_seq_two. apply outer_sigma_subadditive. intro n.
    refine (transitivity (fst (is_sup_eventually_zero _ 2 z) n) _). cbn.
    exact (transport (fun w => w + nu B ≤ _) (ennreal_plus_zero_l _)^ (reflexivity _)).
  Qed.

  Corollary outer_le_join `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (A B C : X -> HProp) (p : subset A (B ⊔ C))
    : nu A ≤ nu B + nu C.
  Proof. exact (transitivity (outer_mono _ _ p) (outer_join_le B C)). Qed.

  (** * 3. Carathéodory measurability *)

  Definition caratheodory `{ua : Univalence} `{Funext} : Measurable X
    := fun E => forall A : X -> HProp, nu A = nu (A ⊓ E) + nu (A ⊓ complement E).

  Example caratheodory_at `{ua : Univalence} `{Funext} (E : X -> HProp)
    : caratheodory E = forall A : X -> HProp, nu A = nu (A ⊓ E) + nu (A ⊓ complement E)
    := idpath.


  Lemma outer_split_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (A E : X -> HProp) : nu A ≤ nu (A ⊓ E) + nu (A ⊓ complement E).
  Proof.
    apply outer_le_join. intros x a. destruct (LEM (E x) _) as [e | ne].
    - exact (tr (inl (a, e))).
    - exact (tr (inr (a, ne))).
  Qed.

  (** The reverse inequality is enough. *)
  Lemma caratheodory_of_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (E : X -> HProp)
    (h : forall A, nu (A ⊓ E) + nu (A ⊓ complement E) ≤ nu A)
    : caratheodory E.
  Proof. intro A. exact (antisymmetry (≤) _ _ (outer_split_le A E) (h A)). Qed.

  Theorem caratheodory_null `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (E : X -> HProp) (z : nu E = 0) : caratheodory E.
  Proof.
    apply caratheodory_of_ge. intro A.
    assert (e : nu (A ⊓ E) = 0).
    { apply le_zero_eq. rewrite <- z. apply outer_mono. intros x [_ u]. exact u. }
    rewrite e, ennreal_plus_zero_l. apply outer_mono. intros x [a _]. exact a.
  Qed.

  Corollary caratheodory_bot `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    : caratheodory ⊥.
  Proof. exact (caratheodory_null ⊥ outer_bot). Qed.

  (** * 4. Complements, unions and meets *)

  Lemma outer_ext `{ua : Univalence} (U V : X -> HProp) (p : subset U V) (q : subset V U)
    : nu U = nu V.
  Proof. exact (ap nu (path_subset U V p q)). Qed.

  Theorem caratheodory_complement_of `{lem : ExcludedMiddle} `{ua : Univalence}
    (E V : X -> HProp) (mE : caratheodory E)
    (hV : forall x, V x <-> ~ E x)
    : caratheodory V.
  Proof.
    intro A. refine (mE A @ ennreal_plus_comm _ _ @ ap011 plus _ _).
    - apply outer_ext; intros x [a w]; [exact (a, snd (hV x) w) | exact (a, fst (hV x) w)].
    - apply outer_ext.
      + intros x [a e]. exact (a, fun v => fst (hV x) v e).
      + intros x [a nv]. refine (a, _). destruct (LEM (E x) _) as [e | ne]; [exact e |].
        destruct (nv (snd (hV x) ne)).
  Qed.

  Theorem caratheodory_join `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (E F : X -> HProp) (mE : caratheodory E) (mF : caratheodory F)
    : caratheodory (E ⊔ F).
  Proof.
    apply caratheodory_of_ge. intro A.
    rewrite (mE A), (mF (A ⊓ complement E)), ennreal_plus_assoc.
    refine (ennreal_plus_le_compat _ _ _ _ _ _).
    - apply outer_le_join. intros x [a w]. destruct (LEM (E x) _) as [e | ne].
      + exact (tr (inl (a, e))).
      + strip_truncations. destruct w as [e | f]; [destruct (ne e) | exact (tr (inr ((a, ne), f)))].
    - refine (transport (fun w => w ≤ _) (outer_ext _ _ _ _)^ (reflexivity _)).
      + intros x [a nw]. exact ((a, fun e => nw (tr (inl e))), fun f => nw (tr (inr f))).
      + intros x [[a ne] nf]. refine (a, fun w => _). strip_truncations.
        destruct w as [e | f]; [exact (ne e) | exact (nf f)].
  Qed.

  Corollary caratheodory_meet `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsOuterMeasure0 : !IsOuterMeasure nu}
    (E F : X -> HProp) (mE : caratheodory E) (mF : caratheodory F)
    : caratheodory (E ⊓ F).
  Proof.
    pose (cE := caratheodory_complement_of E (complement E) mE (fun x => (idmap, idmap))).
    pose (cF := caratheodory_complement_of F (complement F) mF (fun x => (idmap, idmap))).
    refine (caratheodory_complement_of _ _ (caratheodory_join _ _ cE cF) (fun x => (_, _))).
    - intros [e f] w. strip_truncations. destruct w as [ne | nf]; [exact (ne e) | exact (nf f)].
    - intro nw. destruct (LEM (E x) _) as [e | ne]; [| destruct (nw (tr (inl ne)))].
      destruct (LEM (F x) _) as [f | nf]; [exact (e, f) | destruct (nw (tr (inr nf)))].
  Qed.

End Outer.

