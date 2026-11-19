(** The completion of a measure. A set [E] is measurable for the
    completion of a measure [mu] when it agrees with a measurable set
    [F] off a null set, a measurable set of measure [0]:
    [ae mu (fun x => E x <-> F x)]. Under Univalence, [ExcludedMiddle]
    and countable choice (the kernel's [HasTrChoice 0 nat], to pick the
    [F] of each term of a sequence) these sets form a σ-algebra
    containing the measurable ones.

    The completed measure of any subset [E] is its inner measure, the
    supremum of [mu A] over the measurable [A ⊆ E]. When [E] agrees with
    [F] off a null set, the inner measure is [mu F]: [F] less the null
    set lies inside [E] and has the measure of [F], and every measurable
    [A ⊆ E] lies inside [F] joined with the null set. So the inner
    measure extends [mu] and is countably additive on the completed
    σ-algebra, through measurable sets inside the terms, which are
    disjoint when the terms are. [CompletionUnique] shows that the
    completion is complete, the coarsest complete refinement and unique,
    and that its sets are those differing from a measurable set by a
    subnull set.

    Original, following Tao, *An Introduction to Measure Theory* (AMS,
    2011), author's preliminary version, Exercise 1.4.26, p. 94 (read on
    the rendered page 2026-11-14): the refinement of the exercise, with
    the σ-algebra given by agreement off a null set.

    Contents:
    1. The completed σ-algebra
    2. The inner measure, and its value on completed sets
    3. The completed measure

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Subsets
  Projective.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedArith
  ExtendedSup ExtendedSupSet Measure AlmostEverywhere AELimit.

Local Open Scope hierarchy_scope.

Section Completion.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal).

  (** * 1. The completed σ-algebra *)

  (** [E] agrees with a measurable set off a null set. *)
  Definition measurable_completion : Measurable X
    := fun E => merely {F : X -> HProp & (is_measurable F * ae mu (fun x => E x <-> F x))%type}.

  Definition completion_of_measurable `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (E : X -> HProp) (mE : is_measurable E)
    : measurable_completion E
    := tr (E; (mE, ae_of_all mu _ (fun x => (idmap, idmap)))).

  Example measurable_completion_bot `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : measurable_completion ⊥
    := completion_of_measurable ⊥ measurable_bot.

  (** A set agreeing with a measurable set off a null set contains a measurable
      set agreeing with it off the same null set. *)
  Definition inner_rep `{ua : Univalence} (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : X -> HProp
    := F ⊓ complement (ae_null a).

  Example inner_rep_at `{ua : Univalence} (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : inner_rep E F a = F ⊓ complement (ae_null a) := idpath.

  Lemma measurable_inner_rep `{lem : ExcludedMiddle} `{ua : Univalence}
      (E F : X -> HProp) (mF : is_measurable F)
    (a : ae mu (fun x => E x <-> F x))
    : is_measurable (inner_rep E F a).
  Proof. exact (measurable_diff F _ mF (ae_measurable a)). Qed.

  Lemma inner_rep_subset `{ua : Univalence} (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : subset (inner_rep E F a) E.
  Proof. intros x [f n]. exact (snd (ae_holds a x n) f). Qed.

  Definition inner_rep_ae `{ua : Univalence} (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : ae mu (fun x => E x <-> inner_rep E F a x).
  Proof.
    refine (Build_ae mu (ae_null a) (ae_measurable a) (ae_zero a) _).
    intros x n. split.
    - intros e. exact (fst (ae_holds a x n) e, n).
    - exact (inner_rep_subset E F a x).
  Defined. (* data: its null set is read back by ae_null *)

  Example inner_rep_ae_null `{ua : Univalence} (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : ae_null (inner_rep_ae E F a) = ae_null a := idpath.

  Lemma measurable_completion_sup `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{HasTrChoice 0 nat} (U : nat -> X -> HProp)
    (mU : forall n, measurable_completion (U n))
    : measurable_completion (sup U).
  Proof.
    refine (Trunc_rec (fun C : forall n, {F : X -> HProp
                          & (is_measurable F * ae mu (fun x => U n x <-> F x))%type} => _)
              (hasochoice _ (fun n => _) mU)).
    refine (tr (sup (fun n => (C n).1); (measurable_sup _ (fun n => fst (C n).2), _))).
    refine (ae_mono mu _ _ _ (ae_countable mu _ (fun n => snd (C n).2))).
    intros x h. split.
    - intros u. strip_truncations. destruct u as [n u]. exact (tr (n; fst (h n) u)).
    - intros f. strip_truncations. destruct f as [n f]. exact (tr (n; snd (h n) f)).
  Qed.

  Lemma issigmaalgebra_completion `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{HasTrChoice 0 nat}
    : @IsSigmaAlgebra X measurable_completion.
  Proof.
    snapply Build_IsSigmaAlgebra.
    - intros E. exact _.
    - exact measurable_completion_bot.
    - intros U V mU c. strip_truncations. destruct mU as [F [mF a]].
      refine (tr (complement F; (measurable_compl F mF, ae_mono mu _ _ _ a))).
      intros x h. split.
      + intros v f. exact (fst (c x) v (snd h f)).
      + intros nf. exact (snd (c x) (fun u => nf (fst h u))).
    - exact measurable_completion_sup.
  Qed.

  (** * 2. The inner measure, and its value on completed sets *)

  (** The inner measure of any subset: the supremum of [mu A] over the
      measurable [A] inside it. *)
  Definition completion_measure `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X -> HProp) : ennreal
    := sup_set (fun t => merely {A : X -> HProp & (is_measurable A * subset A E * (mu A = t))%type}).

  Example completion_measure_at `{lem : ExcludedMiddle} `{ua : Univalence} (E : X -> HProp)
    : completion_measure E
      = sup_set (fun t => merely {A : X -> HProp & (is_measurable A * subset A E * (mu A = t))%type})
    := idpath.

  (** A measurable set [F] has the measure of [F] less a null set. *)
  Lemma emeasure_diff_null `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (F N : X -> HProp) (mF : is_measurable F) (mN : is_measurable N)
    (zN : mu N = 0)
    : mu (F ⊓ complement N) = mu F.
  Proof.
    rewrite (emeasure_split mu F N mF mN).
    assert (z : mu (F ⊓ N) = 0).
    { apply le_zero_eq. rewrite <- zN.
      exact (emeasure_mono mu _ _ (measurable_meet F N mF mN) mN (subset_meet_r F N)). }
    rewrite z. exact (ennreal_plus_zero_l _)^.
  Qed.

  (** The inner measure of a set agreeing with [F] off a null set is [mu F]. *)
  Theorem completion_measure_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (E F : X -> HProp) (mF : is_measurable F)
    (a : ae mu (fun x => E x <-> F x))
    : completion_measure E = mu F.
  Proof.
    pose (N := ae_null a). pose proof (ae_measurable a : is_measurable N) as mN.
    pose proof (ae_zero a : mu N = 0) as zN.
    apply (antisymmetry (≤)).
    - apply sup_set_le. intros t h. strip_truncations. destruct h as [A [[mA sA] p]].
      destruct p.
      refine (transitivity (emeasure_mono mu A (F ⊔ N) mA (measurable_join F N mF mN) _) _).
      + intros x u. destruct (LEM (N x) _) as [n | n]; [exact (tr (inr n)) |].
        exact (tr (inl (fst (ae_holds a x n) (sA x u)))).
      + refine (transitivity (emeasure_join_le mu F N mF mN) _).
        rewrite zN, ennreal_plus_zero_r. exact (reflexivity _).
    - rewrite <- (emeasure_diff_null F N mF mN zN).
      apply le_sup_set. refine (tr (F ⊓ complement N; ((_, _), idpath))).
      + exact (measurable_diff F N mF mN).
      + exact (inner_rep_subset E F a).
  Qed.

  (** On measurable sets the inner measure is [mu]. *)
  Corollary completion_measure_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (E : X -> HProp) (mE : is_measurable E)
    : completion_measure E = mu E.
  Proof. exact (completion_measure_eq E E mE (ae_of_all mu _ (fun x => (idmap, idmap)))). Qed.

  (** * 3. The completed measure *)

  Context `{HasTrChoice 0 nat}.

  Lemma completion_measure_bot `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} : completion_measure ⊥ = 0.
  Proof. rewrite (completion_measure_measurable ⊥ measurable_bot). exact emeasure_bot. Qed.

  Lemma completion_sigma_additive `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (U : nat -> X -> HProp)
    (mU : forall n, measurable_completion (U n)) (d : Disjoint U)
    : is_sup (sum_range (fun n => completion_measure (U n))) (completion_measure (sup U)).
  Proof.
    refine (Trunc_rec (fun C : forall n, {F : X -> HProp
                          & (is_measurable F * ae mu (fun x => U n x <-> F x))%type} => _)
              (hasochoice _ (fun n => _) mU)).
    pose (A := fun n => inner_rep (U n) (C n).1 (snd (C n).2)).
    pose (mA := fun n => measurable_inner_rep (U n) (C n).1 (fst (C n).2) (snd (C n).2)).
    pose (aA := fun n => inner_rep_ae (U n) (C n).1 (snd (C n).2)).
    assert (dA : Disjoint A).
    { intros m n x am an.
      exact (d m n x (inner_rep_subset _ _ _ x am) (inner_rep_subset _ _ _ x an)). }
    assert (aS : ae mu (fun x => sup U x <-> sup A x)).
    { refine (ae_mono mu _ _ _ (ae_countable mu _ aA)).
      intros x h. split.
      - intros u. strip_truncations. destruct u as [n u]. exact (tr (n; fst (h n) u)).
      - intros f. strip_truncations. destruct f as [n f]. exact (tr (n; snd (h n) f)). }
    rewrite (completion_measure_eq (sup U) (sup A) (measurable_sup A mA) aS).
    rewrite (path_forall _ _ (fun n => completion_measure_eq (U n) (A n) (mA n) (aA n))).
    exact (emeasure_sigma_additive A mA dA).
  Qed.

  (** The completion is a measure on the completed σ-algebra. *)
  Theorem ismeasure_completion `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
    : IsMeasure (X := X) (H := measurable_completion) completion_measure.
  Proof.
    snapply Build_IsMeasure.
    - exact completion_measure_bot.
    - exact completion_sigma_additive.
  Qed.

End Completion.
