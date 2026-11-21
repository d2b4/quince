(** The completion is complete, the coarsest complete refinement, and
    unique. A null set of [mu] is a measurable set of measure [0], and a
    subnull set a subset of one (Tao's Definition 1.4.31); a set agrees
    with [F] off a null set exactly when it differs from [F] by a subnull
    set, so the completed σ-algebra of [Completion] is Tao's. Every
    subset of a set of completed measure [0] is in the completion, of
    measure [0].

    A refinement of [mu] is a σ-algebra [M'] containing the measurable
    sets with a measure [nu] on it agreeing with [mu] on them; it is
    complete when every subset of a set of [M'] of [nu]-measure [0] lies
    in [M']. The completion is a complete refinement, and it lies inside
    every complete refinement [M'], where [nu] agrees with the completed
    measure: a set [E] agreeing with a measurable [F] off a null set [N]
    is the join of [F] less [N], measurable, and [E ⊓ N], a subset of
    the [nu]-null [N], so [nu E] is [mu F]. So the completion is unique:
    a complete refinement inside the completion, as the coarsest one is,
    has the completion's sets and measure.

    Original, following Tao, *An Introduction to Measure Theory* (AMS,
    2011), author's preliminary version, Definition 1.4.31 and
    Exercise 1.4.26, p. 94 (read on the rendered page 2026-11-14). Tao's
    coarsest refinement lies inside every complete refinement; the
    uniqueness here asks only that it lie inside the completion, so as
    not to quantify over all σ-algebras on [X]. Measures are on
    σ-algebras given by a predicate [M' : (X -> HProp) -> Type] rather
    than a second [Measurable X] instance, so that instance search keeps
    finding the σ-algebra of [mu].

    Contents:
    1. Null and subnull sets, and Tao's form of the completion
    2. Completeness
    3. Refinements and complete measures
    4. The completion is a complete refinement
    5. The coarsest complete refinement, and uniqueness

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Orders HPropLattice Subsets Projective.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedArith Measure
  AlmostEverywhere Completion.

Local Open Scope hierarchy_scope.

Section CompletionUnique.

  Context {X : Type} {HM : Measurable X}
    `{!@IsSigmaAlgebra X HM} (mu : (X -> HProp) -> ennreal).

  (** * 1. Null and subnull sets, and Tao's form of the completion *)

  (** Tao's Definition 1.4.31: a null set is measurable of measure [0], a
      subnull set a subset of a null set. *)
  Definition IsNull (N : X -> HProp) : Type := (is_measurable N * (mu N = 0))%type.

  Definition IsSubnull (E : X -> HProp) : Type
    := merely {N : X -> HProp & (IsNull N * subset E N)%type}.

  Example isnull_bot `{ua : Univalence} `{!IsMeasure (X := X) (H := HM) mu}
    : IsNull ⊥ := (measurable_bot, emeasure_bot).

  Example issubnull_bot `{ua : Univalence} `{!IsMeasure (X := X) (H := HM) mu}
    : IsSubnull ⊥ := tr (⊥; (isnull_bot, subset_refl ⊥)).

  (** Off a null set [N], [E] agrees with [F] exactly when their symmetric
      difference lies in [N]. *)
  Lemma agree_off_iff `{lem : ExcludedMiddle} `{ua : Univalence} (E F N : X -> HProp)
    : (forall x, ~ N x -> (E x <-> F x))
      <-> subset (fun x => Build_HProp (E x * ~ F x)%type ⊔ Build_HProp (F x * ~ E x)%type) N.
  Proof.
    split.
    - intros h x d. destruct (LEM (N x) _) as [n | n]; [exact n |].
      strip_truncations. destruct d as [[e f] | [f e]].
      + destruct (f (fst (h x n) e)).
      + destruct (e (snd (h x n) f)).
    - intros h x n. split.
      + intros e. destruct (LEM (F x) _) as [f | f]; [exact f |].
        destruct (n (h x (tr (inl (e, f))))).
      + intros f. destruct (LEM (E x) _) as [e | e]; [exact e |].
        destruct (n (h x (tr (inr (f, e))))).
  Qed.

  (** Tao's form: [E] differs from a measurable set by a subnull set. *)
  Theorem measurable_completion_iff `{lem : ExcludedMiddle} `{ua : Univalence} (E : X -> HProp)
    : measurable_completion mu E
      <-> merely {F : X -> HProp & (is_measurable F
           * IsSubnull (fun x => Build_HProp (E x * ~ F x)%type ⊔ Build_HProp (F x * ~ E x)%type))%type}.
  Proof.
    split.
    - intros m. strip_truncations. destruct m as [F [mF a]].
      refine (tr (F; (mF, tr (ae_null a; ((ae_measurable a, ae_zero a), _))))).
      exact (fst (agree_off_iff E F _) (ae_holds a)).
    - intros m. strip_truncations. destruct m as [F [mF s]]. strip_truncations.
      destruct s as [N [[mN zN] sN]].
      exact (tr (F; (mF, Build_ae mu N mN zN (snd (agree_off_iff E F N) sN)))).
  Qed.

  (** * 2. Completeness *)

  (** Every subset of a set of completed measure [0] is measurable for the
      completion, of completed measure [0]. *)
  Theorem completion_complete `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure (X := X) (H := HM) mu}
    (E N : X -> HProp) (mN : measurable_completion mu N)
    (zN : completion_measure mu N = 0) (s : subset E N)
    : (measurable_completion mu E * (completion_measure mu E = 0))%type.
  Proof.
    strip_truncations. destruct mN as [F [mF a]].
    pose proof (completion_measure_eq mu N F mF a) as eF. rewrite zN in eF.
    assert (aE : ae mu (fun x => E x <-> (⊥ : X -> HProp) x)).
    { refine (Build_ae mu (F ⊔ ae_null a) (measurable_join F _ mF (ae_measurable a)) _ _).
      - apply le_zero_eq.
        refine (transitivity (emeasure_join_le mu F _ mF (ae_measurable a)) _).
        rewrite <- eF, (ae_zero a), ennreal_plus_zero_r. exact (reflexivity _).
      - intros x n. split; [| intros []].
        intros e. apply n. destruct (LEM (ae_null a x) _) as [k | k]; [exact (tr (inr k)) |].
        exact (tr (inl (fst (ae_holds a x k) (s x e)))). }
    split.
    - exact (tr (⊥; (measurable_bot, aE))).
    - rewrite (completion_measure_eq mu E ⊥ measurable_bot aE). exact emeasure_bot.
  Qed.

  (** * 3. Refinements and complete measures *)

  (** [M'] contains the measurable sets, and [nu] agrees with [mu] on them. *)
  Definition IsRefinement (M' : (X -> HProp) -> Type) (nu : (X -> HProp) -> ennreal) : Type
    := ((forall U, @is_measurable X HM U -> M' U)
        * (forall U, @is_measurable X HM U -> nu U = mu U))%type.

  (** Every subset of a [nu]-null set of [M'] lies in [M']. *)
  Definition IsCompleteMeasure (M' : (X -> HProp) -> Type) (nu : (X -> HProp) -> ennreal) : Type
    := forall E N : X -> HProp, M' N -> nu N = 0 -> subset E N -> M' E.

  Example isrefinement_self : IsRefinement HM mu := (fun U m => m, fun U _ => idpath).

  Example iscompletemeasure_discrete
    : IsCompleteMeasure (measurable_discrete X) mu := fun _ _ _ _ _ => tt.

  Context `{HasTrChoice 0 nat}.

  (** * 4. The completion is a complete refinement *)

  Theorem completion_isrefinement `{lem : ExcludedMiddle} `{ua : Univalence}
    `{!IsMeasure (X := X) (H := HM) mu}
    : IsRefinement (measurable_completion mu) (completion_measure mu).
  Proof.
    split.
    - exact (completion_of_measurable mu).
    - exact (completion_measure_measurable mu).
  Qed.

  Theorem completion_iscomplete `{lem : ExcludedMiddle} `{ua : Univalence}
    `{!IsMeasure (X := X) (H := HM) mu}
    : IsCompleteMeasure (measurable_completion mu) (completion_measure mu).
  Proof. intros E N mN zN s. exact (fst (completion_complete E N mN zN s)). Qed.

  (** * 5. The coarsest complete refinement, and uniqueness *)

  (** A set of the completion splits as a measurable set and a subset of a
      null set. *)
  Lemma completion_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (E F : X -> HProp) (a : ae mu (fun x => E x <-> F x))
    : E = inner_rep mu E F a ⊔ (E ⊓ ae_null a).
  Proof.
    apply path_subset.
    - intros x e. destruct (LEM (ae_null a x) _) as [n | n].
      + exact (tr (inr (e, n))).
      + exact (tr (inl (fst (ae_holds a x n) e, n))).
    - intros x u. strip_truncations. destruct u as [u | [e _]].
      + exact (inner_rep_subset mu E F a x u).
      + exact e.
  Qed.

  (** Tao's Exercise 1.4.26: the completion lies inside every complete
      refinement, whose measure is the completed one there. *)
  Theorem completion_coarsest `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure (X := X) (H := HM) mu}
    (M' : (X -> HProp) -> Type) `{!@IsSigmaAlgebra X M'}
    (nu : (X -> HProp) -> ennreal) `{!IsMeasure (X := X) (H := M') nu}
    (r : IsRefinement M' nu) (c : IsCompleteMeasure M' nu)
    (E : X -> HProp) (mE : measurable_completion mu E)
    : (M' E * (nu E = completion_measure mu E))%type.
  Proof.
    pose proof (@measurable_hprop X M' _ E : IsHProp (M' E)).
    strip_truncations. destruct mE as [F [mF a]].
    pose (N := ae_null a). pose proof (ae_measurable a : @is_measurable X HM N) as mN.
    pose proof (ae_zero a : mu N = 0) as zN.
    pose proof (measurable_inner_rep mu E F mF a) as mI.
    assert (zN' : nu N = 0) by exact (snd r N mN @ zN).
    assert (mEN : M' (E ⊓ N)) by exact (c _ N (fst r N mN) zN' (subset_meet_r E N)).
    assert (zEN : nu (E ⊓ N) = 0).
    { apply le_zero_eq. rewrite <- zN'.
      exact (@emeasure_mono X M' _ nu _ _ _ _ _ mEN (fst r N mN) (subset_meet_r E N)). }
    rewrite (completion_measure_eq mu E F mF a).
    rewrite (completion_split E F a).
    split.
    - exact (@measurable_join X M' _ _ _ _ (fst r _ mI) mEN).
    - rewrite (emeasure_join (X := X) (H := M') nu _ _ (fst r _ mI) mEN).
      + rewrite zEN, ennreal_plus_zero_r, (snd r _ mI).
        exact (emeasure_diff_null mu F N mF mN zN).
      + intros x [_ n] [_ k]. exact (n k).
  Qed.

  (** The completion is unique: a complete refinement inside the completion
      is the completion, in its sets and its measure. *)
  Theorem completion_unique `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure (X := X) (H := HM) mu}
    (M' : (X -> HProp) -> Type) `{!@IsSigmaAlgebra X M'}
    (nu : (X -> HProp) -> ennreal) `{!IsMeasure (X := X) (H := M') nu}
    (r : IsRefinement M' nu) (c : IsCompleteMeasure M' nu)
    (sub : forall E, M' E -> measurable_completion mu E)
    : forall E, (M' E <-> measurable_completion mu E)
                * (M' E -> nu E = completion_measure mu E).
  Proof.
    intros E. split.
    - exact (sub E, fun m => fst (completion_coarsest M' nu r c E m)).
    - intros m. exact (snd (completion_coarsest M' nu r c E (sub E m))).
  Qed.

End CompletionUnique.
