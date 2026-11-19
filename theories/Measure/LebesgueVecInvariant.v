(** Lebesgue measure on [R]ⁿ is invariant under translations and under
    permutations of the coordinates. On [R] this is Measure/
    IntegralTranslate's [lebesgue_translate] and, for the reflection
    [x ↦ -x], [lebesgue_reflect] below. On [R]ⁿ the preimage of a box
    under [x ↦ x - v] is the box with both ends moved by [v], and under
    [x ↦ x ∘ e] it is the box with both ends permuted by [e⁻¹]; either
    has the same side lengths, by [prod_fin_equiv] for the permutation.
    So the image of [lebesgue_vec n] gives every box its volume, and is
    [lebesgue_vec n] on the measurable sets by Measure/VecBoxUnique's
    [measure_vec_unique]. The map's measurability is read through
    VecSigma's [measurable_vec_map_change], so that the image is a
    measure at the instance of [lebesgue_vec n] and the two sides of
    each invariance sit at one universe instance. The integrals follow
    by Measure/ChangeOfVariables and Measure/MeasureAgree.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Exercises 1.2.20, p. 41, and 1.3.15, p. 66, of the preliminary
    version, for translations, and Exercises 1.2.21, p. 41, and 1.3.16,
    p. 66, at a permutation matrix or [x ↦ -x] ([|det T| = 1]), for the
    statements; here on Borel sets, by preimages, and for real as well
    as unsigned integrals.

    Contents:
    1. Reflection on [R]
    2. Translations
    3. Permutations of the coordinates

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableExtended Integral Integrable ChangeOfVariables MeasureAgree LebesgueBorel
  LebesgueTranslate IntegralTranslate VecSigma LebesgueVec VecBoxUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** The vector [x - v]; the preimage of [E] under it is the translate
    [E + v], as for Measure/LebesgueTranslate's [translate]. *)
Definition vec_shift {n : nat} (v x : Fin n -> R) : Fin n -> R := fun i => x i - v i.

Example vec_shift_at {n : nat} (v x : Fin n -> R) (i : Fin n) : vec_shift v x i = x i - v i
  := idpath.

Section LebesgueVecInvariant.

  Context `{HasTrChoice 0 nat}.

  (** * 1. Reflection on [R] *)

  Corollary lebesgue_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : R -> HProp) : lebesgue (fun x => A (- x)) = lebesgue A.
  Proof.
    refine (ap lebesgue _ @ lebesgue_outer_reflect A). apply path_subset; intros x w.
    - refine (tr (- x; (w, _))). cring_paths.
    - strip_truncations. destruct w as [a [h p]].
      assert (q : - x = a) by (rewrite p; cring_paths).
      exact (transport (fun y => A y) q^ h).
  Qed.

  (** * 2. Translations *)

  Global Instance measurable_vec_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (v : Fin n -> R)
    : IsMeasurableMap (@vec_shift n v).
  Proof.
    apply measurable_into_vec. intros i. pose proof (measurable_vec_coord n i).
    exact (measurable_compose (fun x : Fin n -> R => x i) (fun t => t - v i)).
  Qed.

  Lemma vec_shift_box `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (v a b : Fin n -> R)
    : preimage (vec_shift v) (vec_box a b) = vec_box (fun i => a i + v i) (fun i => b i + v i).
  Proof.
    apply path_subset; intros x w i; destruct (w i) as [l u]; unfold vec_shift in *; cbn in l, u |- *;
      split; linarith.
  Qed.

End LebesgueVecInvariant.

(** Outside a section, with [Univalence], [ExcludedMiddle] and
    [HasTrChoice 0 nat] as its own arguments, as is
    [lebesgue_vec_permute], in the form Measure/LinearElementary's
    induction over the factors uses. *)
Theorem lebesgue_vec_translate `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (n : nat)
  (v : Fin n -> R) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (vec_shift v) E) = lebesgue_vec n E.
Proof.
  refine (measure_vec_unique n (epushforward (vec_shift v) (lebesgue_vec n))
            (IsMeasure0 := ismeasure_epushforward (vec_shift v) (lebesgue_vec n)
               (IsMeasure0 := ismeasure_lebesgue_vec n)
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_shift n v)))
            _ E mE).
  intros a b hab. unfold epushforward. rewrite vec_shift_box.
  assert (hab' : forall i, a i + v i ≤ b i + v i) by (intros i; pose proof (hab i); linarith).
  rewrite (lebesgue_vec_box n _ _ hab'), (lebesgue_vec_box n _ _ hab).
  apply ap, ap, path_forall. intros i. cring_paths.
Qed.

Section TranslateIntegral.

  Context `{HasTrChoice 0 nat}.

  Theorem lintegral_lebesgue_vec_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (v : Fin n -> R)
    (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
    : lintegral (lebesgue_vec n) (fun x => f (vec_shift v x)) = lintegral (lebesgue_vec n) f.
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    refine ((lintegral_pushforward (vec_shift v) (lebesgue_vec n) f
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_shift n v)))^
            @ _).
    exact (lintegral_agree _ _ (lebesgue_vec_translate n v) f).
  Qed.

  Theorem integral_lebesgue_vec_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (v : Fin n -> R)
    (f : (Fin n -> R) -> R) `{!IsMeasurableMap f}
    : integral (lebesgue_vec n) (fun x => f (vec_shift v x)) = integral (lebesgue_vec n) f.
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    refine ((integral_pushforward (vec_shift v) (lebesgue_vec n) f
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_shift n v)))^
            @ _).
    exact (integral_agree _ _ (lebesgue_vec_translate n v) f).
  Qed.

End TranslateIntegral.

(** * 3. Permutations of the coordinates *)

Section Permute.

  Context `{HasTrChoice 0 nat}.

  Global Instance measurable_vec_permute `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (e : Fin n <~> Fin n)
    : IsMeasurableMap (fun x : Fin n -> R => fun i => x (e i)).
  Proof. apply measurable_into_vec. intros i. exact (measurable_vec_coord n (e i)). Qed.

  Lemma vec_permute_box `{ua : Univalence} (n : nat) (e : Fin n <~> Fin n) (a b : Fin n -> R)
    : preimage (fun x : Fin n -> R => fun i => x (e i)) (vec_box a b)
      = vec_box (fun j => a (e^-1 j)) (fun j => b (e^-1 j)).
  Proof.
    apply path_subset; intros x w.
    - intros j. pose proof (w (e^-1 j)) as h. cbn in h. rewrite (eisretr e j) in h. exact h.
    - intros i. pose proof (w (e i)) as h. cbn in h. rewrite (eissect e i) in h. exact h.
  Qed.

End Permute.

Theorem lebesgue_vec_permute `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat} (n : nat)
  (e : Fin n <~> Fin n) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : lebesgue_vec n (preimage (fun x : Fin n -> R => fun i => x (e i)) E) = lebesgue_vec n E.
Proof.
  refine (measure_vec_unique n (epushforward (fun x : Fin n -> R => fun i => x (e i))
                                  (lebesgue_vec n))
            (IsMeasure0 := ismeasure_epushforward (fun x : Fin n -> R => fun i => x (e i))
               (lebesgue_vec n) (IsMeasure0 := ismeasure_lebesgue_vec n)
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_permute n e)))
            _ E mE).
  intros a b hab. unfold epushforward. rewrite vec_permute_box.
  rewrite (lebesgue_vec_box n _ _ (fun j => hab (e^-1 j))), (lebesgue_vec_box n _ _ hab).
  apply ap. exact (prod_fin_equiv n e^-1 (fun i => b i - a i)).
Qed.

Section PermuteIntegral.

  Context `{HasTrChoice 0 nat}.

  Theorem lintegral_lebesgue_vec_permute `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (e : Fin n <~> Fin n)
    (f : (Fin n -> R) -> ennreal) `{!IsMeasurableMap f}
    : lintegral (lebesgue_vec n) (fun x => f (fun i => x (e i))) = lintegral (lebesgue_vec n) f.
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    refine ((lintegral_pushforward (fun x : Fin n -> R => fun i => x (e i)) (lebesgue_vec n) f
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_permute n e)))^
            @ _).
    exact (lintegral_agree _ _ (lebesgue_vec_permute n e) f).
  Qed.

  Theorem integral_lebesgue_vec_permute `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (e : Fin n <~> Fin n)
    (f : (Fin n -> R) -> R) `{!IsMeasurableMap f}
    : integral (lebesgue_vec n) (fun x => f (fun i => x (e i))) = integral (lebesgue_vec n) f.
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    refine ((integral_pushforward (fun x : Fin n -> R => fun i => x (e i)) (lebesgue_vec n) f
               (IsMeasurableMap0 := measurable_vec_map_change _ _ _ (measurable_vec_permute n e)))^
            @ _).
    exact (integral_agree _ _ (lebesgue_vec_permute n e) f).
  Qed.

End PermuteIntegral.
