(** Measures valued in [[0, ∞]]. A measure on a type with a σ-algebra
    is a function [mu] from subsets to [[0, ∞]], explicit because a
    σ-algebra carries many, which is [0] on the empty subset and
    countably additive: on a disjoint sequence of measurable subsets,
    [mu] of the union is the supremum of the partial sums of [mu], so
    under [ExcludedMiddle] it is their sum [esum]. The supremum is
    stated directly, so the class needs no excluded middle. Under
    Univalence [mu] is finitely additive, and under [ExcludedMiddle]
    too a measurable subset splits along any measurable one into the
    meet and the difference, and [mu] is monotone and subadditive. The zero function is a
    measure, and a finite measure of section 13, real-valued, is a
    measure through [of_real].

    Original; Folland, *Real Analysis*, section 1.3, for the
    statements, with FormalML's [is_measure] (ProbTheory/Measures,
    commit 8ee433dc) read for the shape.

    Contents:
    1. Measures
    2. Finite additivity
    3. Splitting, monotonicity and subadditivity
    4. Examples: zero, finite measures; restriction to a smaller σ-algebra

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice CompleteLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries.

Local Open Scope hierarchy_scope.

(** * 1. Measures *)

Class IsMeasure `{ua : Univalence} {X : Type} `{Measurable X} (mu : (X -> HProp) -> ennreal) := {
  emeasure_bot : mu ⊥ = 0 ;
  emeasure_sigma_additive : forall U : nat -> X -> HProp,
    (forall n, is_measurable (U n)) -> Disjoint U ->
    is_sup (sum_range (fun n => mu (U n))) (mu (sup U)) }.

Arguments Build_IsMeasure {ua} _ _ _ _ _.

Section Additivity.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal).

  Lemma emeasure_sigma_esum `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (U : nat -> X -> HProp)
    (mU : forall n, is_measurable (U n)) (d : Disjoint U)
    : mu (sup U) = esum (fun n => mu (U n)).
  Proof. exact (sup_seq_of_is_sup _ _ (emeasure_sigma_additive U mU d))^. Qed.

  (** * 2. Finite additivity *)

  Lemma emeasure_ext `{ua : Univalence} (U V : X -> HProp) (p : subset U V) (q : subset V U)
    : mu U = mu V.
  Proof. exact (ap mu (path_subset U V p q)). Qed.

  Theorem emeasure_join `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (U V : X -> HProp) (mU : is_measurable U)
    (mV : is_measurable V) (d : forall x, U x -> V x -> Empty)
    : mu (U ⊔ V) = mu U + mu V.
  Proof.
    pose proof (emeasure_sigma_additive (seq_two U V)
                  (measurable_seq_two U V mU mV) (disjoint_seq_two U V d)) as c.
    rewrite path_sup_seq_two in c.
    refine (sup_unique _ _ _ c (is_sup_eventually_zero _ 2 _) @ _).
    - intros [| [| n]] p; [exact (Empty_rec (not_lt_zero_r _ p))
                           | exact (Empty_rec (not_lt_zero_r _ (leq_pred' p)))
                           | exact emeasure_bot].
    - exact (ap (fun w => w + mu V) (ennreal_plus_zero_l _)).
  Qed.

  (** * 3. Splitting, monotonicity and subadditivity *)


  Lemma emeasure_split `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (T B : X -> HProp) (mT : is_measurable T) (mB : is_measurable B)
    : mu T = mu (T ⊓ B) + mu (T ⊓ complement B).
  Proof.
    refine (_ @ emeasure_join (T ⊓ B) _ (measurable_meet _ _ mT mB)
                  (measurable_meet _ _ mT (measurable_compl _ mB)) (fun x u v => snd v (snd u))).
    refine (emeasure_ext _ _ _ _).
    - intros x t. destruct (LEM (B x) _) as [b | nb]; [exact (tr (inl (t, b))) | exact (tr (inr (t, nb)))].
    - intros x w. strip_truncations. destruct w as [w | w]; exact (fst w).
  Qed.

  Lemma emeasure_diff `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu V = mu U + mu (V ⊓ complement U).
  Proof.
    refine (emeasure_split V U mV mU @ ap (fun w => w + _) _).
    apply emeasure_ext.
    - intros x [_ u]. exact u.
    - intros x u. exact (p x u, u).
  Qed.

  Theorem emeasure_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu U ≤ mu V.
  Proof.
    rewrite (emeasure_diff U V mU mV p). exact (ennreal_le_plus_r _ _).
  Qed.

  Theorem emeasure_join_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu (U ⊔ V) ≤ mu U + mu V.
  Proof.
    rewrite (emeasure_diff U (U ⊔ V) mU (measurable_join _ _ mU mV) (fun x u => tr (inl u))).
    refine (ennreal_plus_le_compat _ _ _ _ (reflexivity _) _).
    refine (emeasure_mono _ _ (measurable_diff _ _ (measurable_join _ _ mU mV) mU) mV _).
    intros x [w nu]. strip_truncations. destruct w as [u | v]; [destruct (nu u) | exact v].
  Qed.

End Additivity.

(** * 4. Examples: zero, finite measures; restriction to a smaller σ-algebra *)

(** A definition, not an instance, as [FiniteMeasure]'s
    [isfinitemeasure_zero]. *)
Definition ismeasure_zero `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  : IsMeasure (fun _ : X -> HProp => 0 : ennreal).
Proof.
  snapply Build_IsMeasure; [reflexivity |].
  intros U _ _. refine (transport (is_sup _) _ (is_sup_eventually_zero _ 0 (fun _ _ => idpath))).
  reflexivity.
Qed.

Example emeasure_zero_at {X : Type} (U : X -> HProp)
  : (fun _ : X -> HProp => 0 : ennreal) U = 0 := idpath.

(** A finite measure is a measure, its values read in [[0, ∞]]; off the
    measurable subsets, where a finite measure may be negative, the
    values are cut off at [0]. *)
Global Instance ismeasure_of_finite `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> R)
  `{!IsFiniteMeasure mu}
  : IsMeasure (fun U => of_real (mu U)).
Proof.
  snapply Build_IsMeasure.
  - exact (ap of_real measure_bot @ of_real_fin 0 (Rle_refl 0)).
  - intros U mU dU.
    exact (is_sup_of_real (fun n => mu (U n)) (fun n => measure_nonneg _ (mU n)) _
             (measure_sigma_additive U mU dU)).
Qed.

Example of_finite_at `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} (mu : (X -> HProp) -> R) (U : X -> HProp)
  : (fun U => of_real (mu U)) U = of_real (mu U) := idpath.

(** A measure on a σ-algebra is a measure on any smaller one. *)
Definition ismeasure_sub `{ua : Univalence} {X : Type} (M M' : Measurable X)
  (mu : (X -> HProp) -> ennreal)
  (h : forall U, M' U -> M U) (m : IsMeasure (X := X) (H := M) mu)
  : IsMeasure (X := X) (H := M') mu
  := Build_IsMeasure X M' mu (@emeasure_bot _ X M mu m)
       (fun U mU d => @emeasure_sigma_additive _ X M mu m U (fun n => h _ (mU n)) d).

Example ismeasure_sub_bot `{ua : Univalence} {X : Type} (M M' : Measurable X)
  (mu : (X -> HProp) -> ennreal)
  (h : forall U, M' U -> M U) (m : IsMeasure (X := X) (H := M) mu)
  : @emeasure_bot _ X M' mu (ismeasure_sub M M' mu h m) = @emeasure_bot _ X M mu m := idpath.

