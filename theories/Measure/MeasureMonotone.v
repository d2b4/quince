(** Monotonicity of finite measures and the inclusion-exclusion law for
    two subsets. Under Univalence and [ExcludedMiddle], a measurable
    subset [V] splits along any measurable [U] into [V ⊓ U] and the
    difference [V ⊓ complement U], so [mu V] is the sum of their
    measures; from it, [mu] is monotone, the measure of a difference is
    the difference of the measures, [mu (U ⊔ V) + mu (U ⊓ V)] is
    [mu U + mu V], and [mu] is subadditive on binary unions.

    Original; Folland, *Real Analysis*, theorem 1.8 (a) to (c), for the
    statements.

    Contents:
    1. Splitting along a measurable subset
    2. Monotonicity and differences
    3. Unions and intersections

    Layer: Measure.
    Dependencies: SigmaAlgebra, FiniteMeasure; Reals Axioms, Ring;
    Hierarchy Operations, Notations, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure.

Local Open Scope hierarchy_scope.

Section Monotone.

  Context {X : Type} `{IsSigmaAlgebra X} (mu : (X -> HProp) -> R) `{!IsFiniteMeasure mu}
    `{Univalence} `{ExcludedMiddle}.

  (** * 1. Splitting along a measurable subset *)

  Lemma measure_split (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu V = mu (V ⊓ U) + mu (V ⊓ complement U).
  Proof.
    refine (measure_ext mu V _ _ _ @ measure_join mu _ _ (measurable_meet _ _ mV mU)
              (measurable_diff _ _ mV mU) _).
    - intros x v. destruct (LEM (U x) _) as [u|nu].
      + exact (tr (inl (v, u))).
      + exact (tr (inr (v, nu))).
    - intros x w. strip_truncations. destruct w as [[v _]|[v _]]; exact v.
    - intros x [_ u] [_ nu]. exact (nu u).
  Qed.

  (** * 2. Monotonicity and differences *)

  Lemma measure_diff (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu V = mu U + mu (V ⊓ complement U).
  Proof.
    refine (measure_split U V mU mV @ ap (fun w => w + _) _).
    apply (measure_ext mu).
    - intros x [_ u]. exact u.
    - intros x u. exact (p x u, u).
  Qed.

  Lemma measure_diff_sub (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu (V ⊓ complement U) = mu V - mu U.
  Proof. rewrite (measure_diff U V mU mV p). ring_paths. Qed.

  Theorem measure_mono (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (p : subset U V)
    : mu U ≤ mu V.
  Proof.
    rewrite (measure_diff U V mU mV p).
    exact (Rle_plus_nonneg _ _ (measure_nonneg _ (measurable_diff _ _ mV mU))).
  Qed.

  Corollary measure_le_top (U : X -> HProp) (mU : is_measurable U) : mu U ≤ mu ⊤.
  Proof. exact (measure_mono U ⊤ mU measurable_top (fun _ _ => tt)). Qed.

  (** * 3. Unions and intersections *)

  Theorem measure_join_meet (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu (U ⊔ V) + mu (U ⊓ V) = mu U + mu V.
  Proof.
    assert (j : mu (U ⊔ V) = mu U + mu (V ⊓ complement U)).
    { refine (measure_ext mu _ _ _ _ @ measure_join mu U _ mU (measurable_diff _ _ mV mU) _).
      - intros x w. strip_truncations. destruct w as [u|v].
        + exact (tr (inl u)).
        + destruct (LEM (U x) _) as [u|nu].
          * exact (tr (inl u)).
          * exact (tr (inr (v, nu))).
      - intros x w. strip_truncations. destruct w as [u|[v _]].
        + exact (tr (inl u)).
        + exact (tr (inr v)).
      - intros x u [_ nu]. exact (nu u). }
    assert (m : mu (U ⊓ V) = mu (V ⊓ U)).
    { apply (measure_ext mu); intros x [a b]; exact (b, a). }
    rewrite j, m, (measure_split U V mU mV). ring_paths.
  Qed.

  Corollary measure_join_le (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : mu (U ⊔ V) ≤ mu U + mu V.
  Proof.
    rewrite <- (measure_join_meet U V mU mV).
    exact (Rle_plus_nonneg _ _ (measure_nonneg _ (measurable_meet _ _ mU mV))).
  Qed.

End Monotone.
