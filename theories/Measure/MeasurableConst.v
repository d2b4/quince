(** Constant maps measurable for any σ-algebra on their source, and
    finite sums [Σ_{l : Fin n} hₗ] of measurable real maps measurable.
    Each lemma stands outside a section, so that it has its own
    universes: a constant into [R] for a generated σ-algebra on the
    source takes [measurable_const_map], since [measurable_real_const]'s
    Borel universes clash with those of a map into sequences
    (Probability/DoobProcess, DoobMartingale). Examples: the sum of no
    maps, and of two constants.

    Original.

    Contents:
    1. Constants into any σ-algebra, and finite sums
    2. Examples

    Layer: Measure.
    Dependencies: MeasurableReal, Borel, MeasurableMap, SigmaAlgebra;
    Reals Axioms, Derived, Ring; Hierarchy Operations, Notations,
    Orders, HPropLattice, Subsets, Fin; Combinatorics ListSum; HoTT
    Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Fin.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Ring.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Constants into any σ-algebra, and finite sums *)

(** A constant map is measurable for any σ-algebra on its source. *)
Lemma measurable_const_map `{Univalence} `{ExcludedMiddle} {X Y : Type} `{IsSigmaAlgebra X}
  `{Measurable Y} (c : Y)
  : IsMeasurableMap (fun _ : X => c).
Proof.
  intros V _. destruct (LEM (V c) _) as [h|h].
  - exact (measurable_ext ⊤ _ (fun _ _ => h) (fun _ _ => tt) measurable_top).
  - exact (measurable_ext ⊥ _ (fun _ w => Empty_rec w) (fun _ w => h w) measurable_bot).
Qed.

(** A finite sum of measurable real maps is measurable, by induction on
    the number of terms over one source. *)
Lemma measurable_sum_fin_real `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (n : nat) (h : Fin n -> X -> R) (mh : forall l, IsMeasurableMap (h l))
  : IsMeasurableMap (fun x => sum_fin n (fun l => h l x)).
Proof.
  induction n as [|n IH].
  - exact (measurable_const_map 0).
  - pose proof (IH (fun l => h (inl l)) (fun l => mh (inl l))). pose proof (mh (inr tt)).
    exact (measurable_real_plus (fun x => sum_fin n (fun l => h (inl l) x)) (h (inr tt))).
Qed.

(** * 2. Examples *)

Example sum_fin_real_zero `{Univalence} `{ExcludedMiddle} {X : Type} (h : Fin 0 -> X -> R)
  (x : X)
  : sum_fin 0 (fun l => h l x) = 0
  := idpath.

Example measurable_sum_fin_const `{Univalence} `{ExcludedMiddle} {X : Type}
  `{IsSigmaAlgebra X} (c : R)
  : IsMeasurableMap (fun x : X => sum_fin 2 (fun _ => c))
  := measurable_sum_fin_real 2 (fun _ _ => c) (fun _ => measurable_const_map c).
