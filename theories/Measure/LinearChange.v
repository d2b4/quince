(** Toward the linear change of variables on [R]ⁿ: the pieces that hold
    without an induction on the dimension. A matrix acts measurably on
    [Fin n -> R], each coordinate a sum of scaled coordinates;
    measurability of a set of vectors, or of a map between vector
    spaces, read at one universe instance of the resized σ-algebra gives
    it at another ([measurable_vec_change], [measurable_vec_map_change]);
    the measure of a set in [R]ⁿ⁺¹ is the integral over the last
    coordinate of the measures of its sections (Cavalieri's principle,
    [lebesgue_vec_sections]); and the integral of a non-negative
    function on [R] scales by [|c⁻¹|] under [x ↦ c x].

    The change of variables itself, [λⁿ(A⁻¹ E) = |det A|⁻¹ λⁿ(E)], is
    Measure/LinearUpper for an upper triangular [A] and Measure/
    LinearElementary for an invertible one.

    Original; Tao, *An Introduction to Measure Theory* (2011),
    Exercises 1.2.21 and 1.3.16, for the statements toward which these
    lemmas build.

    Contents:
    1. Measurability on [Fin n -> R]
    2. Real arithmetic
    3. Dilations of the integral on [R]
    4. Sections

    Layer: Measure.
    Dependencies: LebesgueVecInvariant, IteratedVec, LebesgueVec,
    VecSigma, IntegralDilate, Tonelli, ProductSigmaUnique,
    ProductSigmaFinite, ProductMeasure, ProductSigma, SequenceSigma,
    SigmaFinite, LebesgueBorel, ChangeOfVariables, IntegralScaling,
    Integral, MeasurableReal, MeasurableExtended, ExtendedSeries, ExtendedReal, Measure,
    Borel, MeasurableMap, SigmaGenerated, SigmaAlgebra; Topology
    CompactBox; LinearAlgebra PermSum; Algebra FreeModule, Matrix,
    MatrixRing; Combinatorics ListSum; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, AbsTriangle; Hierarchy Fin, Operations,
    Notations, Subsets, Projective; HoTT Basics, Types, ExcludedMiddle;
    Stdlib Setoid, Morphisms, Ring, Field (for [field_paths]).

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel ExtendedReal
  ExtendedSeries Measure MeasurableExtended MeasurableReal Integral IntegralScaling ChangeOfVariables LebesgueBorel
  ProductSigma SequenceSigma ProductMeasure ProductSigmaFinite ProductSigmaUnique SigmaFinite
  Tonelli IntegralDilate VecSigma LebesgueVec IteratedVec LebesgueVecInvariant.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** The vector [x] with its last coordinate multiplied by [c]. *)
Definition vec_scale_last {n : nat} (c : R) (x : Fin n.+1 -> R) : Fin n.+1 -> R
  := fun i => match i with inl j => x (inl j) | inr _ => c * x (inr tt) end.

Example vec_scale_last_last {n : nat} (c : R) (x : Fin n.+1 -> R)
  : vec_scale_last c x (inr tt) = c * x (inr tt) := idpath.

(** The lemmas below take [Univalence] and [ExcludedMiddle] as their own
    arguments, not from a section [Context]: a section variable fixes
    the universes of [LEM] for every lemma of the section, and the
    measurability of a map into [Fin n -> R] then no longer composes
    with [vec_snoc]. *)

(** * 1. Measurability on [Fin n -> R] *)

(** Measurability on [Fin n -> R] read at another universe instance: the
    resized σ-algebra contains the cylinders, so it contains every set
    they generate. *)
Lemma measurable_vec_change `{Univalence} `{ExcludedMiddle} (n : nat)
  (E : (Fin n -> R) -> HProp) (h : measurable_vec n E)
  : measurable_vec n E.
Proof.
  pose proof (fst (measurable_vec_iff n E) h) as g.
  refine (generated_least _ _ E g). intros V [i [U [mU p]]]. destruct p.
  exact (measurable_vec_coord n i U mU).
Qed.

(** A measurable map between vector spaces read at other universe
    instances of the two σ-algebras. [measurable_into_vec] gives a map
    whose source sits above its target; through this lemma a pushforward
    of [lebesgue_vec n] is a measure at the instance of [lebesgue_vec n]
    itself, and the invariance theorems built on it hold with both sides
    at one instance. *)
Lemma measurable_vec_map_change `{Univalence} `{ExcludedMiddle} (m n : nat)
  (f : (Fin m -> R) -> (Fin n -> R)) (h : IsMeasurableMap f)
  : IsMeasurableMap f.
Proof.
  intros E mE. exact (measurable_vec_change _ _ (h E (measurable_vec_change _ _ mE))).
Qed.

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
    the number of terms over one source. Probability/FiniteLebesgue has
    the same lemma in a higher layer. *)
Lemma measurable_sum_fin_real `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
  (n : nat) (h : Fin n -> X -> R) (mh : forall l, IsMeasurableMap (h l))
  : IsMeasurableMap (fun x => sum_fin n (fun l => h l x)).
Proof.
  induction n as [|n IH].
  - exact (measurable_const_map 0).
  - pose proof (IH (fun l => h (inl l)) (fun l => mh (inl l))). pose proof (mh (inr tt)).
    exact (measurable_real_plus (fun x => sum_fin n (fun l => h (inl l) x)) (h (inr tt))).
Qed.

(** A linear form [x ↦ Σ aₗ xₗ] is measurable, a sum of coordinates
    scaled. An induction on [n] through [vec_unsnoc] and the product
    σ-algebra also proves it, but fixes the universe of the Borel sets
    the map takes preimages of to that of [R], and [lebesgue_vec] can
    then not be pushed forward along the map inside a statement whose
    universes are its own. *)
Lemma measurable_linear_form `{Univalence} `{ExcludedMiddle} (n : nat) (a : Fin n -> R)
  : IsMeasurableMap (fun x : Fin n -> R => sum_fin n (fun l => a l * x l)).
Proof.
  apply (measurable_sum_fin_real n (fun l x => a l * x l)). intros l.
  pose proof (measurable_vec_coord n l). pose proof (measurable_scale (a l)).
  exact (measurable_compose (fun x : Fin n -> R => x l) (fun t => a l * t)).
Qed.

Global Instance measurable_matrix_apply `{Univalence} `{ExcludedMiddle} (n : nat)
  (A : matrix (R := R) n n)
  : IsMeasurableMap (fun x : Fin n -> R => matrix_apply A x).
Proof. apply measurable_into_vec. intros i. exact (measurable_linear_form n (A i)). Qed.

Global Instance measurable_snoc_at `{Univalence} `{ExcludedMiddle} (n : nat) (c : R)
  : IsMeasurableMap (fun z : Fin n -> R => vec_snoc (z, c)).
Proof.
  apply measurable_into_vec. intros [i|[]].
  - exact (measurable_vec_coord n i).
  - exact (measurable_const_map c).
Qed.

Global Instance measurable_vec_scale_last `{Univalence} `{ExcludedMiddle} (n : nat) (c : R)
  : IsMeasurableMap (@vec_scale_last n c).
Proof.
  apply measurable_into_vec. intros [i|[]].
  - exact (measurable_vec_coord n.+1 (inl i)).
  - pose proof (measurable_vec_coord n.+1 (inr tt)). pose proof (measurable_scale c).
    change (IsMeasurableMap ((fun t => c * t) o (fun x : Fin n.+1 -> R => x (inr tt)))).
    exact _.
Qed.

(** * 2. Real arithmetic *)

Lemma Rmult_neq_0 (a b : R) (ha : a <> 0) (hb : b <> 0) : a * b <> 0.
Proof.
  intro e. apply ha. refine (_ @ ap (fun t => t * / b) e @ _); field_paths;
    exact (neq_not_Req _ _ hb).
Qed.

Lemma prod_fin_neq_0 (n : nat) (f : Fin n -> R) (h : forall i, f i <> 0) : prod_fin n f <> 0.
Proof.
  induction n as [|n IH].
  - exact R1_neq_R0.
  - exact (Rmult_neq_0 _ _ (IH (fun i => f (inl i)) (fun i => h (inl i))) (h (inr tt))).
Qed.

Lemma Rabs_inv_mult (a b : R) (ha : a <> 0) (hb : b <> 0)
  : Rabs (/ (a * b)) = Rabs (/ a) * Rabs (/ b).
Proof.
  refine (ap Rabs (_ : / (a * b) = / a * / b) @ Rabs_mult _ _).
  field_paths. exact (Logic.conj (neq_not_Req _ _ hb) (neq_not_Req _ _ ha)).
Qed.

(** * 3. Dilations of the integral on [R] *)

Lemma lintegral_scale_of_real `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (r : R) (hr : 0 ≤ r)
  (f : X -> ennreal) `{!IsMeasurableMap f}
  : lintegral mu (fun x => of_real r * f x) = of_real r * lintegral mu f.
Proof. rewrite (of_real_fin r hr). exact (lintegral_scale mu (r; hr) f). Qed.

(** [∫ g(c x) dx = |c⁻¹| ∫ g] for [g ≥ 0] and [c ≠ 0]; Measure/
    IntegralDilate's [integral_dilate] is the form for integrable [g]. *)
Lemma lintegral_dilate `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (c : R)
  (hc : c <> 0) (g : R -> ennreal) `{!IsMeasurableMap g}
  : lintegral lebesgue (fun x => g (c * x)) = of_real (Rabs (/ c)) * lintegral lebesgue g.
Proof.
  refine ((lintegral_pushforward (fun x => c * x) lebesgue g)^ @ _).
  rewrite (epushforward_dilate c hc).
  refine (lintegral_measure_scale lebesgue (Rabs (/ c); Rabs_pos _) g @ _).
  rewrite (of_real_fin _ (Rabs_pos _)). reflexivity.
Qed.

(** * 4. Sections *)

(** The integral over [λⁿ⁺¹] with the first [n] coordinates integrated
    first; Measure/IteratedVec's [lintegral_lebesgue_vec_S] integrates
    the last one first. *)
Theorem lintegral_lebesgue_vec_S_r `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
  (n : nat) (h : (Fin n.+1 -> R) -> ennreal) `{!IsMeasurableMap h}
  : lintegral (lebesgue_vec n.+1) h
    = lintegral lebesgue (fun t => lintegral (lebesgue_vec n) (fun y => h (vec_snoc (y, t)))).
Proof.
  pose proof (ismeasure_lebesgue_vec n).
  pose proof (ismeasure_prod_measure_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue).
  refine (lintegral_pushforward (H1 := measurable_prod) vec_snoc
            (prod_measure (lebesgue_vec n) lebesgue) h @ _).
  pose proof (measurable_compose vec_snoc h).
  exact (tonelli_r (lebesgue_vec n) (exhaustion_lebesgue_vec n) lebesgue exhaustion_lebesgue
           (fun p => h (vec_snoc p)))^.
Qed.

(** Cavalieri's principle: the measure of a set in [R]ⁿ⁺¹ is the integral
    over the last coordinate of the measures of its sections. *)
Theorem lebesgue_vec_sections `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} (n : nat)
  (S : (Fin n.+1 -> R) -> HProp) (mS : is_measurable S)
  : lebesgue_vec n.+1 S
    = lintegral lebesgue (fun t => lebesgue_vec n (fun y => S (vec_snoc (y, t)))).
Proof.
  pose proof (ismeasure_lebesgue_vec n).
  pose proof (measurable_vec_snoc n) as ms.
  exact (iterated_indicator_sf (lebesgue_vec n) (exhaustion_lebesgue_vec n) lebesgue
           exhaustion_lebesgue (preimage vec_snoc S) (ms S mS))^.
Qed.
