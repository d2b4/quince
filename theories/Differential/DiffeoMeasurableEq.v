(** The change of variables on measurable sets for a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]):
    [λ(V ⊓ preimage h E) = ∫ 1_E |det Dg|] for measurable [E ⊆ U]
    ([lebesgue_vec_diffeo]). Both sides are measures in [E]: the image
    measure [E ↦ λ(V ⊓ preimage h E)] ([image_measure]) and
    Measure/WithDensity's measure of density [1_U |det Dg|]
    ([det_measure]). They agree on open sets by
    Differential/DiffeoOpenEq's [lebesgue_vec_diffeo_open]
    ([image_measure_open]), and open sets generate the measurable sets
    (Measure/VecOpenSigma). The open sets
    [K_k = U ⊓ {|det Dg| < k} ⊓ ball 0 k] ([exhaust]) increase to [U] and
    have finite measure, being bounded with a bounded density; on each,
    Measure/SigmaFiniteUnique's [restrict_unique] makes the measures
    agree, and continuity from below passes to [E ⊆ U].
    Examples: [image_measure] and [det_density] unfolded.

    Original, following the change of variables of Sjamaar, *Manifolds
    and Differential Forms*, revised 2017 edition, Theorem B.9 (p. 151),
    stated there for integrable functions.

    Contents:
    1. The two measures
    2. An exhaustion of finite measure
    3. Equality on measurable sets
    4. Examples

    Layer: Differential.
    Dependencies: C1Diffeo, DiffeoMeasurable, DetMeasurable,
    DiffeoOpenEq; Measure SigmaAlgebra, MeasurableMap, Borel, Measure, MeasureLimits,
    ExtendedReal, ExtendedSeries, ExtendedArith, ExtendedSup,
    MeasurableReal, IndicatorReal, SimpleIntegral, Integral,
    IteratedIntegral, IntegralScaling, LinearChange, WithDensity,
    SigmaFinite, SigmaFiniteUnique, VecSigma, VecGrid, VecOpenSigma,
    LebesgueVec; Topology Metric, SupMetric, CompactBox,
    EuclideanCompact; Analysis OpenVec, OpenSubsets; LinearAlgebra
    Determinant; Algebra FreeModule, Matrix; Combinatorics FiniteTypes;
    Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, MinMax, Dist,
    Archimedean; Hierarchy Fin, Operations, Notations, Orders, Subsets,
    HPropLattice, Projective; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders Subsets HPropLattice
  Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Metric SupMetric CompactBox EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasureLimits ExtendedReal
  ExtendedSeries ExtendedArith ExtendedSup MeasurableReal IndicatorReal SimpleIntegral Integral
  IteratedIntegral IntegralScaling LinearChange WithDensity SigmaFinite SigmaFiniteUnique
  VecSigma VecGrid VecOpenSigma LebesgueVec.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DetMeasurable DiffeoOpenEq.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section MeasurableEq.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
    (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 1. The two measures *)

  (** [E ↦ λ(g(E))], with [g(E)] written [V ⊓ preimage h E]. *)
  Definition image_measure (E : fvec (R := R) n -> HProp) : ennreal
    := lebesgue_vec n (V ⊓ preimage h E).

  Global Instance ismeasure_image_measure : IsMeasure image_measure.
  Proof.
    snapply Build_IsMeasure.
    - unfold image_measure.
      assert (p : V ⊓ preimage h ⊥ = ⊥).
      { apply path_subset; intros x w; [exact (snd w) | destruct w]. }
      rewrite p. exact emeasure_bot.
    - intros E mE dE. unfold image_measure.
      assert (p : V ⊓ preimage h (sup E) = sup (fun k => V ⊓ preimage h (E k))).
      { apply path_subset; intros x w.
        - destruct w as [v s]. refine (Trunc_functor (-1) _ s). intros [k e]. exact (k; (v, e)).
        - strip_truncations. destruct w as [k [v e]]. exact (v, tr (k; e)). }
      rewrite p.
      refine (emeasure_sigma_additive _
                (fun k => measurable_vec_change n _
                   (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_change n _ (mE k))))
                _).
      intros i j x a b. exact (dE i j (h x) (snd a) (snd b)).
  Qed.

  (** The density [1_U |det Dg|]. *)
  Definition det_density (x : fvec (R := R) n) : R := rind U x * Rabs (det (Dg x)).

  Lemma det_density_nonneg (x : fvec (R := R) n) : 0 ≤ det_density x.
  Proof. exact (Rmult_le_pos _ _ (rind_nonneg U x) (Rabs_pos _)). Qed.

  #[local] Instance measurable_det_density : IsMeasurableMap det_density
    := fun B mB => measurable_vec_change n _
                     (measurable_det_real_on U V g h Dg Dh U diffeo_open_dom (fun x u => u) B mB).

  Definition det_measure : (fvec (R := R) n -> HProp) -> ennreal
    := with_density (lebesgue_vec n) det_density.

  Global Instance ismeasure_det_measure : IsMeasure det_measure
    := ismeasure_with_density (lebesgue_vec n) det_density.

  Lemma det_density_ind (E : fvec (R := R) n -> HProp) (x : fvec (R := R) n)
    : of_real (det_density x * rind E x) = indicator (E ⊓ U) x * of_real (Rabs (det (Dg x))).
  Proof.
    rewrite <- of_real_rind, (of_real_mult_nonneg _ _ (rind_nonneg _ x)).
    apply ap. unfold det_density. rewrite <- rind_meet. ring_paths.
  Qed.

  Lemma image_measure_meet_dom (E : fvec (R := R) n -> HProp)
    : image_measure (E ⊓ U) = image_measure E.
  Proof.
    unfold image_measure. apply ap. apply path_subset; intros y w.
    - exact (fst w, fst (snd w)).
    - exact (fst w, (snd w, diffeo_maps_from y (fst w))).
  Qed.

  (** The two measures agree on open sets. *)
  Lemma image_measure_open (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : image_measure W = det_measure W.
  Proof.
    rewrite <- image_measure_meet_dom. unfold image_measure.
    rewrite (lebesgue_vec_diffeo_open U V g h Dg Dh (W ⊓ U)
               (isopenvec_meet W U oW diffeo_open_dom) (fun x w => snd w)).
    unfold det_measure, with_density. apply ap. apply path_forall; intros x.
    exact (det_density_ind W x)^.
  Qed.

  (** * 2. An exhaustion of finite measure *)

  Definition exhaust (k : nat) : fvec (R := R) n -> HProp
    := (U ⊓ level_lt (fun x => Rabs (det (Dg x))) (INR k))
       ⊓ ball sup_dist (fun _ : Fin n => 0) (INR k).

  Lemma isopenvec_exhaust (k : nat) : IsOpenVec (exhaust k).
  Proof.
    apply isopenvec_meet.
    - exact (isopenvec_det_lt U V g h Dg Dh U diffeo_open_dom (fun x u => u) (INR k)).
    - apply (snd (isopenvec_iff_open _)). exact (open_sup_ball n _ (INR k)).
  Qed.

  Lemma exhaust_mono (k : nat) : subset (exhaust k) (exhaust k.+1).
  Proof.
    pose proof (INR_lt k k.+1 (Nat.Core.leq_refl _)) as l.
    intros x [[u l1] l2]. change (Rabs (det (Dg x)) < INR k) in l1.
    change (sup_dist (fun _ : Fin n => 0) x < INR k) in l2.
    refine ((u, _), _).
    - change (Rabs (det (Dg x)) < INR k.+1). linarith.
    - change (sup_dist (fun _ : Fin n => 0) x < INR k.+1). linarith.
  Qed.

  Lemma exhaust_cover (x : fvec (R := R) n) (u : U x) : merely {k : nat & exhaust k x}.
  Proof.
    refine (Trunc_functor (-1) _ (archimedes (Rmax (Rabs (det (Dg x)))
                                                (sup_dist (fun _ : Fin n => 0) x)))).
    intros [k l]. exists k. refine ((u, _), _).
    - exact (Rle_lt_trans _ _ _ (Rmax_l _ _) l).
    - exact (Rle_lt_trans _ _ _ (Rmax_r _ _) l).
  Qed.

  Lemma exhaust_box (k : nat) (x : fvec (R := R) n) (w : exhaust k x)
    : vec_box (fun _ => - INR k) (fun _ => INR k) x.
  Proof.
    intros i. pose proof (coord_le_sup_dist (fun _ : Fin n => 0) x i) as c.
    pose proof (snd w) as l. change (sup_dist (fun _ : Fin n => 0) x < INR k) in l.
    pose proof (Rle_lt_trans _ _ _ c l) as d. unfold Rdist in d.
    rewrite Rabs_minus_sym in d.
    pose proof (Rle_abs (x i - 0)) as a1. pose proof (Rle_abs (- (x i - 0))) as a2.
    rewrite Rabs_Ropp in a2. split; linarith.
  Qed.

  Lemma exhaust_finite (k : nat) : image_measure (exhaust k) <> infty.
  Proof.
    rewrite (image_measure_open _ (isopenvec_exhaust k)).
    pose proof (INR_nonneg k) as pk.
    assert (b : det_measure (exhaust k)
                ≤ of_real (INR k) * lebesgue_vec n (vec_box (fun _ => - INR k) (fun _ => INR k))).
    { unfold det_measure, with_density.
      rewrite <- (lintegral_indicator_one (lebesgue_vec n) _ (measurable_vec_box n _ _)).
      rewrite <- (lintegral_scale_of_real (lebesgue_vec n) _ pk).
      2: apply measurable_indicator; exact (measurable_vec_box n _ _).
      apply lintegral_mono; intros x.
      rewrite <- of_real_rind, (of_real_mult_nonneg _ _ pk). apply of_real_le.
      unfold det_density.
      destruct (LEM (exhaust k x) _) as [w | nw].
      - rewrite (rind_in _ x w), (rind_in _ x (exhaust_box k x w)), (rind_in U x (fst (fst w))).
        pose proof (snd (fst w)) as l. change (Rabs (det (Dg x)) < INR k) in l. linarith.
      - rewrite (rind_out _ x nw).
        pose proof (Rmult_le_pos _ _ pk (rind_nonneg (vec_box (fun _ => - INR k) (fun _ => INR k)) x)).
        linarith. }
    refine (finite_le _ _ b _).
    assert (ab : forall i : Fin n, - INR k ≤ INR k) by (intros i; linarith).
    rewrite (lebesgue_vec_box n _ _ ab), (of_real_mult_nonneg _ _ pk). exact (of_real_ne_infty _).
  Qed.

End MeasurableEq.

(** * 3. Equality on measurable sets *)

(** [λ(g(E)) = ∫_E |det Dg|] for measurable [E ⊆ U]. The proof applies
    [restrict_unique] to the two measures first, passes [mE] to it
    through [measurable_vec_change], and composes the remaining steps as
    one path: a separate lemma or [assert] stating
    [image_measure V h (E ⊓ K) = det_measure U Dg (E ⊓ K)] fixes the
    measures' universes apart from those of their [IsMeasure]
    instances. *)
Theorem lebesgue_vec_diffeo `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
  (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
  (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}
  (E : fvec (R := R) n -> HProp) (mE : is_measurable E) (hE : subset E U)
  : lebesgue_vec n (V ⊓ preimage h E)
    = lintegral (lebesgue_vec n) (fun x => indicator E x * of_real (Rabs (det (Dg x)))).
Proof.
  pose proof (restrict_unique IsOpenVec (fun W oW => measurable_vec_isopen W oW)
                (image_measure V h) (det_measure U Dg) (image_measure_open U V g h Dg Dh)) as RU.
  pose (K := exhaust U Dg).
  assert (agree : forall k, image_measure V h (E ⊓ K k) = det_measure U Dg (E ⊓ K k)).
  { intros k.
    exact (RU (K k) (isopenvec_exhaust U V g h Dg Dh k) (exhaust_finite U V g h Dg Dh k)
             E (generated_isopenvec n E (measurable_vec_change n E mE))
             (measurable_vec_change n E mE)). }
  assert (p : E = sup (fun k => E ⊓ K k)).
  { apply path_subset; intros x w.
    - refine (Trunc_functor (-1) _ (exhaust_cover U Dg x (hE x w))). intros [k e].
      exact (k; (w, e)).
    - strip_truncations. exact (fst w.2). }
  assert (mk : forall k, is_measurable (E ⊓ K k)).
  { intros k. exact (measurable_meet _ _ mE
                       (measurable_vec_isopen _ (isopenvec_exhaust U V g h Dg Dh k))). }
  assert (inc : forall k : nat, subset (E ⊓ K k) (E ⊓ K (S k))).
  { intros k x w. exact (fst w, exhaust_mono U Dg k x (snd w)). }
  pose proof (ismeasure_image_measure U V g h Dg Dh).
  pose proof (ismeasure_det_measure U V g h Dg Dh).
  refine (_ @ ap sup_seq (path_forall _ _ agree) @ _).
  - refine (ap (image_measure V h) p @ _).
    exact (sup_seq_of_is_sup _ _ (emeasure_continuous_below (image_measure V h) _ mk inc))^.
  - refine (sup_seq_of_is_sup _ _
              (emeasure_continuous_below (IsMeasure0 := ismeasure_det_measure U V g h Dg Dh)
                 (det_measure U Dg) _ (fun k => measurable_vec_change n _ (mk k)) inc)
              @ (ap (det_measure U Dg) p)^ @ _).
    unfold det_measure, with_density. apply ap. apply path_forall; intros x.
    rewrite det_density_ind.
    assert (r : E ⊓ U = E).
    { apply path_subset; intros y w; [exact (fst w) | exact (w, hE y w)]. }
    rewrite r. reflexivity.
Qed.

(** * 4. Examples *)

Example image_measure_at `{Univalence} `{ExcludedMiddle} {n : nat}
  (V E : fvec (R := R) n -> HProp) (h : fvec (R := R) n -> fvec n)
  : image_measure V h E = lebesgue_vec n (V ⊓ preimage h E) := idpath.

Example det_density_at `{Univalence} `{ExcludedMiddle} {n : nat}
  (U : fvec (R := R) n -> HProp) (Dg : fvec (R := R) n -> matrix (R := R) n n)
  (x : fvec (R := R) n)
  : det_density U Dg x = rind U x * Rabs (det (Dg x)) := idpath.
