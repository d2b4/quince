(** Product densities on [R]ⁿ: [vec_density f n y = Π_{i<n} fᵢ(yᵢ)],
    measurable when each [fᵢ] is ([measurable_vec_density]), and when
    the [fᵢ] are densities its integral over a box [Π [aᵢ, bᵢ]] is the
    product of the integrals of the [fᵢ] over the sides
    ([with_density_vec_box]). The step from [n] to [n + 1] goes through
    the product measure that defines [λⁿ⁺¹] and Tonelli's theorem, the
    integrand splitting as a function of the first [n] coordinates times
    one of the last.

    A product over [Fin n] of measurable maps on a fixed space is
    measurable ([measurable_prod_fin_real]), so [vec_density f n] is
    measurable without an induction through [vec_init]; such an
    induction fixes the universes of the σ-algebra on [Fin n -> R] apart
    from those [lebesgue_vec] needs (docs/process/pitfalls.md,
    Universes).

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Theorem 1.12, (1.31), p. 24, the factored joint density
    of independent random variables.

    Contents:
    1. Product densities
    2. Boxes
    3. Examples

    Layer: Statistics.
    Dependencies: Probability Density, DensityMeasure, ProbabilityMeasure,
    LebesgueExpectation; Measure BoxContinuous, LinearChange, LebesgueVec,
    VecSigma, Tonelli, ProductMeasure, ProductSigmaFinite, ProductSigma,
    WithDensity, IndicatorReal, IntegralAdditive, Integral,
    ChangeOfVariables, LebesgueBorel, MeasurableConst, MeasurableExtended,
    MeasurableReal, ExtendedArith, ExtendedSeries, ExtendedReal, Measure,
    MeasurableMap, Borel, SigmaAlgebra; Topology CompactInterval,
    CompactBox; LinearAlgebra PermSum; Reals Axioms, Derived, Ring,
    Inequalities; Hierarchy Fin, Operations, Notations, Projective; HoTT
    Basics, Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasurableConst
  MeasurableExtended ExtendedReal ExtendedSeries ExtendedArith Measure Integral IntegralAdditive
  IndicatorReal WithDensity ChangeOfVariables LebesgueBorel VecSigma LebesgueVec LinearChange
  BoxContinuous ProductSigma ProductMeasure ProductSigmaFinite Tonelli.
From Quince.Probability Require Import ProbabilityMeasure Density DensityMeasure
  LebesgueExpectation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Product densities *)

(** The product density [y ↦ Π_{i<n} f_i(y_i)]. *)
Definition vec_density (f : nat -> R -> R) (n : nat) (y : Fin n -> R) : R
  := prod_fin n (fun i => f (fin_to_nat i) (y i)).

Example vec_density_snoc (f : nat -> R -> R) (n : nat) (y : Fin n -> R) (t : R)
  : vec_density f n.+1 (vec_snoc (y, t)) = vec_density f n y * f n t := idpath.

Section ProductDensity.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma measurable_prod_fin_real {X : Type} `{IsSigmaAlgebra X}
    (n : nat) (h : Fin n -> X -> R) (mh : forall l, IsMeasurableMap (h l))
    : IsMeasurableMap (fun x => prod_fin n (fun l => h l x)).
  Proof.
    induction n as [|n IH].
    - exact (measurable_const_map 1).
    - pose proof (IH (fun l => h (inl l)) (fun l => mh (inl l))). pose proof (mh (inr tt)).
      exact (measurable_real_mult (fun x => prod_fin n (fun l => h (inl l) x)) (h (inr tt))).
  Qed.

  Lemma measurable_vec_density (f : nat -> R -> R) (hf : forall k, IsMeasurableMap (f k))
    (n : nat) : IsMeasurableMap (vec_density f n).
  Proof.
    apply (measurable_prod_fin_real n (fun i y => f (fin_to_nat i) (y i))). intros i.
    pose proof (measurable_vec_coord n i). pose proof (hf (fin_to_nat i)).
    exact (measurable_compose (fun y : Fin n -> R => y i) (f (fin_to_nat i))).
  Qed.

  (** * 2. Boxes *)

  Lemma with_density_vec_box (dd : nat -> Density) (hd : forall k, IsMeasurableMap (dens (dd k)))
    (n : nat) (a b : Fin n -> R)
    : with_density (lebesgue_vec n) (vec_density (fun k => dens (dd k)) n) (vec_box a b)
      = of_real (prod_fin n (fun i => dprob (dd (fin_to_nat i)) (closed_interval (a i) (b i)))).
  Proof.
    pose (f := fun k => dens (dd k)).
    assert (nf : forall m y, 0 ≤ vec_density f m y)
      by (intros m y; apply prod_fin_nonneg; intros i; apply dens_nonneg).
    change (with_density (lebesgue_vec n) (vec_density f n) (vec_box a b)
            = of_real (prod_fin n (fun i => dprob (dd (fin_to_nat i)) (closed_interval (a i) (b i))))).
    induction n as [| n IH].
    2:{ pose (I := closed_interval (a (inr tt)) (b (inr tt))).
      pose (q := dprob (dd n) I).
      assert (q0 : 0 ≤ q).
      { pose proof (hd n). pose proof (isprobabilitymeasure_dprob (dd n)).
        exact (probability_nonneg (dprob (dd n)) I (borel_closed_interval _ _)). }
      pose proof (measurable_vec_density f hd n.+1).
      pose proof (measurable_density_term (vec_density f n.+1) (vec_box a b) (measurable_vec_box _ a b)).
      rewrite with_density_at.
      pose proof (ismeasure_lebesgue_vec n).
      pose proof (ismeasure_prod_measure_sf (lebesgue_vec n) lebesgue exhaustion_lebesgue).
      pose proof (measurable_vec_snoc n).
      refine (lintegral_pushforward (H1 := measurable_prod) vec_snoc
                (prod_measure (lebesgue_vec n) lebesgue) _ @ _).
      pose (c := fun y => vec_density f n y * rind (vec_box (vec_init a) (vec_init b)) y).
      pose (k := fun t => f n t * rind I t).
      assert (c0 : forall y, 0 ≤ c y) by (intros y; exact (Rmult_le_pos _ _ (nf n y) (rind_nonneg _ _))).
      rewrite (lintegral_ext _ _ (fun p => of_real (c (fst p) * k (snd p)))).
      2:{ intros [y t]. apply ap. cbn [fst snd]. rewrite rind_box_snoc.
          change (vec_density f n.+1 (vec_snoc (y, t))) with (vec_density f n y * f n t).
          unfold c, k, I, f. ring_paths. }
      pose proof (hd n).
      pose proof (measurable_rind I (borel_closed_interval (a (inr tt)) (b (inr tt)))).
      pose proof (measurable_real_mult (f n) (rind I)).
      pose proof (measurable_vec_density f hd n).
      pose proof (measurable_rind (vec_box (vec_init a) (vec_init b)) (measurable_vec_box _ _ _)).
      pose proof (measurable_real_mult (vec_density f n) (rind (vec_box (vec_init a) (vec_init b)))).
      pose proof (@measurable_fst (Fin n -> R) R _ _ _ _).
      pose proof (@measurable_snd (Fin n -> R) R _ _ _ _).
      pose proof (measurable_compose (@fst (Fin n -> R) R) c).
      pose proof (measurable_compose (@snd (Fin n -> R) R) k).
      pose proof (measurable_real_mult (c o fst) (k o snd)).
      pose proof (measurable_of_real (fun p : (Fin n -> R) * R => c (fst p) * k (snd p))).
      refine ((tonelli_l (lebesgue_vec n) lebesgue exhaustion_lebesgue _)^ @ _).
      assert (inner : forall y, lintegral lebesgue (fun t => of_real (c (fst (y, t)) * k (snd (y, t))))
                              = of_real q * of_real (c y)).
      { intros y. cbn [fst snd].
        rewrite (lintegral_ext _ _ (fun t => of_real (c y) * of_real (k t))).
        2:{ intros t. exact (of_real_mult_nonneg _ _ (c0 y))^. }
        pose proof (measurable_of_real k) as mk.
        rewrite (lintegral_scale_of_real _ _ (c0 y)); [| exact mk].
        unfold k. rewrite <- with_density_at.
        change (with_density lebesgue (f n) I) with (dmeasure (dd n) I).
        rewrite <- (pmeasure_dprob (dd n)).
        rewrite (of_real_mult_nonneg _ _ (c0 y)), (of_real_mult_nonneg _ _ q0). apply ap. apply Rmult_comm. }
      refine (lintegral_ext _ _ _ inner @ _).
      pose proof (measurable_of_real c) as mc.
      rewrite (lintegral_scale_of_real _ _ q0); [| exact mc].
      rewrite <- with_density_at, IH, (of_real_mult_nonneg _ _ q0). apply ap. apply Rmult_comm. }
    rewrite with_density_at.
    rewrite (lintegral_ext _ _ (fun x => of_real (rind (vec_box a b) x)) (fun x => ap of_real (Rmult_1_l _))).
    rewrite (lintegral_rind _ _ (measurable_vec_box 0 a b)).
    rewrite (lebesgue_vec_box 0 a b (fun i => Empty_rec i)). reflexivity.
  Qed.

End ProductDensity.

(** * 3. Examples *)

Example vec_density_one (f : nat -> R -> R) (y : Fin 1 -> R)
  : vec_density f 1 y = 1 * f 0%nat (y (inr tt)) := idpath.

Example vec_density_zero (f : nat -> R -> R) (y : Fin 0 -> R) : vec_density f 0 y = 1 := idpath.
