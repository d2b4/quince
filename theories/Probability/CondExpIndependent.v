(** The conditional expectation of an independent event, and of finite
    sums of independent indicators weighted by known bounded factors. For
    [B] independent of every set of a sub-σ-algebra [G], the conditional
    expectation of its indicator given [G] is the constant [P(B)]: both
    have integral [P(A) P(B)] over each [A] in [G]. A bounded
    [G]-measurable factor [g] comes out ([Measure/CondExpTower]), so
    [E(g 1_B | G) = P(B) g]; summing over [Fin m],
    [E(Σⱼ gⱼ 1_{Bⱼ} | G) = Σⱼ P(Bⱼ) gⱼ]. This replaces the freezing
    lemma on a product space when the independent variable takes
    finitely many values.

    Original; Williams, *Probability with Martingales*, section 9.7
    (properties (g) and (k) of conditional expectation), for the
    statements.

    Contents:
    1. Sums of classes in [L²]
    2. An independent event
    3. Finite sums

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Lattice Orders HPropLattice Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms Order Abs.
From Quince.Combinatorics Require Import FiniteTypes ListSum.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere FiniteMeasure Integrable IndicatorReal IntegralScaling IntegralLinear
  LpIntegrable LpSpace
  L2Inner L2Hilbert L2Sub CondExpL2 CondExpSets CondExpTower.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Independence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Independent.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation mu := (pmeasure P).

  (** Stated once, so that instance search does not take [sG] for the σ-algebra of [X]. *)
  #[local] Instance ismeasure_mu `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      : IsMeasure mu := ismeasure_pmeasure (X := X) P.

  Local Notation hfin := (fun U => of_real_ne_infty (P U)).
  Local Notation E := (cond_exp mu G sG sub).
  Local Notation class f l := (lp_class mu 2 (Build_LpFun mu 2 f l)).

  (** * 1. Sums of classes in [L²] *)

  (** The class does not depend on the proof of membership. *)
  Lemma lp_class_irr `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : X -> R) (l l' : IsLp mu 2 f) : class f l = class f l'.
  Proof.
    exact (lp_class_eq mu 2 (Build_LpFun mu 2 f l) (Build_LpFun mu 2 f l') (ae_of_all mu _ (fun x => idpath))).
  Qed.

  Lemma islp_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (m : nat) (f : Fin m -> X -> R) (l : forall j, IsLp mu 2 (f j))
    : IsLp mu 2 (fun x => sum_fin m (fun j => f j x)).
  Proof.
    induction m as [| m IH].
    - exact (islp_const mu hfin 0).
    - pose proof (IH (fun j => f (inl j)) (fun j => l (inl j))). pose proof (l (inr tt)).
      exact (islp_plus mu 2 one_le_two _ _).
  Qed.

  Lemma lp_class_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (m : nat) (f : Fin m -> X -> R) (l : forall j, IsLp mu 2 (f j))
    (l' : IsLp mu 2 (fun x => sum_fin m (fun j => f j x)))
    : class (fun x => sum_fin m (fun j => f j x)) l'
      = @sum_fin (Lp mu 2) _ _ m (fun j => class (f j) (l j)).
  Proof.
    induction m as [| m IH].
    - exact (lp_class_eq mu 2 (Build_LpFun mu 2 _ l') (lpf_zero mu 2) (ae_of_all mu _ (fun x => idpath))).
    - cbn. rewrite <- (IH (fun j => f (inl j)) (fun j => l (inl j)) (islp_sum_fin m _ (fun j => l (inl j)))).
      refine (lp_class_eq mu 2 (Build_LpFun mu 2 _ l') _ _). exact (ae_of_all mu _ (fun x => idpath)).
  Qed.

  Lemma cond_exp_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (m : nat) (u : Fin m -> Lp mu 2)
    : E (@sum_fin (Lp mu 2) _ _ m u) = @sum_fin (Lp mu 2) _ _ m (fun j => E (u j)).
  Proof.
    refine (sum_fin_hom E _ (fun v w => cond_exp_plus mu G sG sub v w) m u).
    refine (cond_exp_of_mem mu G sG sub _ _).
    exact (snd (l2_sub_iff mu G _) (tr (lpf_zero mu 2; (measurable_real_const (H := G) 0, idpath)))).
  Qed.

  (** * 2. An independent event *)

  Theorem cond_exp_indep_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (B : X -> HProp) (mB : is_measurable B)
    (hB : forall A, G A -> P (A ⊓ B) = P A * P B)
    : E (class (rind B) (islp_rind mu B mB (hfin B))) = class (fun _ => P B) (islp_const mu hfin (P B)).
  Proof.
    apply (cond_exp_unique_sets mu hfin G sG sub).
    - exact (snd (l2_sub_iff mu G _) (tr (lpf_const mu hfin (P B); (measurable_real_const (H := G) (P B), idpath)))).
    - intros A gA. pose proof (sub A gA) as mA.
      change (integral mu (fun x => P B * rind A x) = integral mu (fun x => rind B x * rind A x)).
      pose proof (@measurable_rind X H H0 _ _ A mA) as mrA.
      rewrite (@integral_scal _ _ X H H0 mu _ (P B) (rind A) mrA).
      rewrite (ap (integral mu) (path_forall _ _ (rind_meet B A))).
      rewrite (@integral_rind X H H0 mu _ _ _ A mA),
        (@integral_rind X H H0 mu _ _ _ (B ⊓ A) (measurable_meet _ _ mB mA)).
      change (P B * to_real (of_real (P A)) = to_real (of_real (P (B ⊓ A)))).
      rewrite (to_real_of_real _ (measure_nonneg A mA)),
        (to_real_of_real _ (measure_nonneg _ (measurable_meet _ _ mB mA))).
      rewrite (meet_comm B A), (hB A gA). cring_paths.
  Qed.

  (** A bounded [G]-measurable factor comes out: [E(g 1_B | G) = P(B) g]. *)
  Theorem cond_exp_indep_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (B : X -> HProp) (mB : is_measurable B)
    (hB : forall A, G A -> P (A ⊓ B) = P A * P B)
    (g : X -> R) (mg : @IsMeasurableMap X R G _ g) (c : R) (hg : forall x, Rabs (g x) ≤ c)
    (l : IsLp mu 2 (fun x => g x * rind B x)) (l' : IsLp mu 2 (fun x => g x * P B))
    : E (class (fun x => g x * rind B x) l) = class (fun x => g x * P B) l'.
  Proof.
    pose proof (cond_exp_factor mu G sG sub g c mg hg (class (rind B) (islp_rind mu B mB (hfin B)))) as e.
    rewrite (cond_exp_indep_rind B mB hB) in e.
    exact (ap E (lp_class_irr _ l _) @ e @ lp_class_irr _ _ l').
  Qed.

  (** * 3. Finite sums *)

  Lemma islp_sum_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (m : nat) (B : Fin m -> X -> HProp) (mB : forall j, is_measurable (B j))
    (g : Fin m -> X -> R) (mg : forall j, @IsMeasurableMap X R G _ (g j)) (c : R)
    (hg : forall j x, Rabs (g j x) ≤ c)
    : IsLp mu 2 (fun x => sum_fin m (fun j => g j x * rind (B j) x)).
  Proof.
    exact (islp_sum_fin m _ (fun j => islp_factor mu G sub (g j) c (mg j) (hg j) (rind (B j))
                                         (IsLp0 := islp_rind mu (B j) (mB j) (hfin (B j))))).
  Qed.

  Lemma islp_sum_prob `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (m : nat) (B : Fin m -> X -> HProp)
    (g : Fin m -> X -> R) (mg : forall j, @IsMeasurableMap X R G _ (g j)) (c : R)
    (hg : forall j x, Rabs (g j x) ≤ c)
    : IsLp mu 2 (fun x => sum_fin m (fun j => g j x * P (B j))).
  Proof.
    exact (islp_sum_fin m _ (fun j => islp_factor mu G sub (g j) c (mg j) (hg j) (fun _ => P (B j))
                                         (IsLp0 := islp_const mu hfin (P (B j))))).
  Qed.

  Theorem cond_exp_indep_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (m : nat) (B : Fin m -> X -> HProp) (mB : forall j, is_measurable (B j))
    (hB : forall j A, G A -> P (A ⊓ B j) = P A * P (B j))
    (g : Fin m -> X -> R) (mg : forall j, @IsMeasurableMap X R G _ (g j)) (c : R)
    (hg : forall j x, Rabs (g j x) ≤ c)
    (l : IsLp mu 2 (fun x => sum_fin m (fun j => g j x * rind (B j) x)))
    (l' : IsLp mu 2 (fun x => sum_fin m (fun j => g j x * P (B j))))
    : E (class (fun x => sum_fin m (fun j => g j x * rind (B j) x)) l)
      = class (fun x => sum_fin m (fun j => g j x * P (B j))) l'.
  Proof.
    pose (l1 := fun j => islp_factor mu G sub (g j) c (mg j) (hg j) (rind (B j))
                           (IsLp0 := islp_rind mu (B j) (mB j) (hfin (B j)))).
    pose (l2 := fun j => islp_factor mu G sub (g j) c (mg j) (hg j) (fun _ => P (B j))
                           (IsLp0 := islp_const mu hfin (P (B j)))).
    rewrite (lp_class_sum_fin m (fun j x => g j x * rind (B j) x) l1 l),
      (lp_class_sum_fin m (fun j x => g j x * P (B j)) l2 l').
    rewrite (cond_exp_sum_fin m). apply sum_fin_ext. intros j.
    exact (cond_exp_indep_factor (B j) (mB j) (hB j) (g j) (mg j) c (hg j) (l1 j) (l2 j)).
  Qed.

End Independent.
