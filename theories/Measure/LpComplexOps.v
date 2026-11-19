(** Complex [Lᵖ] closed under sums and complex scalars, and real
    functions in it. For [0 < p], [|g + h|ᵖ ≤ 2ᵖ (|g|ᵖ + |h|ᵖ)] puts
    [g + h] in [Lᵖ] ([isclp_plus]), for [p < 1] too, where the triangle
    inequality for [‖·‖ₚ] fails; [|c g|ᵖ = |c|ᵖ |g|ᵖ] puts [c g] in
    [Lᵖ] with [‖c g‖ₚ = |c| ‖g‖ₚ] ([clp_norm_scal]); the real part of
    [isclp_plus] closes real [Lᵖ] under sums for [0 < p] ([islp_plus_pos]),
    which [LpIntegrable.islp_plus] does for [1 ≤ p]; and a real [f]
    has the same [p]-norm as a complex function ([clp_norm_of_real]).
    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), the
    remark after Definition 7.1 (p. 194) that [‖α f‖ₚ = |α| ‖f‖ₚ] for
    [α ∈ F], read on the rendered page, here for [F = C] and [0 < p < ∞].
    Contents:
    1. Sums and scalars
    2. Real functions
    3. Examples
    Layer: Measure.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs.
From Quince.Analysis Require Import RealPower Complex ComplexModulus.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable LpIndicatorBound ComplexIntegral LpComplex.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section ComplexLpOps.

  (** * 1. Sums and scalars *)

  Lemma isclp_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (g h : X -> C) `{!IsCLp mu p g} `{!IsCLp mu p h}
    : IsCLp mu p (fun x => g x + h x).
  Proof.
    pose proof (clp_integrable mu p hp g). pose proof (clp_integrable mu p hp h).
    pose proof (measurable_real_plus (fun x => Re (g x)) (fun x => Re (h x))) as mr.
    pose proof (measurable_real_plus (fun x => Im (g x)) (fun x => Im (h x))) as mi.
    pose proof (measurable_Cmod_of_parts (fun x => g x + h x) (mr := _) (mi := _)).
    pose proof (measurable_cmod_power p hp (fun x => g x + h x)).
    pose proof (integrable_plus mu (fun x => power (Cmod (g x)) p)
                  (fun x => power (Cmod (h x)) p)) as s.
    pose proof (integrable_scal mu (power 2 p) _ (IsIntegrable0 := s)) as t.
    refine (isclp_of_integrable mu p hp (fun x => g x + h x) (mr := _) (mi := _)
              (IsIntegrable0 := _)).
    refine (integrable_dominated mu _ _ _ (IsIntegrable0 := t)). intros x.
    rewrite (Rabs_pos_eq _ (power_nonneg _ _)). refine (Rle_trans _ _ _ _ (Rle_abs _)).
    refine (Rle_trans _ _ _ (power_le_base _ _ p (Rlt_le_incl _ _ hp) (Cmod_triangle _ _)) _).
    exact (power_plus_le _ _ p (Cmod_nonneg _) (Cmod_nonneg _) hp).
  Qed.

  Lemma power_cmod_mult `{lem : ExcludedMiddle} `{ua : Univalence} (c z : C) (p : R)
    : power (Cmod (c * z)) p = power (Cmod c) p * power (Cmod z) p.
  Proof. rewrite Cmod_mult. exact (power_mult_distr _ _ p (Cmod_nonneg _) (Cmod_nonneg _)). Qed.

  Global Instance isclp_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal)
      (p : R) (g : X -> C) `{!IsCLp mu p g} : IsCLp mu p (fun x => - g x).
  Proof.
    split; [exact (islp_opp mu p (fun x => Re (g x))) | exact (islp_opp mu p (fun x => Im (g x)))].
  Qed.

  Lemma isclp_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (c : C) (g : X -> C) `{!IsCLp mu p g}
    : IsCLp mu p (fun x => c * g x).
  Proof.
    pose proof (clp_integrable mu p hp g).
    pose proof (measurable_real_plus (fun x => Re c * Re (g x)) (fun x => - Im c * Im (g x))).
    pose proof (measurable_real_plus (fun x => Re c * Im (g x)) (fun x => Im c * Re (g x))) as mi.
    pose proof (integrable_scal mu (power (Cmod c) p) (fun x => power (Cmod (g x)) p)) as t.
    refine (isclp_of_integrable mu p hp (fun x => c * g x) (mr := _) (mi := _)
              (IsIntegrable0 := _)).
    exact (transport (IsIntegrable mu) (path_forall _ _ (fun x => (power_cmod_mult c (g x) p)^)) t).
  Qed.

  Lemma clp_integral_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (c : C) (g : X -> C) `{!IsCLp mu p g}
    : clp_integral mu p (fun x => c * g x) = power (Cmod c) p * clp_integral mu p g.
  Proof.
    pose proof (clp_integrable mu p hp g).
    unfold clp_integral.
    rewrite (ap (integral mu) (path_forall _ _ (fun x => power_cmod_mult c (g x) p))).
    exact (integral_scal mu _ _).
  Qed.

  Theorem clp_norm_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (c : C) (g : X -> C) `{!IsCLp mu p g}
    : clp_norm mu p (fun x => c * g x) = Cmod c * clp_norm mu p g.
  Proof.
    unfold clp_norm. rewrite (clp_integral_scal mu p hp c g).
    rewrite (power_mult_distr _ _ _ (power_nonneg _ _) (clp_integral_nonneg mu p g)).
    rewrite (power_inv_cancel _ p (Cmod_nonneg c) hp). reflexivity.
  Qed.

  (** * 2. Real functions *)

  Global Instance isclp_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (f : X -> R) `{!IsLp mu p f}
    : IsCLp mu p (fun x => C_of_R (f x)).
  Proof. split; [exact _ | exact (islp_zero mu p)]. Qed.

  Theorem clp_norm_of_real `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (p : R) (f : X -> R)
    : clp_norm mu p (fun x => C_of_R (f x)) = lp_norm mu p f.
  Proof.
    unfold clp_norm, clp_integral, lp_norm, lp_integral.
    refine (ap (fun h => power (integral mu h) (/ p)) (path_forall _ _ _)). intros x.
    rewrite Cmod_C_of_R. reflexivity.
  Qed.

  (** Real [Lᵖ] is closed under sums for every [0 < p], as the real part of [isclp_plus];
      [LpIntegrable.islp_plus] asks [1 ≤ p]. *)
  Lemma islp_plus_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f g : X -> R) `{!IsLp mu p f} `{!IsLp mu p g}
    : IsLp mu p (fun x => f x + g x).
  Proof.
    destruct (isclp_plus mu p hp (fun x => C_of_R (f x)) (fun x => C_of_R (g x))) as [r _].
    exact r.
  Qed.

End ComplexLpOps.

(** * 3. Examples *)

Section Examples.

  Example isclp_of_real_two `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (f : X -> R) `{!IsLp mu 2 f} : IsCLp mu 2 (fun x => C_of_R (f x)) := _.

  (** [‖i f‖ₚ = ‖f‖ₚ] for real [f]. *)
  Example clp_norm_ci `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (p : R) (hp : 0 < p) (f : X -> R) `{!IsLp mu p f}
    : clp_norm mu p (fun x => Ci * C_of_R (f x)) = lp_norm mu p f.
  Proof.
    rewrite (clp_norm_scal mu p hp Ci (fun x => C_of_R (f x))), clp_norm_of_real.
    unfold Ci. rewrite (Cmod_unit 0 1); [exact (Rmult_1_l _) | cring_paths].
  Qed.

End Examples.
