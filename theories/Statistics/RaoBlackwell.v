(** The Rao–Blackwell theorem for squared-error loss. A family of
    finite measures [mu θ] on one measurable space, a sub-σ-algebra
    [G], and an estimator [T₀]: [G] is sufficient for [T₀]
    ([IsSufficientFor]) when one [G]-measurable [k] is a version of
    every member's conditional expectation [E_θ(T₀ | G)]
    ([IsCondExpOf]: integrable, with [T₀]'s integral over each set of
    [G]). Then [k] has [T₀]'s mean ([rao_blackwell_mean]) and, for any
    estimand [g θ] at which [T₀] has finite risk, finite risk no larger
    ([rao_blackwell]). A function common to the family is needed, since
    each member's [Lᵖ] classes are its own.

    The proof needs no [L²] class of [k]. For the truncation [uₙ] of
    [u = k - c] at level [n] (Measure/IntegrableTruncation's [trunc]),
    [uₙ² = u uₙ = (T₀ - c) uₙ - (T₀ - k) uₙ], and the last has integral
    [0] by Measure/CondExpRealFactor's [integral_factor_of_sets], since
    [uₙ] is bounded and [G]-measurable; with [2 (T₀ - c) uₙ ≤ (T₀ - c)²
    + uₙ²] this gives [∫ uₙ² ≤ ∫ (T₀ - c)²] ([trunc_risk_le]). As
    [uₙ² ↑ u²], monotone convergence gives [∫ u² ≤ ∫ (T₀ - c)²] in
    [[0, ∞]] ([risk_lintegral_le]), so [u²] is integrable.

    Original, following Gentle, Theory of Statistics (the author's PDF,
    © 2000–2025, read 2026-11-01), Theorem 3.8 (p. 264), which takes any
    convex loss; convex loss needs a conditional Jensen inequality,
    which Quince does not have. The route is the hint's,
    docs/hints/22-statistics.md, "Sufficiency (b)", steps 1–3, with
    truncations in place of its [L²] classes.

    Contents:
    1. A version of the conditional expectation
    2. The risk of a version
    3. The Rao–Blackwell theorem

    Layer: Statistics.
    Dependencies: Measure SigmaAlgebra, MeasurableMap, Borel,
    ExtendedReal, ExtendedSeries, ExtendedSup, Measure, MeasurableReal,
    MeasurableExtended, Integral, Integrable, IntegralLinear,
    LpIntegrable, IndicatorReal, IntegrableSets, IntegrableTruncation,
    DominatedConvergence, IntegralScaling, CondExpRealFactor; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    AbsTriangle, Archimedean; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets; HoTT Basics, Types, Truncations.Core,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedSup Measure MeasurableReal MeasurableExtended Integral Integrable IntegralLinear
  LpIntegrable IndicatorReal IntegrableSets IntegrableTruncation DominatedConvergence
  IntegralScaling CondExpRealFactor.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. A version of the conditional expectation *)

Section Version.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : forall U, mu U <> infty)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  (** [k] is a version of [E(T₀ | G)] under [mu]: [G]-measurable,
      integrable, with [T₀]'s integral over every set of [G]. *)
  Definition IsCondExpOf (T0 k : X -> R) : Type
    := prod (prod (@IsMeasurableMap X R G _ k) (IsIntegrable mu k))
         (forall A, G A -> integral mu (fun x => T0 x * rind A x)
                           = integral mu (fun x => k x * rind A x)).

  Example cond_exp_of_self (T0 : X -> R) (m : @IsMeasurableMap X R G _ T0)
    `{!IsIntegrable mu T0}
    : IsCondExpOf T0 T0
    := ((m, _), fun A _ => idpath).

  Lemma integrable_const_of_fin (c : R) : IsIntegrable mu (fun _ => c).
  Proof.
    pose proof (integrable_rind mu ⊤ measurable_top (hfin ⊤)).
    refine (integrable_ext mu (fun x => c * rind ⊤ x) _ (fun x => _)).
    rewrite (rind_in ⊤ x tt). ring_paths.
  Qed.

  Context (T0 k : X -> R) `{!IsIntegrable mu T0} (s : IsCondExpOf T0 k).

  #[local] Instance integrable_version : IsIntegrable mu k := snd (fst s).

  (** The mean is kept: take the whole space. *)
  Theorem cond_exp_of_mean : integral mu k = integral mu T0.
  Proof.
    assert (e : forall f : X -> R, integral mu (fun x => f x * rind ⊤ x) = integral mu f).
    { intro f. apply ap. apply path_forall. intro x. rewrite (rind_in ⊤ x tt). ring_paths. }
    exact ((e k)^ @ (snd s ⊤ (@measurable_top X G sG))^ @ e T0).
  Qed.

  (** [T₀ - k] has integral [0] over every set of [G]. *)
  Lemma cond_exp_of_diff (A : X -> HProp) (hA : G A)
    : integral mu (fun x => (T0 x - k x) * rind A x) = 0.
  Proof.
    pose proof (integrable_mult_rind mu T0 A (sub A hA)).
    pose proof (integrable_mult_rind mu k A (sub A hA)).
    refine (ap (integral mu) (path_forall _ (fun x => T0 x * rind A x - k x * rind A x)
              (fun x => _)) @ _).
    - ring_paths.
    - rewrite (integral_minus mu _ _), (snd s A hA). ring_paths.
  Qed.

End Version.

(** * 2. The risk of a version *)

Section Risk.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : forall U, mu U <> infty)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
    (T0 k : X -> R) `{!IsIntegrable mu T0} (s : IsCondExpOf mu G T0 k) (c : R)
    `{!IsIntegrable mu (fun x => (T0 x - c) * (T0 x - c))}.

  #[local] Instance integrable_k : IsIntegrable mu k := snd (fst s).

  #[local] Instance integrable_c : IsIntegrable mu (fun _ => - c)
    := integrable_const_of_fin mu hfin (- c).

  #[local] Instance integrable_u : IsIntegrable mu (fun x => k x - c)
    := integrable_plus mu k (fun _ => - c).

  #[local] Instance integrable_v : IsIntegrable mu (fun x => T0 x - c)
    := integrable_plus mu T0 (fun _ => - c).

  #[local] Instance integrable_d : IsIntegrable mu (fun x => T0 x - k x)
    := integrable_plus mu T0 (fun x => - k x).

  Lemma measurable_u_sub : @IsMeasurableMap X R G _ (fun x => k x - c).
  Proof.
    pose proof (fst (fst s)) as mk.
    exact (@measurable_real_plus _ _ X G sG k (fun _ => - c) mk
             (@measurable_real_const _ _ X G sG (- c))).
  Qed.

  (** The truncation [uₙ] of [u = k - c] at level [n] is
      [G]-measurable. *)
  Lemma measurable_trunc_sub (n : nat)
    : @IsMeasurableMap X R G _ (trunc (fun x => k x - c) n).
  Proof.
    pose proof measurable_u_sub as mu'.
    pose proof (@measurable_real_abs _ _ X G sG _ mu') as ma.
    pose proof (@measurable_rind _ _ X G sG _ (@measurable_real_le _ _ X G _ ma (INR n))) as mr.
    exact (@measurable_real_mult _ _ X G sG _ _ mu' mr).
  Qed.

  Lemma integrable_mult_bounded (f w : X -> R) `{!IsIntegrable mu f} `{!IsMeasurableMap w}
    (b : R) (hw : forall x, Rabs (w x) ≤ b)
    : IsIntegrable mu (fun x => f x * w x).
  Proof.
    refine (integrable_dominated mu _ (fun x => b * f x) (fun x => _)).
    pose proof (Rle_trans _ _ _ (Rabs_pos _) (hw x)) as hb.
    rewrite (Rabs_mult b), (Rabs_pos_eq b hb), (Rmult_comm b).
    exact (Rabs_mult_le _ _ _ _ (Rle_refl _) (hw x)).
  Qed.

  (** [E uₙ² ≤ E (T₀ - c)²]: [uₙ² = u uₙ = v uₙ - (T₀ - k) uₙ], the last
      of integral [0] since [uₙ] is [G]-measurable, and
      [2 v uₙ ≤ v² + uₙ²]. *)
  Lemma trunc_risk_le (n : nat)
    : integral mu (fun x => trunc (fun x => k x - c) n x * trunc (fun x => k x - c) n x)
      ≤ integral mu (fun x => (T0 x - c) * (T0 x - c)).
  Proof.
    set (w := trunc (fun x => k x - c) n).
    pose proof (measurable_trunc_sub n) as mwG.
    assert (mw : IsMeasurableMap w) by (intros V mV; exact (sub _ (mwG V mV))).
    pose proof (trunc_bound (fun x => k x - c) n) as hw.
    pose proof (integrable_mult_bounded (fun x => T0 x - c) w (INR n) hw) as ivw.
    pose proof (integrable_mult_bounded (fun x => T0 x - k x) w (INR n) hw) as idw.
    pose proof (integrable_bounded_finite mu (hfin ⊤) (fun x => w x * w x) (INR n * INR n)
                  (fun x => Rabs_mult_le _ _ _ _ (hw x) (hw x))) as iww.
    assert (zero : integral mu (fun x => (T0 x - k x) * w x) = 0)
      by exact (integral_factor_of_sets mu G sG sub _ (cond_exp_of_diff mu G sub T0 k s) w mwG).
    assert (sq : integral mu (fun x => w x * w x) = integral mu (fun x => (T0 x - c) * w x)).
    { refine (ap (integral mu) (path_forall _ (fun x => (T0 x - c) * w x - (T0 x - k x) * w x)
                (fun x => _)) @ _).
      - unfold w, trunc. pose proof (rind_square (trunc_set (fun x => k x - c) n) x) as e.
        refine (_ @ ap (fun r => (k x - c) * (k x - c) * r) e @ _); ring_paths.
      - rewrite (integral_minus mu _ _), zero. ring_paths. }
    assert (amgm : integral mu (fun x => (T0 x - c) * w x + (T0 x - c) * w x)
                   ≤ integral mu (fun x => (T0 x - c) * (T0 x - c) + w x * w x)).
    { refine (integral_mono mu _ _ (fun x => _)).
      pose proof (Rle_0_sqr (T0 x - c - w x)). linarith. }
    rewrite (integral_plus mu _ _), (integral_plus mu _ _), <- sq in amgm.
    linarith.
  Qed.

  Lemma trunc_square (f : X -> R) (n : nat) (x : X)
    : trunc f n x * trunc f n x = f x * f x * rind (trunc_set f n) x.
  Proof.
    unfold trunc. pose proof (rind_square (trunc_set f n) x) as e.
    refine (_ @ ap (fun r => f x * f x * r) e); ring_paths.
  Qed.

  (** Monotone convergence: [uₙ² ↑ u²], so
      [∫ u² ≤ ∫ (T₀ - c)²] in [[0, ∞]]. *)
  Theorem risk_lintegral_le
    : lintegral mu (fun x => of_real ((k x - c) * (k x - c)))
      ≤ lintegral mu (fun x => of_real ((T0 x - c) * (T0 x - c))).
  Proof.
    set (w := trunc (fun x => k x - c)).
    assert (mw : forall n, IsMeasurableMap (fun x => of_real (w n x * w n x))).
    { intro n. pose proof (measurable_trunc_sub n) as mwG.
      assert (m : IsMeasurableMap (w n)) by (intros V mV; exact (sub _ (mwG V mV))).
      exact _. }
    assert (inc : forall n x, of_real (w n x * w n x) ≤ of_real (w (S n) x * w (S n) x)).
    { intros n x. apply of_real_le. unfold w. rewrite !trunc_square.
      refine (Rmult_le_compat_l _ _ _ (Rle_0_sqr _) (rind_mono _ _ x _)).
      intro l. exact (Rle_trans _ _ _ l (INR_le _ _ (leq_succ_r (leq_refl n)))). }
    assert (pt : forall x, of_real ((k x - c) * (k x - c)) = sup_seq (fun n => of_real (w n x * w n x))).
    { intro x. apply (antisymmetry (≤)).
      - pose proof (archimedes (Rabs (k x - c))) as a. strip_truncations. destruct a as [N hN].
        assert (e : (k x - c) * (k x - c) = w N x * w N x).
        { unfold w. rewrite trunc_square, (rind_in _ x (Rlt_le_incl _ _ hN)). ring_paths. }
        rewrite e. exact (le_sup_seq (fun n => of_real (w n x * w n x)) N).
      - apply sup_seq_le. intro n. apply of_real_le. unfold w. rewrite trunc_square.
        refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rle_0_sqr _) (rind_le_one _ x)) _).
        rewrite Rmult_1_r. exact (Rle_refl _). }
    rewrite (ap (lintegral mu) (path_forall _ _ pt)), (lintegral_sup_seq mu _ mw inc).
    apply sup_seq_le. intro n.
    pose proof (integrable_bounded_finite mu (hfin ⊤) (fun x => w n x * w n x) (INR n * INR n)
                  (fun x => Rabs_mult_le _ _ _ _ (trunc_bound _ n x) (trunc_bound _ n x))) as iww.
    rewrite (lintegral_integral mu _ (fun x => Rle_0_sqr _)),
      (lintegral_integral mu _ (fun x => Rle_0_sqr _)).
    exact (of_real_le _ _ (trunc_risk_le n)).
  Qed.

  (** So the version has finite risk at [c] ... *)
  Corollary integrable_risk_version : IsIntegrable mu (fun x => (k x - c) * (k x - c)).
  Proof.
    pose proof (@integrable_measurable _ _ _ _ mu k integrable_k).
    constructor; [exact _ |].
    refine (finite_le _ _ _ (of_real_ne_infty (integral mu (fun x => (T0 x - c) * (T0 x - c))))).
    rewrite <- (lintegral_integral mu _ (fun x => Rle_0_sqr _)).
    refine (transport (fun f => lintegral mu f ≤ _) _ risk_lintegral_le).
    apply path_forall. intro x. rewrite (Rabs_pos_eq _ (Rle_0_sqr _)). reflexivity.
  Qed.

  (** ... at most that of [T₀]. *)
  Theorem risk_version_le
    : integral mu (fun x => (k x - c) * (k x - c)) ≤ integral mu (fun x => (T0 x - c) * (T0 x - c)).
  Proof.
    rewrite (integral_nonneg_eq mu _ (fun x => Rle_0_sqr _)),
      (integral_nonneg_eq mu (fun x => (T0 x - c) * (T0 x - c)) (fun x => Rle_0_sqr _)).
    refine (to_real_mono _ _ risk_lintegral_le _).
    rewrite (lintegral_integral mu _ (fun x => Rle_0_sqr _)). exact (of_real_ne_infty _).
  Qed.

End Risk.

(** * 3. The Rao–Blackwell theorem *)

Section Family.

  Context `{Univalence} `{ExcludedMiddle} {X Th : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
    (hfin : forall th U, mu th U <> infty)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  (** [G] is sufficient for the family as far as [T₀] goes: one
      [G]-measurable [k] is a version of [E_θ(T₀ | G)] for every
      member. When [G] is generated by a sufficient statistic [T], [k]
      is Gentle's [T_RB = E(T₀ | T)]. *)
  Definition IsSufficientFor (T0 : X -> R) : Type
    := {k : X -> R & forall th, IsCondExpOf (mu th) G T0 k}.

  (** A [G]-measurable estimator, integrable under every member, is its
      own version. *)
  Example sufficient_for_measurable (T0 : X -> R) (m : @IsMeasurableMap X R G _ T0)
    `{forall th, IsIntegrable (mu th) T0}
    : IsSufficientFor T0
    := (T0; fun th => ((m, _), fun A _ => idpath)).

  Context (T0 : X -> R) `{forall th, IsIntegrable (mu th) T0} (s : IsSufficientFor T0).

  (** [T_RB] has [T₀]'s mean under every member, so it keeps an
      unbiased estimator unbiased. *)
  Theorem rao_blackwell_mean (th : Th) : integral (mu th) s.1 = integral (mu th) T0.
  Proof. exact (cond_exp_of_mean (mu th) G sG T0 s.1 (s.2 th)). Qed.

  (** Gentle's Theorem 3.8 for squared-error loss: where [T₀] has finite
      risk for the estimand [g θ], so has [T_RB], and its risk is no
      larger. *)
  Theorem rao_blackwell (g : Th -> R) (th : Th)
    `{!IsIntegrable (mu th) (fun x => (T0 x - g th) * (T0 x - g th))}
    : prod (IsIntegrable (mu th) (fun x => (s.1 x - g th) * (s.1 x - g th)))
        (integral (mu th) (fun x => (s.1 x - g th) * (s.1 x - g th))
         ≤ integral (mu th) (fun x => (T0 x - g th) * (T0 x - g th))).
  Proof.
    exact (integrable_risk_version (mu th) (hfin th) G sG sub T0 s.1 (s.2 th) (g th),
           risk_version_le (mu th) (hfin th) G sG sub T0 s.1 (s.2 th) (g th)).
  Qed.

End Family.
