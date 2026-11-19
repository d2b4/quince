(** A version of a conditional expectation under a density. If [k] is
    a version of [E_ν(T₀ | G)] (Statistics/RaoBlackwell's [IsCondExpOf])
    and [g] is a non-negative [G]-measurable density with [T₀ g]
    integrable under [ν], then [k] is a version of [T₀]'s conditional
    expectation under [g · ν] as well ([cond_exp_of_density]). The
    integrability of [k g] is proved, not assumed: against the
    truncations [gₙ] of [g], [∫ |k| gₙ = ∫ T₀ sgn(k) gₙ ≤ ∫ |T₀ g|]
    since [sgn(k) gₙ] is bounded and [G]-measurable
    (Measure/CondExpRealFactor's [integral_factor_of_sets])
    ([trunc_density_le]), and monotone convergence finishes
    ([integrable_version_density]). Measures equal on the measurable
    sets have the same versions ([cond_exp_of_agree], by
    Measure/MeasureAgree).

    Original. It is the step that makes densities factoring through
    [G] give a sufficient [G], in Statistics/DominatedSufficiency; the
    route is docs/hints/22-statistics.md, "Sufficiency (b)", step 4.

    Contents:
    1. Measures that agree on the measurable sets
    2. A version under a density

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel ExtendedReal
  ExtendedSeries ExtendedSup Measure MeasurableReal MeasurableExtended Integral Integrable
  IntegralLinear LpIntegrable IndicatorReal IntegrableSets IntegrableTruncation
  DominatedConvergence CondExpRealFactor WithDensity MeasureAgree.
From Quince.Statistics Require Import RaoBlackwell.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Measures that agree on the measurable sets *)

(** A version under [mu] is one under any [nu] equal to [mu] on the
    measurable sets: the integrals read only those sets. *)
Corollary cond_exp_of_agree `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal)
  (agree : forall U, is_measurable U -> mu U = nu U)
  (G : (X -> HProp) -> Type) (T0 k : X -> R) (s : IsCondExpOf mu G T0 k)
  : IsCondExpOf nu G T0 k.
Proof.
  refine ((fst (fst s), integrable_agree mu nu agree k (IsIntegrable0 := snd (fst s))),
          fun A hA => _).
  rewrite <- !(integral_agree mu nu agree). exact (snd s A hA).
Qed.

Example cond_exp_of_agree_refl `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Measurable X}
  `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (G : (X -> HProp) -> Type)
  (T0 k : X -> R) (s : IsCondExpOf mu G T0 k)
  : IsCondExpOf mu G T0 k
  := cond_exp_of_agree mu mu (fun _ _ => idpath) G T0 k s.

(** * 2. A version under a density *)

Section Density.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (nu : (X -> HProp) -> ennreal)
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
    (T0 k : X -> R) (g : X -> R) (g0 : forall x, 0 ≤ g x).

  #[local] Instance integrable_k `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : IsCondExpOf nu G T0 k) : IsIntegrable nu k := snd (fst s).

  #[local] Instance measurable_g `{lem : ExcludedMiddle} `{ua : Univalence}
      (mgG : @IsMeasurableMap X R G _ g) : IsMeasurableMap g := fun V mV => sub _ (mgG V mV).

  (** [sgn k = 1 - 2 · 1_{k ≤ 0}], [G]-measurable, with [k sgn k = |k|]. *)
  Local Definition sgn `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : R := 1 - 2 * rind (preimage k (ray_le 0)) x.

  Example sgn_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : sgn x = 1 - 2 * rind (preimage k (ray_le 0)) x := idpath.

  Lemma measurable_sgn `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : IsCondExpOf nu G T0 k) : @IsMeasurableMap X R G _ sgn.
  Proof.
    pose proof (fst (fst s)) as mk.
    pose proof (@measurable_rind X G sG _ _ _ (@measurable_real_le X G _ _ _ mk 0)) as mr.
    exact (@measurable_real_plus X G sG _ _ _ _ (@measurable_real_const X G sG _ _ 1)
             (@measurable_real_opp X G sG _ _ _
                (@measurable_real_mult X G sG _ _ _ _ (@measurable_real_const X G sG _ _ 2) mr))).
  Qed.

  Lemma sgn_abs `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : k x * sgn x = Rabs (k x).
  Proof.
    unfold sgn. destruct (LEM (preimage k (ray_le 0) x) _) as [a | n].
    - rewrite (rind_in _ x a), (Rabs_left1 _ a). cring_paths.
    - rewrite (rind_out _ x n). assert (p : 0 ≤ k x).
      { destruct (Rle_lt_dec (k x) 0) as [l | l];
          [exact (Empty_rec (n l)) | exact (Rlt_le_incl _ _ l)]. }
      rewrite (Rabs_pos_eq _ p). cring_paths.
  Qed.

  Lemma sgn_bound `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : Rabs (sgn x) ≤ 1.
  Proof.
    unfold sgn. pose proof (rind_nonneg (preimage k (ray_le 0)) x).
    pose proof (rind_le_one (preimage k (ray_le 0)) x). apply Rabs_le; linarith.
  Qed.

  Lemma measurable_trunc_density `{lem : ExcludedMiddle} `{ua : Univalence}
      (mgG : @IsMeasurableMap X R G _ g) (n : nat) : @IsMeasurableMap X R G _ (trunc g n).
  Proof.
    pose proof (@measurable_real_abs _ _ X G sG _ mgG) as ma.
    pose proof (@measurable_rind X G sG _ _ _ (@measurable_real_le X G _ _ _ ma (INR n))) as mr.
    exact (@measurable_real_mult X G sG _ _ _ _ mgG mr).
  Qed.

  (** Against a truncation of [g]: [∫ |k| gₙ = ∫ T₀ sgn(k) gₙ ≤ ∫ |T₀ g|]. *)
  Lemma trunc_density_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure nu} `{IsIntegrable0 : !IsIntegrable nu T0}
      (s : IsCondExpOf nu G T0 k) (mgG : @IsMeasurableMap X R G _ g)
      `{IsIntegrable1 : !IsIntegrable nu (fun x => T0 x * g x)} (n : nat)
    : integral nu (fun x => Rabs (k x) * trunc g n x) ≤ integral nu (fun x => Rabs (T0 x * g x)).
  Proof.
    set (t := trunc g n). set (w := fun x => sgn x * t x).
    assert (mwG : @IsMeasurableMap X R G _ w)
      by exact (@measurable_real_mult X G sG _ _ _ _ (measurable_sgn s) (measurable_trunc_density mgG n)).
    assert (mw : IsMeasurableMap w) by (intros V mV; exact (sub _ (mwG V mV))).
    assert (hw : forall x, Rabs (w x) ≤ 1 * INR n)
      by (intro x; exact (Rabs_mult_le _ _ _ _ (sgn_bound x) (trunc_bound g n x))).
    pose proof (integrable_mult_bounded nu T0 w _ hw) as iTw.
    pose proof (integrable_k s) as ik.
    pose proof (integrable_mult_bounded nu k w _ hw) as ikw.
    pose proof (integrable_plus nu T0 (fun x => - k x)) as iD.
    pose proof (integrable_mult_bounded nu (fun x => T0 x - k x) w _ hw) as iDw.
    assert (zero : integral nu (fun x => (T0 x - k x) * w x) = 0)
      by exact (integral_factor_of_sets nu G sG sub _ (cond_exp_of_diff nu G sub T0 k s) w mwG).
    assert (e : integral nu (fun x => Rabs (k x) * t x) = integral nu (fun x => T0 x * w x)).
    { refine (ap (integral nu) (path_forall _ (fun x => T0 x * w x - (T0 x - k x) * w x)
                (fun x => _)) @ _).
      - unfold w. rewrite <- (sgn_abs x). cring_paths.
      - rewrite (integral_minus nu _ _), zero. cring_paths. }
    rewrite e. refine (integral_mono nu _ _ (fun x => _)).
    refine (Rle_trans _ _ _ (Rle_abs _) _). unfold w, t, trunc.
    rewrite !Rabs_mult, (Rabs_pos_eq (rind _ x) (rind_nonneg _ x)).
    refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) _).
    refine (Rle_trans _ (Rabs (g x) * rind (trunc_set g n) x) _ _ _).
    - refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ (Rabs_pos _)
                (rind_nonneg _ x)) (sgn_bound x)) _).
      rewrite Rmult_1_l. exact (Rle_refl _).
    - pose proof (Rmult_le_compat_l (Rabs (g x)) _ _ (Rabs_pos _)
                    (rind_le_one (trunc_set g n) x)) as q.
      rewrite Rmult_1_r in q. exact q.
  Qed.

  (** So [k g] is integrable under [ν], by monotone convergence. *)
  Theorem integrable_version_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure nu} `{IsIntegrable0 : !IsIntegrable nu T0}
      (s : IsCondExpOf nu G T0 k) (mgG : @IsMeasurableMap X R G _ g)
      `{IsIntegrable1 : !IsIntegrable nu (fun x => T0 x * g x)}
      : IsIntegrable nu (fun x => k x * g x).
  Proof.
    pose proof (@integrable_measurable _ _ _ _ nu k (integrable_k s)) as mk.
    pose proof (integrable_k s) as ik. pose proof (measurable_g mgG) as mg.
    constructor; [exact _ |].
    assert (mt : forall n, IsMeasurableMap (trunc g n))
      by (intros n V mV; exact (sub _ (measurable_trunc_density mgG n V mV))).
    set (u := fun n x => of_real (Rabs (k x) * trunc g n x)).
    assert (mu' : forall n, IsMeasurableMap (u n)) by (intro n; unfold u; exact _).
    assert (t0 : forall n x, 0 ≤ trunc g n x)
      by (intros n x; exact (Rmult_le_pos _ _ (g0 x) (rind_nonneg _ x))).
    assert (tle : forall n x, trunc g n x ≤ g x).
    { intros n x. unfold trunc.
      pose proof (Rmult_le_compat_l (g x) _ _ (g0 x) (rind_le_one (trunc_set g n) x)) as q.
      rewrite Rmult_1_r in q. exact q. }
    assert (inc : forall n x, u n x ≤ u (S n) x).
    { intros n x. apply of_real_le. refine (Rmult_le_compat_l _ _ _ (Rabs_pos _) _).
      unfold trunc. refine (Rmult_le_compat_l _ _ _ (g0 x) (rind_mono _ _ x _)).
      intro l. exact (Rle_trans _ _ _ l (INR_le _ _ (leq_succ_r (leq_refl n)))). }
    assert (pt : forall x, of_real (Rabs (k x * g x)) = sup_seq (fun n => u n x)).
    { intro x. rewrite Rabs_mult, (Rabs_pos_eq _ (g0 x)). apply (antisymmetry (≤)).
      - pose proof (archimedes (Rabs (g x))) as a. strip_truncations. destruct a as [N hN].
        assert (e : Rabs (k x) * g x = Rabs (k x) * trunc g N x).
        { unfold trunc. rewrite (rind_in _ x (Rlt_le_incl _ _ hN)). cring_paths. }
        rewrite e. exact (le_sup_seq (fun n => u n x) N).
      - apply sup_seq_le. intro n. apply of_real_le.
        exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (tle n x)). }
    rewrite (ap (lintegral nu) (path_forall _ _ pt)), (lintegral_sup_seq nu u mu' inc).
    refine (finite_le _ _ _ (of_real_ne_infty (integral nu (fun x => Rabs (T0 x * g x))))).
    apply sup_seq_le. intro n.
    pose proof (integrable_mult_bounded nu (fun x => Rabs (k x)) (trunc g n) (INR n)
                  (trunc_bound g n)).
    unfold u. rewrite (lintegral_integral nu _ (fun x => Rmult_le_pos _ _ (Rabs_pos _) (t0 n x))).
    exact (of_real_le _ _ (trunc_density_le s mgG n)).
  Qed.

  (** [k] is a version of [E(T₀ | G)] under [g · ν]. *)
  Theorem cond_exp_of_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure nu} `{IsIntegrable0 : !IsIntegrable nu T0}
      (s : IsCondExpOf nu G T0 k) (mgG : @IsMeasurableMap X R G _ g)
      `{IsIntegrable1 : !IsIntegrable nu (fun x => T0 x * g x)}
      : IsCondExpOf (with_density nu g) G T0 k.
  Proof.
    pose proof (integrable_version_density s mgG) as ikg.
    pose proof (@integrable_measurable _ _ _ _ nu k (integrable_k s)) as mk.
    pose proof (integrable_k s) as ik. pose proof (measurable_g mgG) as mg.
    pose proof (@integrable_measurable _ _ _ _ nu T0 _) as mT.
    refine ((fst (fst s), integrable_with_density nu g g0 k), fun A hA => _).
    pose proof (sub A hA) as mA. pose proof (measurable_rind A mA) as mr.
    rewrite (integral_with_density nu g g0 (fun x => T0 x * rind A x)),
      (integral_with_density nu g g0 (fun x => k x * rind A x)).
    assert (mWG : @IsMeasurableMap X R G _ (fun x => rind A x * g x))
      by exact (@measurable_real_mult X G sG _ _ _ _ (@measurable_rind X G sG _ _ A hA) mgG).
    pose proof (integrable_plus nu T0 (fun x => - k x)) as iD.
    pose proof (integral_factor_of_sets nu G sG sub _ (cond_exp_of_diff nu G sub T0 k s) _ mWG)
      as zero.
    assert (dom : forall f : X -> R, IsMeasurableMap f -> IsIntegrable nu (fun x => f x * g x)
                  -> IsIntegrable nu (fun x => f x * rind A x * g x)).
    { intros f mf i. refine (integrable_dominated nu _ (fun x => f x * g x) (fun x => _)).
      rewrite !Rabs_mult, (Rabs_pos_eq (rind A x) (rind_nonneg A x)).
      refine (Rmult_le_compat_r _ _ _ (Rabs_pos _) _).
      pose proof (Rmult_le_compat_l (Rabs (f x)) _ _ (Rabs_pos _) (rind_le_one A x)) as q.
      rewrite Rmult_1_r in q. exact q. }
    pose proof (dom T0 _ _). pose proof (dom k _ _).
    assert (d : integral nu (fun x => T0 x * rind A x * g x - k x * rind A x * g x) = 0).
    { refine (_ @ zero). apply ap. apply path_forall. intro x. cring_paths. }
    rewrite (integral_minus nu _ _) in d. linarith.
  Qed.

End Density.
