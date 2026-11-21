(** Uniformly integrable families. A family [u i] of integrable
    functions is uniformly integrable when the integrals of [|u i|] over
    [{|u i| > M}] fall below every [ε > 0] at one [M] for all [i]
    ([IsUniformlyIntegrable]); since these integrals decrease in [M]
    ([tail_int_mono]), this is Durrett's definition, the limit as
    [M → ∞] of their supremum being [0]. One integrable function is
    uniformly integrable ([tail_int_single]), so is every family
    dominated by one ([isuniformlyintegrable_dominated]), and on a finite
    measure a uniformly integrable family is bounded in [L¹]
    ([unif_integrable_l1_bound]). Durrett's Theorem 4.6.1: the
    conditional expectations of one integrable [f], over any family of
    sub-σ-algebras, are uniformly integrable
    ([isuniformlyintegrable_cond_exp]). The conditional expectations are
    given by their defining property, a [G i]-measurable integrable [g i]
    with the integrals of [f] over the sets of [G i]. The proof differs
    from Durrett's: it needs no conditional Jensen inequality, since on
    the sets [{g > M}] and [{g < -M}] of [G i] the integral of [|g|] is
    that of [±f] ([tail_int_cond_exp_le]).

    Original, following Durrett, *Probability: Theory and Examples*, 5th
    edition (version of January 11, 2019), section 4.6, p. 244 (the
    definition and Theorem 4.6.1).

    Contents:
    1. The integral over the tail
    2. Uniformly integrable families
    3. Conditional expectations
    4. Examples

    Layer: Probability.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle MinMax Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear IndicatorReal DominatedConvergence IntegrableSets.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section UniformIntegrable.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. The integral over the tail *)

  (** The set [{|f| > M}]. *)
  Definition tail_set `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) : X -> HProp := level_gt (fun x => Rabs (f x)) M.

  Example tail_set_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) (M : R) (x : X)
    : tail_set f M x = Build_HProp (M < Rabs (f x)) := idpath.

  (** [|f|] cut to [{|f| > M}], and its integral [E(|f|; |f| > M)]. *)
  Definition tail_fun `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) (x : X) : R := Rabs (f x) * rind (tail_set f M) x.

  Definition tail_int `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) : R := integral mu (tail_fun f M).

  Example tail_fun_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) (M : R) (x : X)
    : tail_fun f M x = Rabs (f x) * rind (tail_set f M) x := idpath.

  Example tail_int_at `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> R) (M : R)
    : tail_int f M = integral mu (fun x => Rabs (f x) * rind (tail_set f M) x) := idpath.

  Lemma measurable_tail_set `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsMeasurableMap f} (M : R)
    : is_measurable (tail_set f M).
  Proof. exact (measurable_real_gt (fun x => Rabs (f x)) M). Qed.

  Global Instance integrable_tail_fun `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) `{!IsIntegrable mu f} (M : R)
    : IsIntegrable mu (tail_fun f M).
  Proof.
    exact (integrable_mult_rind mu (fun x => Rabs (f x)) _ (measurable_tail_set f M)).
  Qed.

  Lemma tail_fun_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) (x : X) : 0 ≤ tail_fun f M x.
  Proof. exact (Rmult_le_pos _ _ (Rabs_pos _) (rind_nonneg _ x)). Qed.

  Lemma tail_int_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (f : X -> R) (M : R) : 0 ≤ tail_int f M.
  Proof. exact (integral_nonneg mu _ (tail_fun_nonneg f M)). Qed.

  Lemma tail_fun_le_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) (x : X) : tail_fun f M x ≤ Rabs (f x).
  Proof.
    unfold tail_fun. pose proof (abs_mult_rind_le (Rabs (f x)) (tail_set f M) x) as b.
    rewrite Rabs_Rabsolu in b. exact (Rle_trans _ _ _ (Rle_abs _) b).
  Qed.

  (** [|f| ≤ M + |f| 1_{|f| > M}] for [M ≥ 0]. *)
  Lemma abs_le_tail_fun `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M : R) (hM : 0 ≤ M) (x : X)
    : Rabs (f x) ≤ M + tail_fun f M x.
  Proof.
    unfold tail_fun. destruct (Rle_lt_dec (Rabs (f x)) M) as [l | l].
    - rewrite (rind_out _ x (fun a => Rlt_not_le _ _ a l)). linarith.
    - rewrite (rind_in _ x l). linarith.
  Qed.

  (** The tail integral decreases in [M]. *)
  Lemma tail_fun_mono `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (M M' : R) (h : M ≤ M') (x : X)
    : tail_fun f M' x ≤ tail_fun f M x.
  Proof.
    unfold tail_fun. apply Rmult_le_compat_l; [exact (Rabs_pos _) |].
    refine (rind_mono _ _ x _). intros a. exact (Rle_lt_trans _ _ _ h a).
  Qed.

  Lemma tail_int_mono `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (f : X -> R) `{!IsIntegrable mu f} (M M' : R) (h : M ≤ M')
    : tail_int f M' ≤ tail_int f M.
  Proof. exact (integral_mono mu _ _ (tail_fun_mono f M M' h)). Qed.

  (** One integrable function: its tail integrals tend to [0], by
      dominated convergence. *)
  Lemma tail_fun_cv `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : X -> R) (x : X) : Un_cv (fun n => tail_fun f (INR n) x) 0.
  Proof.
    pose proof (archimedes (Rabs (f x))) as a. strip_truncations. destruct a as [N a].
    intros eps he. refine (tr (N; fun n hn => _)). unfold Rdist.
    assert (e : tail_fun f (INR n) x = 0).
    { assert (nl : ~ tail_set f (INR n) x).
      { intros l. pose proof (INR_le _ _ hn). change (INR n < Rabs (f x)) in l. linarith. }
      unfold tail_fun. rewrite (rind_out _ x nl). cring_paths. }
    rewrite e. assert (e' : (0 : R) - 0 = 0) by cring_paths. rewrite e', Rabs_R0. exact he.
  Qed.

  Theorem tail_int_single `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (f : X -> R) `{!IsIntegrable mu f} (eps : R) (he : 0 < eps)
    : merely {M : R & ((0 ≤ M) * (tail_int f M ≤ eps))%type}.
  Proof.
    pose proof (dominated_convergence mu (fun n => tail_fun f (INR n)) (fun n => _) (fun _ => 0)
                  (tail_fun_cv f) (fun x => Rabs (f x))
                  (fun n x => transport (fun t => t ≤ _) (Rabs_pos_eq _ (tail_fun_nonneg f _ x))^
                                 (tail_fun_le_abs f _ x)) eps he) as c.
    strip_truncations. destruct c as [N c]. pose proof (c N (leq_refl N)) as d.
    unfold Rdist in d. cbn beta in d. rewrite (integral_zero mu) in d.
    refine (tr (INR N; (INR_nonneg N, _))).
    pose proof (Rle_abs (tail_int f (INR N) - 0)). unfold tail_int in *. linarith.
  Qed.

  (** * 2. Uniformly integrable families *)

  Class IsUniformlyIntegrable `{lem : ExcludedMiddle} `{ua : Univalence}
    {I : Type} (u : I -> X -> R) := {
    unif_integrable :: forall i, IsIntegrable mu (u i) ;
    unif_tail : forall eps, 0 < eps -> merely {M : R & forall i, tail_int (u i) M ≤ eps} }.

  Global Instance ishprop_isuniformlyintegrable `{lem : ExcludedMiddle} `{ua : Univalence}
    {I : Type} (u : I -> X -> R)
    : IsHProp (IsUniformlyIntegrable u).
  Proof. exact (istrunc_equiv_istrunc _ (ltac:(issig) : _ <~> IsUniformlyIntegrable u)). Qed.

  (** The bound can be taken at a non-negative level. *)
  Lemma unif_tail_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    {I : Type} (u : I -> X -> R) `{!IsUniformlyIntegrable u}
    (eps : R) (he : 0 < eps)
    : merely {M : R & ((0 ≤ M) * forall i, tail_int (u i) M ≤ eps)%type}.
  Proof.
    pose proof (unif_tail eps he) as t. strip_truncations. destruct t as [M t].
    refine (tr (Rmax M 0; (Rmax_r _ _, fun i => _))).
    exact (Rle_trans _ _ _ (tail_int_mono (u i) M _ (Rmax_l _ _)) (t i)).
  Qed.

  (** A family dominated by one integrable function. *)
  Theorem isuniformlyintegrable_dominated `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    {I : Type} (u : I -> X -> R)
    (mu_ : forall i, IsMeasurableMap (u i)) (g : X -> R) `{!IsIntegrable mu g}
    (hb : forall i x, Rabs (u i x) ≤ g x)
    : IsUniformlyIntegrable u.
  Proof.
    assert (iu : forall i, IsIntegrable mu (u i)).
    { intros i. refine (integrable_dominated mu (u i) g _). intros x.
      exact (Rle_trans _ _ _ (hb i x) (Rle_abs _)). }
    refine {| unif_integrable := iu ; unif_tail := _ |}. intros eps he.
    pose proof (tail_int_single g eps he) as t. strip_truncations. destruct t as [M [_ t]].
    refine (tr (M; fun i => Rle_trans _ _ _ (integral_mono mu _ _ _) t)). intros x.
    unfold tail_fun. pose proof (Rle_trans _ _ _ (hb i x) (Rle_abs (g x))) as b.
    destruct (Rle_lt_dec (Rabs (u i x)) M) as [l | a].
    - rewrite (rind_out (tail_set (u i) M) x (fun a => Rlt_not_le _ _ a l)). pose proof (Rmult_le_pos _ _ (Rabs_pos (g x)) (rind_nonneg (tail_set g M) x)).
      linarith.
    - rewrite (rind_in (tail_set (u i) M) x a).
      rewrite (rind_in (tail_set g M) x); [linarith |]. change (M < Rabs (g x)). linarith.
  Qed.

  (** A family of one function repeated. *)
  Global Instance isuniformlyintegrable_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{!IsMeasure mu}
    {I : Type} (f : X -> R) `{!IsIntegrable mu f}
    : IsUniformlyIntegrable (fun _ : I => f)
    := isuniformlyintegrable_dominated _ (fun _ => _) (fun x => Rabs (f x)) (fun _ x => Rle_refl _).

  (** On a finite measure a uniformly integrable family is bounded in
      [L¹]: [E|u i| ≤ M μ(X) + 1]. *)
  Theorem unif_integrable_l1_bound `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (hfin : mu ⊤ <> infty) {I : Type} (u : I -> X -> R)
    `{!IsUniformlyIntegrable u}
    : merely {K : R & forall i, integral mu (fun x => Rabs (u i x)) ≤ K}.
  Proof.
    pose proof (unif_tail_nonneg u 1 Rlt_0_1) as t. strip_truncations. destruct t as [M [hM t]].
    pose proof (integrable_bounded_finite mu hfin (fun _ => M) M
                  (fun _ => Rle_of_eq _ _ (Rabs_pos_eq _ hM))) as iM.
    refine (tr (integral mu (fun _ => M) + 1; fun i => _)).
    pose proof (integral_plus mu (fun _ => M) (tail_fun (u i) M)) as e.
    pose proof (integral_mono mu (fun x => Rabs (u i x)) (fun x => M + tail_fun (u i) M x)
                  (abs_le_tail_fun (u i) M hM)) as m.
    pose proof (t i). unfold tail_int in *. linarith.
  Qed.

  (** * 3. Conditional expectations *)

  (** On [{|g| > M}], [M ≥ 0], the sets [{g > M}] and [{g < -M}]. *)
  Lemma tail_fun_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (g : X -> R) (M : R) (hM : 0 ≤ M) (x : X)
    : tail_fun g M x = g x * rind (level_gt g M) x - g x * rind (level_lt g (- M)) x.
  Proof.
    unfold tail_fun. destruct (Rle_lt_dec (g x) M) as [l1 | a].
    - rewrite (rind_out (level_gt g M) x (fun a => Rlt_not_le _ _ a l1)).
      destruct (Rle_lt_dec (- M) (g x)) as [l2 | b].
      + rewrite (rind_out (level_lt g (- M)) x (fun b => Rlt_not_le _ _ b l2)).
        rewrite (rind_out (tail_set g M) x); [cring_paths |].
        intros c. exact (Rlt_not_le _ _ c (Rabs_le _ _ l2 l1)).
      + rewrite (rind_in (level_lt g (- M)) x b), (Rabs_left (g x) ltac:(linarith)).
        rewrite (rind_in (tail_set g M) x);
          [cring_paths | change (M < Rabs (g x)); rewrite (Rabs_left (g x) ltac:(linarith)); linarith].
    - rewrite (rind_in (level_gt g M) x a), (Rabs_pos_eq (g x) ltac:(linarith)).
      rewrite (rind_out (level_lt g (- M)) x);
        [| intros b; change (g x < - M) in b; linarith].
      rewrite (rind_in (tail_set g M) x);
        [cring_paths | change (M < Rabs (g x)); rewrite (Rabs_pos_eq (g x) ltac:(linarith)); exact a].
  Qed.

  Lemma tail_split_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : X -> R) (M : R) (hM : 0 ≤ M) (x : X)
    : f x * rind (level_gt g M) x - f x * rind (level_lt g (- M)) x
      ≤ Rabs (f x) * rind (tail_set g M) x.
  Proof.
    pose proof (Rle_abs (f x)). pose proof (Rle_abs (- f x)). rewrite Rabs_Ropp in *.
    destruct (Rle_lt_dec (g x) M) as [l1 | a].
    - rewrite (rind_out (level_gt g M) x (fun a => Rlt_not_le _ _ a l1)).
      destruct (Rle_lt_dec (- M) (g x)) as [l2 | b].
      + rewrite (rind_out (level_lt g (- M)) x (fun b => Rlt_not_le _ _ b l2)).
        pose proof (Rmult_le_pos _ _ (Rabs_pos (f x)) (rind_nonneg (tail_set g M) x)).
        linarith.
      + rewrite (rind_in (level_lt g (- M)) x b).
        rewrite (rind_in (tail_set g M) x);
          [linarith | change (M < Rabs (g x)); rewrite (Rabs_left (g x) ltac:(linarith)); linarith].
    - rewrite (rind_in (level_gt g M) x a).
      rewrite (rind_out (level_lt g (- M)) x);
        [| intros b; change (g x < - M) in b; linarith].
      rewrite (rind_in (tail_set g M) x);
        [linarith | change (M < Rabs (g x)); rewrite (Rabs_pos_eq (g x) ltac:(linarith)); exact a].
  Qed.

  Section CondExp.

    Context (f : X -> R) (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (g : X -> R).

    (** [E(|g|; |g| > M) ≤ E(|f|; |g| > M)] for [M ≥ 0], through the
        sets [{g > M}] and [{g < -M}] of [G]. *)
    Theorem tail_int_cond_exp_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsMeasure mu} `{!IsIntegrable mu f}
      (mg : @IsMeasurableMap X R G _ g) `{!IsIntegrable mu g}
      (hg : forall A, G A -> integral mu (fun x => g x * rind A x)
                             = integral mu (fun x => f x * rind A x))
      (M : R) (hM : 0 ≤ M)
      : tail_int g M ≤ integral mu (fun x => Rabs (f x) * rind (tail_set g M) x).
    Proof.
      pose proof (hg _ (measurable_real_gt (H := G) g M)) as ep.
      pose proof (hg _ (measurable_real_lt (H := G) g (- M))) as en.
      pose proof (measurable_real_gt g M) as mp. pose proof (measurable_real_lt g (- M)) as mn.
      pose proof (integrable_mult_rind mu g _ mp). pose proof (integrable_mult_rind mu g _ mn).
      pose proof (integrable_mult_rind mu f _ mp). pose proof (integrable_mult_rind mu f _ mn).
      pose proof (integrable_mult_rind mu (fun x => Rabs (f x)) _ (measurable_tail_set g M)).
      unfold tail_int.
      rewrite (ap (integral mu) (path_forall _ _ (tail_fun_split g M hM))).
      rewrite (integral_minus mu _ _), ep, en, <- (integral_minus mu _ _).
      exact (integral_mono mu _ _ (tail_split_le f g M hM)).
    Qed.

    (** [E|g| ≤ E|f|]. *)
    Theorem integral_abs_cond_exp_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsMeasure mu} `{!IsIntegrable mu f}
      (mg : @IsMeasurableMap X R G _ g) `{!IsIntegrable mu g}
      (hg : forall A, G A -> integral mu (fun x => g x * rind A x)
                             = integral mu (fun x => f x * rind A x))
      : integral mu (fun x => Rabs (g x)) ≤ integral mu (fun x => Rabs (f x)).
    Proof.
      pose proof (integrable_mult_rind mu (fun x => Rabs (f x)) _ (measurable_tail_set g 0)).
      refine (Rle_trans _ _ _ (integral_mono mu _ (tail_fun g 0) _) _).
      - intros x. pose proof (abs_le_tail_fun g 0 (Rle_refl 0) x). linarith.
      - refine (Rle_trans _ _ _ (tail_int_cond_exp_le mg hg 0 (Rle_refl 0))
                  (integral_mono mu _ _ _)).
        intros x. pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (f x)) (rind_le_one (tail_set g 0) x)).
        linarith.
    Qed.

    (** For [K ≤ c M]: [E(|g|; |g| > M) ≤ E(|f|; |f| > K) + c E|f|]. *)
    Lemma tail_int_cond_exp_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{!IsMeasure mu} `{!IsIntegrable mu f}
      (mg : @IsMeasurableMap X R G _ g) `{!IsIntegrable mu g}
      (hg : forall A, G A -> integral mu (fun x => g x * rind A x)
                             = integral mu (fun x => f x * rind A x))
      (K c M : R) (hc : 0 ≤ c) (hM : 0 ≤ M) (hK : K ≤ c * M)
      : tail_int g M ≤ tail_int f K + c * integral mu (fun x => Rabs (f x)).
    Proof.
      pose proof (integrable_mult_rind mu (fun x => Rabs (f x)) _ (measurable_tail_set g M)).
      refine (Rle_trans _ _ _ (tail_int_cond_exp_le mg hg M hM) _).
      refine (Rle_trans _ _ _ (integral_mono mu _ (fun x => tail_fun f K x + c * Rabs (g x)) _) _).
      - intros x. pose proof (Rmult_le_pos _ _ hc (Rabs_pos (g x))).
        pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (f x)) (rind_le_one (tail_set g M) x)).
        pose proof (Rmult_le_pos _ _ (Rabs_pos (f x)) (rind_nonneg (tail_set g M) x)).
        unfold tail_fun. destruct (Rle_lt_dec (Rabs (f x)) K) as [l | a].
        + rewrite (rind_out (tail_set f K) x (fun a => Rlt_not_le _ _ a l)).
          destruct (Rle_lt_dec (Rabs (g x)) M) as [l' | a'].
          * rewrite (rind_out (tail_set g M) x (fun a => Rlt_not_le _ _ a l')). linarith.
          * rewrite (rind_in (tail_set g M) x a').
            pose proof (Rmult_le_compat_l _ _ _ hc (Rlt_le_incl _ _ a')). linarith.
        + rewrite (rind_in (tail_set f K) x a). linarith.
      - rewrite (integral_plus mu _ _), (integral_scal mu c _).
        pose proof (Rmult_le_compat_l _ _ _ hc (integral_abs_cond_exp_le mg hg)).
        unfold tail_int. linarith.
    Qed.

  End CondExp.

  (** Durrett's Theorem 4.6.1: for integrable [f], conditional
      expectations [g i] of [f] given any sub-σ-algebras [G i] form a
      uniformly integrable family. *)
  Theorem isuniformlyintegrable_cond_exp `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (f : X -> R) `{!IsIntegrable mu f} {I : Type}
    (G : I -> (X -> HProp) -> Type) (sG : forall i, @IsSigmaAlgebra X (G i))
    (g : I -> X -> R) (mg : forall i, @IsMeasurableMap X R (G i) _ (g i))
    (ig : forall i, IsIntegrable mu (g i))
    (hg : forall i A, G i A -> integral mu (fun x => g i x * rind A x)
                               = integral mu (fun x => f x * rind A x))
    : IsUniformlyIntegrable g.
  Proof.
    refine {| unif_integrable := ig ; unif_tail := _ |}. intros eps he.
    assert (he2 : 0 < eps / 2) by linarith.
    pose proof (tail_int_single f (eps / 2) he2) as t. strip_truncations. destruct t as [K [hK t]].
    set (J := integral mu (fun x => Rabs (f x))).
    assert (hJ : 0 ≤ J) by exact (integral_nonneg mu _ (fun x => Rabs_pos (f x))).
    assert (hJ1 : 0 < J + 1) by linarith.
    set (c := eps / 2 / (J + 1)).
    assert (hc : 0 < c) by exact (Rdiv_pos _ _ he2 hJ1).
    assert (ec : c * (J + 1) = eps / 2).
    { assert (h2 : 0 < (1 : R) + 1) by linarith. unfold c. cfield_lra. }
    assert (ecK : c * (K / c) = K).
    { cfield_lra. }
    assert (hM : 0 ≤ K / c) by exact (Rmult_le_pos _ _ hK (Rlt_le_incl _ _ (Rinv_pos _ hc))).
    refine (tr (K / c; fun i => _)).
    pose proof (tail_int_cond_exp_bound f (G i) (sG i) (g i) (mg i) (hg i) K c (K / c)
                  (Rlt_le_incl _ _ hc) hM (Rle_of_eq _ _ ecK^)) as b.
    pose proof (Rmult_le_compat_l c J (J + 1) (Rlt_le_incl _ _ hc) ltac:(linarith)).
    fold J in b. linarith.
  Qed.

  (** * 4. Examples *)

  Example isuniformlyintegrable_zero `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    : IsUniformlyIntegrable (fun (_ : nat) (_ : X) => 0).
  Proof.
    refine (isuniformlyintegrable_dominated _ (fun _ => _) (fun _ => 0) (fun _ x => _)).
    rewrite Rabs_R0. exact (Rle_refl 0).
  Qed.

  (** The functions [x ↦ c_i f x], [|c_i| ≤ 1], are uniformly integrable. *)
  Example isuniformlyintegrable_scaled `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsMeasure mu}
    (f : X -> R) `{!IsIntegrable mu f} (c : nat -> R)
    (hc : forall i, Rabs (c i) ≤ 1)
    : IsUniformlyIntegrable (fun i x => c i * f x).
  Proof.
    refine (isuniformlyintegrable_dominated _ (fun _ => _) (fun x => Rabs (f x)) (fun i x => _)).
    rewrite Rabs_mult. pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (f x)) (hc i)). linarith.
  Qed.

End UniformIntegrable.

Arguments Build_IsUniformlyIntegrable {X H} mu {lem ua} I u unif_integrable unif_tail.
