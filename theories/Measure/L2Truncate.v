(** Truncation in [L²]: for [h] in [L²(R)], the cut [h 1_{[−n, n]}] is in [L¹ ∩ L²]
    ([islp_cutoff], [integrable_cutoff]) and tends to [h] in [L²] ([cutoff_l2_cv],
    [cutoff_near]), so [L¹ ∩ L²] is dense in [L²(R)].

    Original, following Axler, *Measure, Integration & Real Analysis* (Springer GTM 282, 2020;
    author's PDF dated 12 June 2026), after 11.86 (p. 376), by dominated convergence.

    Contents:
    1. The cut
    2. Its limit
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Sqrt.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import CompactInterval InnerNorm.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  Measure MeasurableReal IndicatorReal Integrable IntegralLinear DominatedConvergence LpIntegrable
  LpSpace L2Inner LpModule LpSpaceComplete L2Hilbert LebesgueBorel LebesgueVec.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section L2Truncate.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The cut *)

  Definition cut_set `{ua : Univalence} (n : nat) : R -> HProp := closed_interval (- INR n) (INR n).

  Definition cutoff `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (n : nat) (x : R) : R := h x * rind (cut_set n) x.

  Local Lemma cut_bound `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : - INR n ≤ INR n.
  Proof. pose proof (INR_nonneg n) as p. linarith. Qed.

  Local Lemma measurable_cut_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : is_measurable (cut_set n).
  Proof. exact (borel_closed_interval _ _). Qed.

  Local Lemma cut_set_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : lebesgue (cut_set n) <> infty.
  Proof.
    unfold cut_set. rewrite (lebesgue_closed_interval _ _ (cut_bound n)).
    exact (of_real_ne_infty _).
  Qed.

  Local Lemma measurable_cutoff `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsMeasurableMap h} (n : nat)
    : IsMeasurableMap (cutoff h n).
  Proof.
    pose proof (measurable_rind (cut_set n) (measurable_cut_set n)) as m.
    exact (measurable_real_mult h _).
  Qed.

  Local Lemma cutoff_square_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) (n : nat) (x : R)
    : Rabs (cutoff h n x * cutoff h n x) ≤ h x * h x.
  Proof.
    pose proof (rind_nonneg (cut_set n) x) as r0.
    pose proof (rind_le_one (cut_set n) x) as r1.
    pose proof (rind_square (cut_set n) x) as r2.
    pose proof (Rle_0_sqr (h x)) as s.
    assert (e : cutoff h n x * cutoff h n x = h x * h x * rind (cut_set n) x).
    { refine (_ @ ap (fun t => h x * h x * t) r2). unfold cutoff. cring_paths. }
    rewrite e, (Rabs_pos_eq _ (Rmult_le_pos _ _ s r0)).
    pose proof (Rmult_le_compat_l _ _ _ s r1) as l.
    assert (q : h x * h x * 1 = h x * h x) by cring_paths.
    rewrite q in l. exact l.
  Qed.

  Global Instance islp_cutoff `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsLp lebesgue 2 h} (n : nat)
    : IsLp lebesgue 2 (cutoff h n).
  Proof.
    pose proof (lp_measurable lebesgue (p := 2) (f := h)) as mh.
    pose proof (measurable_cutoff h n) as mt.
    pose proof (measurable_real_mult (cutoff h n) (cutoff h n)) as m2.
    pose proof (integrable_square_l2 lebesgue h) as i2.
    refine (islp_two_of_square lebesgue _ (IsIntegrable0 := integrable_dominated lebesgue _
              (fun x => h x * h x) (fun x => _))).
    rewrite (Rabs_pos_eq (h x * h x) (Rle_0_sqr _)).
    exact (cutoff_square_abs h n x).
  Qed.

  Global Instance integrable_cutoff `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{!IsLp lebesgue 2 h} (n : nat)
    : IsIntegrable lebesgue (cutoff h n).
  Proof.
    pose proof (islp_rind lebesgue (cut_set n) (measurable_cut_set n) (cut_set_finite n)) as c.
    exact (integrable_mult_l2 lebesgue h (rind (cut_set n))).
  Qed.

  (** * 2. Its limit *)

  Local Lemma cutoff_eventually `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (x : R)
    : Un_cv (fun n => (h x - cutoff h n x) * (h x - cutoff h n x)) 0.
  Proof.
    intros eps pe.
    pose proof (real_nat_bound x) as k. strip_truncations. destruct k as [N [k1 k2]].
    refine (tr (N; fun n hn => _)).
    pose proof (INR_le N n hn) as l.
    assert (a : cut_set n x)
      by (refine (_, _); [pose proof (Ropp_le_contravar _ _ l) as o'; linarith | linarith]).
    assert (e : (h x - cutoff h n x) * (h x - cutoff h n x) = 0).
    { unfold cutoff. rewrite (rind_in _ _ a). cring_paths. }
    rewrite e, Rdist_eq. exact pe.
  Qed.

  Theorem cutoff_l2_cv `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) `{!IsLp lebesgue 2 h}
    : Un_cv (fun n => integral lebesgue
               (fun x => (h x - cutoff h n x) * (h x - cutoff h n x))) 0.
  Proof.
    pose proof (lp_measurable lebesgue (p := 2) (f := h)) as mh.
    pose proof (integrable_square_l2 lebesgue h) as i2.
    assert (mm : forall n, IsMeasurableMap
               (fun x => (h x - cutoff h n x) * (h x - cutoff h n x))).
    { intros n.
      pose proof (measurable_cutoff h n) as mt.
      pose proof (measurable_real_opp (cutoff h n)) as a0.
      pose proof (measurable_real_plus h (fun x => - cutoff h n x)) as a.
      exact (measurable_real_mult _ _ (IsMeasurableMap0 := a) (IsMeasurableMap1 := a)). }
    assert (hb : forall n x, Rabs ((h x - cutoff h n x) * (h x - cutoff h n x)) ≤ h x * h x).
    { intros n x.
      pose proof (rind_nonneg (cut_set n) x) as r0.
      pose proof (rind_le_one (cut_set n) x) as r1.
      pose proof (rind_square (cut_set n) x) as r2.
      pose proof (Rle_0_sqr (h x)) as s.
      assert (e : (h x - cutoff h n x) * (h x - cutoff h n x)
                  = h x * h x * (1 - rind (cut_set n) x)).
      { assert (e1 : (h x - cutoff h n x) * (h x - cutoff h n x)
                     = h x * h x * (1 - rind (cut_set n) x - rind (cut_set n) x
                                    + rind (cut_set n) x * rind (cut_set n) x)).
        { unfold cutoff. cring_paths. }
        rewrite e1, r2. cring_paths. }
      assert (r3 : 0 ≤ 1 - rind (cut_set n) x) by linarith.
      rewrite e, (Rabs_pos_eq _ (Rmult_le_pos _ _ s r3)).
      assert (r4 : 1 - rind (cut_set n) x ≤ 1) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ s r4) as l.
      assert (q : h x * h x * 1 = h x * h x) by cring_paths.
      rewrite q in l. exact l. }
    pose proof (dominated_convergence lebesgue _ mm (fun _ => 0) (cutoff_eventually h)
                  (fun x => h x * h x) hb) as c.
    rewrite (integral_zero lebesgue) in c. exact c.
  Qed.

  (** A point of [L²] is near one of its cuts. *)
  Theorem cutoff_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : R -> R) `{L : !IsLp lebesgue 2 h} (e : R) (he : 0 < e)
    : merely {n : nat & inner_dist (l2_qinner lebesgue)
                          (lp_class lebesgue 2 (Build_LpFun lebesgue 2 h L))
                          (lp_class lebesgue 2 (Build_LpFun lebesgue 2 (cutoff h n) _)) < e}.
  Proof.
    assert (p : 0 < e / 2 * (e / 2))
      by exact (Rmult_lt_0_compat _ _ (Rhalf_pos e he) (Rhalf_pos e he)).
    pose proof (cutoff_l2_cv h _ p) as k.
    strip_truncations. destruct k as [N k].
    refine (tr (N; _)).
    pose proof (k N (leq_refl N)) as kn. rewrite Rdist_0_r in kn.
    destruct (Rabs_def2 _ _ kn) as [k1 _].
    pose (f := Build_LpFun lebesgue 2 h L).
    pose (g := Build_LpFun lebesgue 2 (cutoff h N) _).
    change (sqrt (l2_inner lebesgue (lpf_minus lebesgue 2 one_le_two f g)
                    (lpf_minus lebesgue 2 one_le_two f g)) < e).
    refine (Rle_lt_trans _ _ _ (sqrt_le_mono _ (e / 2 * (e / 2)) _ _) _).
    - exact (l2_inner_self_nonneg lebesgue _).
    - exact (Rlt_le_incl _ _ k1).
    - rewrite (sqrt_square _ (Rlt_le_incl _ _ (Rhalf_pos e he))).
      pose proof (Rhalf_pos e he) as q. pose proof (Rhalf_sum e) as q2. linarith.
  Qed.

  (** * 3. Examples *)

  Example cutoff_at `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (n : nat) (x : R)
    : cutoff h n x = h x * rind (closed_interval (- INR n) (INR n)) x
    := idpath.

  Example cut_set_at `{ua : Univalence} (n : nat) : cut_set n = closed_interval (- INR n) (INR n)
    := idpath.

End L2Truncate.
