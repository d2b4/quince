(** Continuous functions zero off a bounded set are dense in [Lᵖ] of
    Lebesgue measure on [R], for every [0 < p] ([continuous_dense_lp]),
    and those zero off an interval [(u, v)] are dense among the [f] zero
    off it ([continuous_dense_lp_interval]). A step function [g] near
    [f] (Measure/StepDense) is replaced by its tent sum, within
    [(Σ |cₖ|) χ_G] of it with [λ(G)] small (Measure/Tent), and
    [StepDense.lp_perturb] bounds the result. On an interval the step
    function is first cut down to [(u, v)] ([step_clip]), which brings it
    no further from an [f] zero off [(u, v)].

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 3.48
    (p. 98), for [p = 1], and Exercise 7A.19 (p. 201), for [0 < p < ∞],
    read on the rendered pages, here for real [f] and [g] where Axler's
    [g] may be complex. The interval form is not Axler's: [Lᵖ] of an
    interval is read as the [f] in [Lᵖ (R)] zero off it.

    Contents:
    1. Clipping and reach
    2. Density
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective List CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity RealPower.
From Quince.Measure Require Import ExtendedReal ExtendedSeries SigmaAlgebra Borel Measure
  IntervalLength MeasurableReal LebesgueBorel IndicatorReal Integrable IntegralLinear LpIntegrable
  SimpleDense StepFunction StepDense Tent.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Clipping and reach *)

Section Clip.


  (** Every interval of [l] cut down to [(u, v)]. *)
  Definition step_clip `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (l : list (R * (R * R))) : list (R * (R * R))
    := list_map (fun q => (fst q, (Rmax (fst (snd q)) u, Rmin (snd (snd q)) v))) l.

  Lemma step_fun_clip `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (l : list (R * (R * R))) (x : R)
    : step_fun (step_clip u v l) x = rind (open_interval u v) x * step_fun l x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - cring_paths.
    - change (c * rind (open_interval (Rmax a u) (Rmin b v)) x + step_fun (step_clip u v l) x
              = rind (open_interval u v) x * (c * rind (open_interval a b) x + step_fun l x)).
      rewrite IH.
      assert (e : rind (open_interval (Rmax a u) (Rmin b v)) x
                  = rind (open_interval u v) x * rind (open_interval a b) x).
      { rewrite rind_meet. apply rind_ext.
        - intros [h1 h2]. pose proof (Rmax_l a u). pose proof (Rmax_r a u).
          pose proof (Rmin_l b v). pose proof (Rmin_r b v).
          refine ((_, _), (_, _)); linarith.
        - intros [[h1 h2] [h3 h4]].
          exact (Rmax_lub_lt _ _ _ h3 h1, Rmin_glb_lt _ _ _ h4 h2). }
      rewrite e. cring_paths.
  Qed.

  (** Off [(u, v)], [x] is off every interval of the clipped list. *)
  Lemma step_off_clip `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (l : list (R * (R * R))) (x : R) (h : (x ≤ u) + (v ≤ x))
    : step_off (step_clip u v l) x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn; [exact tt |]. refine (_, IH).
    destruct h as [h | h].
    - exact (inl (Rle_trans _ _ _ h (Rmax_r a u))).
    - exact (inr (Rle_trans _ _ _ (Rmin_r b v) h)).
  Qed.

  (** [Σ (|aₖ| + |bₖ|)]: beyond it [x] is off every interval. *)
  Fixpoint step_reach `{lem : ExcludedMiddle} `{ua : Univalence} (l : list (R * (R * R))) : R
    := match l with
       | nil => 0
       | (c, (a, b)) :: l => Rabs a + Rabs b + step_reach l
       end.

  Lemma step_off_reach `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : list (R * (R * R))) (x : R) (h : step_reach l ≤ Rabs x)
    : step_off l x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn in *; [exact tt |].
    assert (r : 0 ≤ step_reach l).
    { clear IH h. induction l as [| [c' [a' b']] l IH']; cbn; [exact (Rle_refl 0) |].
      pose proof (Rabs_pos a'). pose proof (Rabs_pos b'). linarith. }
    pose proof (Rabs_pos a). pose proof (Rabs_pos b).
    refine (_, IH ltac:(linarith)).
    destruct (Rle_lt_dec 0 x) as [hx | hx].
    - rewrite (Rabs_pos_eq x hx) in h. pose proof (Rle_abs b). right. linarith.
    - rewrite (Rabs_left x hx) in h. pose proof (Rle_abs (- a)). rewrite Rabs_Ropp in *.
      left. linarith.
  Qed.

End Clip.

(** * 2. Density *)

Section Dense.

  Context `{HasTrChoice 0 nat}.

  Global Instance measurable_tent_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (l : list (R * (R * R)))
    : MeasurableMap.IsMeasurableMap (tent_step w l).
  Proof.
    pose proof (iscontinuous_of_pt _ (continuity_pt_tent_step w l)).
    exact (measurable_real_continuous (fun x : R => x) (tent_step w l)
             (IsMeasurableMap0 := MeasurableMap.measurable_idmap)).
  Qed.

  (** For [ε > 0] there is [a > 0] such that a step function [l] with
      [∫ |f - l|ᵖ < a] has a tent sum within [ε] of [f]. *)
  Lemma tent_near `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (eps : R) (he : 0 < eps)
    : {a : R & (0 < a) * forall (f : R -> R) (l : list (R * (R * R))), MeasurableMap.IsMeasurableMap f
        -> IsLp lebesgue p (fun x => f x - step_fun l x)
        -> lp_integral lebesgue p (fun x => f x - step_fun l x) < a
        -> {w : R & (0 < w) * IsLp lebesgue p (fun x => f x - tent_step w l x)
             * (lp_norm lebesgue p (fun x => f x - tent_step w l x) < eps)}}%type.
  Proof.
    destruct (lp_perturb p hp eps he) as [a [pa ka]].
    refine (a; (pa, fun f l mf il Ll => _)).
    destruct (ka (step_mass l) (step_mass_nonneg l)) as [d [pd kd]].
    pose proof (step_count_nonneg l) as hn.
    assert (pn : 0 < (step_count l + 1) * (1 + 1)).
    { pose proof Rlt_0_1. apply Rmult_lt_0_compat; linarith. }
    pose (w := d * / ((step_count l + 1) * (1 + 1))).
    assert (pw : 0 < w) by exact (Rmult_lt_0_compat _ _ pd (Rinv_pos _ pn)).
    assert (ew : (step_count l + 1) * (1 + 1) * w = d).
    { unfold w.
      transitivity (d * (/ ((step_count l + 1) * (1 + 1)) * ((step_count l + 1) * (1 + 1)))).
      1: cring_paths.
      rewrite (Rinv_l_left _ (fun z => Rlt_irrefl 0 (transport (fun r => 0 < r) z pn))).
      cring_paths. }
    assert (lD : lebesgue (tent_gap w l) ≤ of_real d).
    { refine (transitivity (lebesgue_tent_gap w pw l) (of_real_le _ _ _)).
      assert (q : (step_count l + 1) * (1 + 1) * w = step_count l * (w + w) + (w + w))
        by cring_paths.
      rewrite q in ew. linarith. }
    assert (bd : forall x, Rabs (f x - tent_step w l x)
                           ≤ Rabs (f x - step_fun l x) + step_mass l * rind (tent_gap w l) x).
    { intro x.
      assert (e : f x - tent_step w l x
                  = (f x - step_fun l x) + (step_fun l x - tent_step w l x)) by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      pose proof (tent_step_err w pw l x). linarith. }
    destruct (kd _ (fun x => f x - tent_step w l x) _ _ il Ll (measurable_tent_gap w l) lD bd)
      as [iv nv].
    exact (w; ((pw, iv), nv)).
  Qed.

  (** Axler's 3.48 and Exercise 7A.19, for real functions: for
      [0 < p < ∞], a continuous function zero off a bounded set lies
      within [ε] of [f] in [Lᵖ]. *)
  Theorem continuous_dense_lp `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (f : R -> R) `{!IsLp lebesgue p f}
    (eps : R) (he : 0 < eps)
    : merely {g : R -> R & ((forall x, continuity_pt g x)
        * {M : R & forall x, M ≤ Rabs x -> g x = 0}
        * IsLp lebesgue p (fun x => f x - g x)
        * (lp_norm lebesgue p (fun x => f x - g x) < eps))%type}.
  Proof.
    destruct (tent_near p hp eps he) as [a [pa ka]].
    pose proof (step_dense_lp p hp f (power a (/ p)) (power_pos a _ pa)) as s.
    strip_truncations. destruct s as [l [il nl]].
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    destruct (ka f l _ il (lp_integral_lt_of_norm p hp _ a pa nl)) as [w [[pw iv] nv]].
    refine (tr (tent_step w l; (((continuity_pt_tent_step w l, (step_reach l; _)), iv), nv))).
    exact (fun x hx => tent_step_off w pw l x (step_off_reach l x hx)).
  Qed.

  (** On an interval: an [f] in [Lᵖ] zero off [(u, v)] lies within [ε]
      of a continuous function zero off [(u, v)]. *)
  Theorem continuous_dense_lp_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp : 0 < p) (u v : R) (f : R -> R)
    `{!IsLp lebesgue p f} (hf : forall x, (x ≤ u) + (v ≤ x) -> f x = 0) (eps : R) (he : 0 < eps)
    : merely {g : R -> R & ((forall x, continuity_pt g x)
        * (forall x, (x ≤ u) + (v ≤ x) -> g x = 0)
        * IsLp lebesgue p (fun x => f x - g x)
        * (lp_norm lebesgue p (fun x => f x - g x) < eps))%type}.
  Proof.
    destruct (tent_near p hp eps he) as [a [pa ka]].
    pose proof (step_dense_lp p hp f (power a (/ p)) (power_pos a _ pa)) as s.
    strip_truncations. destruct s as [l [il nl]].
    pose proof (@lp_measurable _ _ _ _ lebesgue p f _).
    pose (l' := step_clip u v l).
    (** Clipping brings the step function no further from [f]. *)
    assert (b : forall x, Rabs (f x - step_fun l' x) ≤ Rabs (f x - step_fun l x)).
    { intro x. unfold l'. rewrite step_fun_clip.
      assert (off : (x ≤ u) + (v ≤ x) -> Rabs (f x - rind (open_interval u v) x * step_fun l x)
                                         ≤ Rabs (f x - step_fun l x)).
      { intro ho. rewrite (hf x ho).
        rewrite (rind_out (open_interval u v) x
                   (fun i => match ho with
                             | inl h => Rlt_irrefl _ (Rlt_le_trans _ _ _ (fst i) h)
                             | inr h => Rlt_irrefl _ (Rle_lt_trans _ _ _ h (snd i))
                             end)).
        assert (z : 0 - 0 * step_fun l x = 0) by cring_paths. rewrite z, Rabs_R0.
        exact (Rabs_pos _). }
      destruct (Rle_lt_dec x u) as [h1 | h1]; [exact (off (inl h1)) |].
      destruct (Rle_lt_dec v x) as [h2 | h2]; [exact (off (inr h2)) |].
      rewrite (rind_in (open_interval u v) x (h1, h2)), Rmult_1_l. exact (Rle_refl _). }
    assert (il' : IsLp lebesgue p (fun x => f x - step_fun l' x))
      by exact (islp_dominated lebesgue p hp _ _ b).
    assert (Ll' : lp_integral lebesgue p (fun x => f x - step_fun l' x) < a).
    { refine (Rle_lt_trans _ _ _ _ (lp_integral_lt_of_norm p hp _ a pa nl)).
      pose proof (@lp_integrable _ _ _ _ lebesgue p _ il).
      pose proof (@lp_integrable _ _ _ _ lebesgue p _ il').
      exact (integral_mono lebesgue _ _ (fun x => power_le_base _ _ _ (Rlt_le_incl _ _ hp) (b x))). }
    destruct (ka f l' _ il' Ll') as [w [[pw iv] nv]].
    refine (tr (tent_step w l'; (((continuity_pt_tent_step w l', _), iv), nv))).
    exact (fun x hx => tent_step_off w pw l' x (step_off_clip u v l x hx)).
  Qed.

End Dense.

(** * 3. Examples *)

Section Examples.


  Example step_clip_one `{lem : ExcludedMiddle} `{ua : Univalence} (u v c a b : R)
    : step_clip u v [(c, (a, b))] = [(c, (Rmax a u, Rmin b v))]
    := idpath.

  Example step_reach_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (c a b : R) : step_reach [(c, (a, b))] = Rabs a + Rabs b + 0
    := idpath.

End Examples.
