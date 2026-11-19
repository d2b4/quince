(** Tents: the continuous function
    [tent a b w x = clamp 0 1 ((x - a)/w) · clamp 0 1 ((b - x)/w)], zero
    off [(a, b)] and [1] on [[a + w, b - w]], so within the indicator of
    two intervals of length [w] of [χ_(a, b)] ([tent_err]). The tent sum
    [tent_step w l] of a step function [l] is continuous, zero where
    every interval of [l] is ([tent_step_off]), and within
    [(Σ |cₖ|) χ_G] of [step_fun l], with [λ(G) ≤ 2 n w] for [n] intervals
    ([tent_step_err], [lebesgue_tent_gap]).

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), proof of
    3.48 (p. 98) and its figure, read on the rendered page.

    Contents:
    1. The tent
    2. Tent sums
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective List CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Measure Require Import ExtendedReal ExtendedSeries SigmaAlgebra Borel Measure IntervalLength
  LebesgueBorel IndicatorReal StepFunction.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The tent *)

Definition tent `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b w x : R) : R := clamp 0 1 (/ w * (x - a)) * clamp 0 1 (/ w * (b - x)).

Lemma continuity_pt_tent `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b w x0 : R) : continuity_pt (tent a b w) x0.
Proof.
  pose proof (continuity_pt_id x0) as ci.
  refine (continuity_pt_mult (fun x => clamp 0 1 (/ w * (x - a)))
            (fun x => clamp 0 1 (/ w * (b - x))) x0 _ _).
  - refine (continuity_pt_comp (fun x => / w * (x - a)) (clamp 0 1) x0 _
              (continuity_pt_clamp 0 1 _)).
    exact (continuity_pt_scal _ _ x0 (continuity_pt_minus _ _ x0 ci (continuity_pt_const a x0))).
  - refine (continuity_pt_comp (fun x => / w * (b - x)) (clamp 0 1) x0 _
              (continuity_pt_clamp 0 1 _)).
    exact (continuity_pt_scal _ _ x0 (continuity_pt_minus _ _ x0 (continuity_pt_const b x0) ci)).
Qed.

Lemma tent_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (a b w x : R) : 0 ≤ tent a b w x.
Proof. exact (Rmult_le_pos _ _ (clamp_lo 0 1 _) (clamp_lo 0 1 _)). Qed.

Lemma tent_le_one `{lem : ExcludedMiddle} `{ua : Univalence} (a b w x : R) : tent a b w x ≤ 1.
Proof.
  pose proof (clamp_hi 0 1 (/ w * (x - a)) (Rlt_le_incl _ _ Rlt_0_1)) as h1.
  pose proof (Rmult_le_compat_l _ _ _ (clamp_lo 0 1 (/ w * (x - a)))
                (clamp_hi 0 1 (/ w * (b - x)) (Rlt_le_incl _ _ Rlt_0_1))) as h2.
  unfold tent. rewrite Rmult_1_r in h2. exact (Rle_trans _ _ _ h2 h1).
Qed.

Section Tent.

  Context (a b w : R) (hw : 0 < w).

  Local Lemma scaled_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (h : y ≤ 0) : / w * y ≤ 0.
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos w hw)) h) as q.
    assert (z : / w * 0 = 0) by cring_paths. rewrite z in q. exact q.
  Qed.

  Local Lemma scaled_ge_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (y : R) (h : w ≤ y) : 1 ≤ / w * y.
  Proof.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos w hw)) h) as q.
    rewrite (Rinv_l_left w (fun z => Rlt_irrefl 0 (transport (fun r => 0 < r) z hw))) in q.
    exact q.
  Qed.

  (** Zero off [(a, b)]. *)
  Lemma tent_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h : (x ≤ a) + (b ≤ x)) : tent a b w x = 0.
  Proof.
    unfold tent. destruct h as [h | h].
    - rewrite (clamp_below 0 1 _ (scaled_nonpos (x - a) ltac:(linarith))). cring_paths.
    - rewrite (clamp_below 0 1 (/ w * (b - x)) (scaled_nonpos (b - x) ltac:(linarith))). cring_paths.
  Qed.

  (** One on [[a + w, b - w]]. *)
  Lemma tent_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h1 : a + w ≤ x) (h2 : x ≤ b - w) : tent a b w x = 1.
  Proof.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as o1.
    unfold tent. rewrite (clamp_above 0 1 _ o1 (scaled_ge_one (x - a) ltac:(linarith))).
    rewrite (clamp_above 0 1 (/ w * (b - x)) o1 (scaled_ge_one (b - x) ltac:(linarith))).
    exact (Rmult_1_l 1).
  Qed.

  (** The tent differs from [χ_(a, b)] only on [(a, a + w) ∪ (b - w, b)],
      by at most [1]. *)
  Lemma tent_err `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : Rabs (rind (open_interval a b) x - tent a b w x)
      ≤ rind (open_interval a (a + w) ⊔ open_interval (b - w) b) x.
  Proof.
    pose proof (tent_nonneg a b w x). pose proof (tent_le_one a b w x).
    pose proof (rind_nonneg (open_interval a (a + w) ⊔ open_interval (b - w) b) x) as r0.
    assert (z : (0 : R) - 0 = 0) by cring_paths.
    destruct (Rle_lt_dec x a) as [xa | ax].
    { rewrite (rind_out (open_interval a b) x (fun i => Rlt_irrefl _ (Rlt_le_trans _ _ _ (fst i) xa))).
      rewrite (tent_out x (inl xa)), z, Rabs_R0. exact r0. }
    destruct (Rle_lt_dec b x) as [bx | xb].
    { rewrite (rind_out (open_interval a b) x (fun i => Rlt_irrefl _ (Rlt_le_trans _ _ _ (snd i) bx))).
      rewrite (tent_out x (inr bx)), z, Rabs_R0. exact r0. }
    rewrite (rind_in (open_interval a b) x (ax, xb)).
    assert (gap : open_interval a (a + w) x + open_interval (b - w) b x
                  -> Rabs (1 - tent a b w x)
                     ≤ rind (open_interval a (a + w) ⊔ open_interval (b - w) b) x).
    { intro g. rewrite (rind_in _ x (tr g)). apply Rabs_le; linarith. }
    destruct (Rle_lt_dec (a + w) x) as [h1 | h1]; [| exact (gap (inl (ax, h1)))].
    destruct (Rle_lt_dec x (b - w)) as [h2 | h2]; [| exact (gap (inr (h2, xb)))].
    rewrite (tent_in x h1 h2). assert (e1 : (1 : R) - 1 = 0) by cring_paths.
    rewrite e1, Rabs_R0. exact r0.
  Qed.

End Tent.

(** * 2. Tent sums *)

Section TentStep.


  (** [Σ cₖ tentₖ] for a step function [Σ cₖ χ_(aₖ, bₖ)], and the union
      [G] of the intervals where they differ. *)
  Fixpoint tent_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (l : list (R * (R * R))) (x : R) : R
    := match l with
       | nil => 0
       | (c, (a, b)) :: l => c * tent a b w x + tent_step w l x
       end.

  Fixpoint tent_gap (w : R) (l : list (R * (R * R))) : R -> HProp
    := match l with
       | nil => ⊥
       | (c, (a, b)) :: l => (open_interval a (a + w) ⊔ open_interval (b - w) b) ⊔ tent_gap w l
       end.

  (** The number of intervals, as a real. *)
  Fixpoint step_count (l : list (R * (R * R))) : R
    := match l with
       | nil => 0
       | _ :: l => 1 + step_count l
       end.

  Lemma step_count_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : list (R * (R * R))) : 0 ≤ step_count l.
  Proof.
    induction l as [| q l IH]; cbn; [exact (Rle_refl 0) |]. pose proof Rlt_0_1. linarith.
  Qed.

  Lemma continuity_pt_tent_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (l : list (R * (R * R))) (x0 : R)
    : continuity_pt (tent_step w l) x0.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - exact (continuity_pt_const 0 x0).
    - exact (continuity_pt_plus _ _ x0 (continuity_pt_scal c _ x0 (continuity_pt_tent a b w x0))
               IH).
  Qed.

  (** [x] outside every interval of [l]. *)
  Fixpoint step_off (l : list (R * (R * R))) (x : R) : Type
    := match l with
       | nil => Unit
       | (c, (a, b)) :: l => ((x ≤ a) + (b ≤ x)) * step_off l x
       end.

  Lemma tent_step_off `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (hw : 0 < w) (l : list (R * (R * R))) (x : R) (h : step_off l x)
    : tent_step w l x = 0.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn; [reflexivity |].
    destruct h as [h1 h2]. rewrite (tent_out a b w hw x h1), (IH h2). cring_paths.
  Qed.

  Lemma tent_step_err `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (hw : 0 < w) (l : list (R * (R * R))) (x : R)
    : Rabs (step_fun l x - tent_step w l x) ≤ step_mass l * rind (tent_gap w l) x.
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - assert (e : (0 : R) - 0 = 0) by cring_paths. rewrite e, Rabs_R0.
      exact (Rmult_le_pos _ _ (Rle_refl 0) (rind_nonneg _ x)).
    - pose (E := open_interval a (a + w) ⊔ open_interval (b - w) b).
      assert (e : c * rind (open_interval a b) x + step_fun l x - (c * tent a b w x + tent_step w l x)
                  = c * (rind (open_interval a b) x - tent a b w x)
                    + (step_fun l x - tent_step w l x)) by cring_paths.
      rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_mult.
      pose proof (rind_mono E (E ⊔ tent_gap w l) x (fun i => tr (n := -1) (inl i))) as r1.
      pose proof (rind_mono (tent_gap w l) (E ⊔ tent_gap w l) x (fun i => tr (n := -1) (inr i)))
        as r2.
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos c) (Rle_trans _ _ _ (tent_err a b w hw x) r1)).
      pose proof (Rmult_le_compat_l _ _ _ (step_mass_nonneg l) r2).
      rewrite Rmult_plus_distr_r. linarith.
  Qed.

  Lemma measurable_tent_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : R) (l : list (R * (R * R))) : is_measurable (tent_gap w l).
  Proof.
    induction l as [| [c [a b]] l IH]; cbn.
    - exact (@SigmaAlgebra.measurable_bot R _ _).
    - refine (SigmaAlgebra.measurable_join _ _ (SigmaAlgebra.measurable_join _ _ _ _) IH);
        exact (measurable_open_interval _ _).
  Qed.

  Lemma lebesgue_tent_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (w : R) (hw : 0 < w) (l : list (R * (R * R)))
    : lebesgue (tent_gap w l) ≤ of_real (step_count l * (w + w)).
  Proof.
    pose proof (Rlt_le_incl _ _ hw) as hw'.
    induction l as [| [c [a b]] l IH]; cbn.
    - rewrite (emeasure_bot (mu := lebesgue)). assert (e : 0 * (w + w) = 0) by cring_paths.
      rewrite e. exact (zero_le _).
    - pose proof (measurable_open_interval a (a + w)) as m1.
      pose proof (measurable_open_interval (b - w) b) as m2.
      assert (l1 : lebesgue (open_interval a (a + w)) = of_real w).
      { rewrite (lebesgue_open_interval a (a + w) ltac:(linarith)). apply ap. cring_paths. }
      assert (l2 : lebesgue (open_interval (b - w) b) = of_real w).
      { rewrite (lebesgue_open_interval (b - w) b ltac:(linarith)). apply ap. cring_paths. }
      pose proof (step_count_nonneg l) as hn.
      assert (e : (1 + step_count l) * (w + w) = w + (w + step_count l * (w + w)))
        by cring_paths.
      assert (hww : 0 ≤ w + w) by linarith.
      pose proof (Rmult_le_pos _ _ hn hww) as hm.
      rewrite e, (of_real_plus w (w + step_count l * (w + w)) hw' ltac:(linarith)),
        (of_real_plus _ _ hw' hm).
      refine (transitivity (emeasure_join_le lebesgue _ _
                              (SigmaAlgebra.measurable_join _ _ m1 m2)
                              (measurable_tent_gap w l)) _).
      refine (transitivity (ennreal_plus_le_compat_r _ _ _ (emeasure_join_le lebesgue _ _ m1 m2))
                _).
      rewrite l1, l2. rewrite <- (ennreal_plus_assoc (of_real w)).
      exact (ennreal_plus_le_compat _ _ _ _ (reflexivity _)
               (ennreal_plus_le_compat _ _ _ _ (reflexivity _) IH)).
  Qed.

End TentStep.

(** * 3. Examples *)

Section Examples.


  Example tent_step_nil `{lem : ExcludedMiddle} `{ua : Univalence}
      (w x : R) : tent_step w nil x = 0 := idpath.

  Example tent_step_one `{lem : ExcludedMiddle} `{ua : Univalence} (w c a b x : R)
    : tent_step w [(c, (a, b))] x = c * tent a b w x + 0
    := idpath.

  Example tent_gap_one (w c a b : R)
    : tent_gap w [(c, (a, b))] = (open_interval a (a + w) ⊔ open_interval (b - w) b) ⊔ ⊥
    := idpath.

  Example step_count_two (q q' : R * (R * R)) : step_count (q :: q' :: nil) = 1 + (1 + 0) := idpath.

  Example step_off_one (c a b x : R)
    : step_off [(c, (a, b))] x = (((x ≤ a) + (b ≤ x)) * Unit)%type
    := idpath.

  (** The tent of [(0, 2)] with [w = 1] is [1] at [1]. *)
  Example tent_mid `{lem : ExcludedMiddle} `{ua : Univalence} : tent 0 (1 + 1) 1 1 = 1.
  Proof.
    pose proof Rlt_0_1. refine (tent_in 0 (1 + 1) 1 Rlt_0_1 1 _ _); linarith.
  Qed.

End Examples.
