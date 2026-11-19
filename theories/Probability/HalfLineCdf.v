(** Lebesgue integrals over [(0, t]] from improper integrals singular
    at [0]. Let [g] be non-negative and continuous at every [x > 0],
    with improper Riemann integral [l] on [(0, t]], singular at [0] as
    in [is_improper_left]. Then [g] cut to [x > 0] and to [x ≤ t] has
    Lebesgue integral [l] ([lintegral_half_line_le]). With [t] free,
    this is the distribution function of a density on the half-line,
    such as [χ²₁]'s, which is unbounded at [0].

    The proof is DensityHalfLine's with a closed upper end: the cuts are
    [g] on [[min (1/(n+1), t), t]] ([cut_le]), where [g] is continuous,
    so their Lebesgue integrals are Riemann integrals
    ([integral_cut_le], by LebesgueContinuous'
    [lebesgue_riemann_closed_on]); the cuts increase to the cut map, and
    monotone convergence (IncreasingLimit) gives its integral.

    Original; the monotone convergence argument of DensityHalfLine.

    Contents:
    1. The cut-off intervals
    2. Cuts as Riemann integrals
    3. The Lebesgue integral on [(0, t]]

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import CompactInterval.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Continuity Integral
  IntegralContinuous ExtremeValue ImproperLeft ImproperShift.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear ExtendedIncreasing IndicatorReal LebesgueIntervals LebesgueRiemann
  LebesgueContinuous IncreasingLimit.
From Quince.Probability Require Import DensityHalfLine.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section HalfLineCdf.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The cut-off intervals *)

  Context (t : R) (ht : 0 < t).

  (** The lower ends [min (1/(n+1), t)]. *)
  Definition cut_lo `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R := Rmin (lo_end n) t.

  Example cut_lo_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : cut_lo n = Rmin (/ INR (S n)) t := idpath.

  Lemma cut_lo_pos `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 0 < cut_lo n.
  Proof. exact (Rmin_glb_lt _ _ _ (lo_end_pos n) ht). Qed.

  Lemma cut_lo_le `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : cut_lo n ≤ t.
  Proof. exact (Rmin_r _ _). Qed.

  Lemma cut_lo_anti `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : cut_lo (S n) ≤ cut_lo n.
  Proof. exact (Rmin_mono _ _ _ _ (lo_end_anti n) (Rle_refl t)). Qed.

  (** Every [x > 0] lies above the lower ends from some [N] on. *)
  Lemma cut_lo_around `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
    : merely {N : nat & forall n, leq N n -> cut_lo n ≤ x}.
  Proof.
    pose proof (ends_around x hx) as a. strip_truncations. destruct a as [N hN].
    exact (tr (N; fun n p => Rle_trans _ _ _ (Rmin_l _ _) (fst (hN n p)))).
  Qed.

  (** [g] on [[cut_lo n, t]], and [0] elsewhere. *)
  Definition cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (n : nat) (x : R) : R := rind (closed_interval (cut_lo n) t) x * g x.

  Example cut_le_at `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (n : nat) (x : R)
    : cut_le g n x = rind (closed_interval (Rmin (/ INR (S n)) t) t) x * g x := idpath.

  Lemma cut_le_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> 0 ≤ g x) (n : nat) (x : R) : 0 ≤ (cut_le g) n x.
  Proof.
    unfold cut_le. destruct (LEM (closed_interval (cut_lo n) t x) _) as [p | p].
    - rewrite (rind_in _ x p), Rmult_1_l. exact (hn x (Rlt_le_trans _ _ _ (cut_lo_pos n) (fst p))).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma cut_le_inc `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> 0 ≤ g x)
      (n : nat) (x : R) : cut_le g n x ≤ (cut_le g) (S n) x.
  Proof.
    destruct (LEM (closed_interval (cut_lo n) t x) _) as [[l u] | no].
    - pose proof (cut_lo_anti n).
      assert (l1 : cut_lo (S n) ≤ x) by linarith. unfold cut_le.
      rewrite (rind_in _ x (l, u)), (rind_in (closed_interval (cut_lo (S n)) t) x (l1, u)).
      exact (Rle_refl _).
    - refine (Rle_trans _ _ _ _ (cut_le_nonneg g hn (S n) x)). unfold cut_le.
      rewrite (rind_out _ x no). assert (e : 0 * g x = 0) by cring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  (** The cuts tend to [g] cut to [(0, t]]. *)
  Lemma cut_le_cv `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (x : R)
    : Un_cv (fun n => (cut_le g) n x) (half_line g x * rind (fun y => Build_HProp (y ≤ t)) x).
  Proof.
    apply cv_eventually. unfold cut_le, half_line.
    destruct (Rle_lt_dec x 0) as [l | l].
    - refine (tr (0%nat; fun n _ => _)).
      assert (out : closed_interval (cut_lo n) t x -> Empty)
        by (intros [p _]; exact (Rlt_not_le _ _ (Rlt_le_trans _ _ _ (cut_lo_pos n) p) l)).
      rewrite (rind_out _ x out),
        (rind_out (level_gt (fun y => y) 0) x (fun r => Rlt_not_le _ _ r l)).
      cring_paths.
    - destruct (Rle_lt_dec x t) as [u | u].
      + pose proof (cut_lo_around x l) as a. strip_truncations. destruct a as [N hN].
        refine (tr (N; fun n p => _)).
        rewrite (rind_in _ x (hN n p, u)), (rind_in (level_gt (fun y => y) 0) x l),
          (rind_in (fun y => Build_HProp (y ≤ t)) x u).
        cring_paths.
      + refine (tr (0%nat; fun n _ => _)).
        rewrite (rind_out (closed_interval (cut_lo n) t) x (fun r => Rlt_not_le _ _ u (snd r))),
          (rind_out (fun y => Build_HProp (y ≤ t)) x (Rlt_not_le _ _ u)).
        cring_paths.
  Qed.

  (** * 2. Cuts as Riemann integrals *)

  Lemma riemann_cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hc : forall x, 0 < x -> continuity_pt g x)
      (n : nat) : Riemann_integrable g (cut_lo n) t.
  Proof.
    refine (continuity_implies_RiemannInt g _ _ (cut_lo_le n) (fun x l _ => _)).
    exact (hc x (Rlt_le_trans _ _ _ (cut_lo_pos n) l)).
  Qed.

  Lemma continuous_on_cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hc : forall x, 0 < x -> continuity_pt g x)
      (n : nat) : continuous_on g (cut_lo n) t.
  Proof. intros x l _. exact (hc x (Rlt_le_trans _ _ _ (cut_lo_pos n) l)). Qed.

  Lemma integrable_cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hc : forall x, 0 < x -> continuity_pt g x)
      (n : nat) : IsIntegrable lebesgue (cut_le g n).
  Proof. exact (integrable_closed_on g _ _ (cut_lo_le n) (continuous_on_cut_le g hc n)). Qed.

  Lemma integral_cut_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hc : forall x, 0 < x -> continuity_pt g x) (n : nat)
    : integral lebesgue (cut_le g n) = RiemannInt g _ _ (riemann_cut_le g hc n).
  Proof. exact (lebesgue_riemann_closed_on g _ _ (cut_lo_le n) (continuous_on_cut_le g hc n) _)^. Qed.

  (** * 3. The Lebesgue integral on [(0, t]] *)

  Context (l : R).

  Lemma riemann_cut_le_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hc : forall x, 0 < x -> continuity_pt g x) (hl : is_improper_left g 0 t l)
      : Un_cv (fun n => RiemannInt g _ _ (riemann_cut_le g hc n)) l.
  Proof.
    intros eps pe. pose proof (snd hl eps pe) as a. strip_truncations. destruct a as [d [pd hd]].
    pose proof (archimedes_inv d pd) as b. strip_truncations. destruct b as [N hN].
    refine (tr (N; fun n p => _)). refine (hd (cut_lo n) (riemann_cut_le g hc n) (cut_lo_pos n) _).
    rewrite Rplus_0_l. refine (Rle_lt_trans _ _ _ (Rmin_l _ _) _).
    exact (Rle_lt_trans _ _ _ (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ p)))
             hN).
  Qed.

  Theorem lintegral_half_line_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hn : forall x, 0 < x -> 0 ≤ g x) (hc : forall x, 0 < x -> continuity_pt g x)
      (hl : is_improper_left g 0 t l)
    : lintegral lebesgue
        (fun x => of_real (half_line g x * rind (fun y => Build_HProp (y ≤ t)) x))
      = of_real l.
  Proof.
    exact (lintegral_increasing_cv lebesgue (cut_le g) _ _ (integrable_cut_le g hc) (cut_le_nonneg g hn) (cut_le_inc g hn)
             (cut_le_cv g) (Un_cv_ext _ _ _ (fun n => (integral_cut_le g hc n)^) (riemann_cut_le_cv g hc hl))).
  Qed.

End HalfLineCdf.
