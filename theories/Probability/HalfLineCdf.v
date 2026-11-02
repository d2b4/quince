(** Lebesgue integrals over [(0, t]] from improper integrals singular
    at [0]. Let [g] be non-negative and continuous at every [x > 0],
    with improper Riemann integral [l] on [(0, t]], singular at [0] as
    in [is_improper_left]. Then [g] cut_le to [x > 0] and to [x ≤ t] has
    Lebesgue integral [l] ([lintegral_half_line_le]). With [t] free,
    this is the distribution function of a density on the half-line,
    such as [χ²₁]'s, which is unbounded at [0].

    The proof is DensityHalfLine's with a closed upper end: the cuts are
    [g] on [[min (1/(n+1), t), t]] ([cut_le]), equal there to [g] read
    through [clamp], continuous everywhere, so their Lebesgue integrals
    are Riemann integrals ([integral_cut_le], by
    [lebesgue_riemann_closed]); the cuts increase to the cut_le map, and
    monotone convergence gives its integral.

    Original; the monotone convergence argument of DensityHalfLine.

    Contents:
    1. The cut_le-off intervals
    2. Cuts as Riemann integrals
    3. The Lebesgue integral on [(0, t]]

    Layer: Probability.
    Dependencies: Probability DensityHalfLine; Measure LebesgueContinuous,
    LebesgueRiemann, LebesgueIntervals, IndicatorReal, ExtendedIncreasing,
    IntegralLinear, Integrable, IntegralAdditive, Integral,
    MeasurableExtended, MeasurableReal, ExtendedSeries, ExtendedSup,
    ExtendedReal, LebesgueBorel, Borel, MeasurableMap, SigmaAlgebra;
    Topology CompactInterval; Analysis Sequences, LimitAlgebra,
    LimitOrder, Continuity, Integral, IntegralContinuous, ImproperLeft,
    ImproperShift; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Dist, MinMax,
    Archimedean; Hierarchy Operations, Notations, Projective; HoTT Basics,
    Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import CompactInterval.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Continuity Integral
  IntegralContinuous ImproperLeft ImproperShift.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear ExtendedIncreasing IndicatorReal LebesgueIntervals LebesgueRiemann
  LebesgueContinuous.
From Quince.Probability Require Import DensityHalfLine.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section HalfLineCdf.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The cut_le-off intervals *)

  Context (t : R) (ht : 0 < t).

  (** The lower ends [min (1/(n+1), t)]. *)
  Definition cut_lo (n : nat) : R := Rmin (lo_end n) t.

  Example cut_lo_at (n : nat) : cut_lo n = Rmin (/ INR (S n)) t := idpath.

  Lemma cut_lo_pos (n : nat) : 0 < cut_lo n.
  Proof. exact (Rmin_glb_lt _ _ _ (lo_end_pos n) ht). Qed.

  Lemma cut_lo_le (n : nat) : cut_lo n ≤ t.
  Proof. exact (Rmin_r _ _). Qed.

  Lemma cut_lo_anti (n : nat) : cut_lo (S n) ≤ cut_lo n.
  Proof. exact (Rmin_mono _ _ _ _ (lo_end_anti n) (Rle_refl t)). Qed.

  (** Every [x > 0] lies above the lower ends from some [N] on. *)
  Lemma cut_lo_around (x : R) (hx : 0 < x)
    : merely {N : nat & forall n, leq N n -> cut_lo n ≤ x}.
  Proof.
    pose proof (ends_around x hx) as a. strip_truncations. destruct a as [N hN].
    exact (tr (N; fun n p => Rle_trans _ _ _ (Rmin_l _ _) (fst (hN n p)))).
  Qed.

  Context (g : R -> R) (hn : forall x, 0 < x -> 0 ≤ g x)
    (hc : forall x, 0 < x -> continuity_pt g x).

  (** [g] on [[cut_lo n, t]], and [0] elsewhere. *)
  Definition cut_le (n : nat) (x : R) : R := rind (closed_interval (cut_lo n) t) x * g x.

  Example cut_le_at (n : nat) (x : R)
    : cut_le n x = rind (closed_interval (Rmin (/ INR (S n)) t) t) x * g x := idpath.

  Lemma cut_le_nonneg (n : nat) (x : R) : 0 ≤ cut_le n x.
  Proof.
    unfold cut_le. destruct (LEM (closed_interval (cut_lo n) t x) _) as [p | p].
    - rewrite (rind_in _ x p), Rmult_1_l. exact (hn x (Rlt_le_trans _ _ _ (cut_lo_pos n) (fst p))).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by ring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma cut_le_inc (n : nat) (x : R) : cut_le n x ≤ cut_le (S n) x.
  Proof.
    destruct (LEM (closed_interval (cut_lo n) t x) _) as [[l u] | no].
    - pose proof (cut_lo_anti n).
      assert (l1 : cut_lo (S n) ≤ x) by linarith. unfold cut_le.
      rewrite (rind_in _ x (l, u)), (rind_in (closed_interval (cut_lo (S n)) t) x (l1, u)).
      exact (Rle_refl _).
    - refine (Rle_trans _ _ _ _ (cut_le_nonneg (S n) x)). unfold cut_le.
      rewrite (rind_out _ x no). assert (e : 0 * g x = 0) by ring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  (** The cuts tend to [g] cut_le to [(0, t]]. *)
  Lemma cut_le_cv (x : R)
    : Un_cv (fun n => cut_le n x) (half_line g x * rind (fun y => Build_HProp (y ≤ t)) x).
  Proof.
    apply cv_eventually. unfold cut_le, half_line.
    destruct (Rle_lt_dec x 0) as [l | l].
    - refine (tr (0%nat; fun n _ => _)).
      assert (out : closed_interval (cut_lo n) t x -> Empty)
        by (intros [p _]; exact (Rlt_not_le _ _ (Rlt_le_trans _ _ _ (cut_lo_pos n) p) l)).
      rewrite (rind_out _ x out),
        (rind_out (level_gt (fun y => y) 0) x (fun r => Rlt_not_le _ _ r l)).
      ring_paths.
    - destruct (Rle_lt_dec x t) as [u | u].
      + pose proof (cut_lo_around x l) as a. strip_truncations. destruct a as [N hN].
        refine (tr (N; fun n p => _)).
        rewrite (rind_in _ x (hN n p, u)), (rind_in (level_gt (fun y => y) 0) x l),
          (rind_in (fun y => Build_HProp (y ≤ t)) x u).
        ring_paths.
      + refine (tr (0%nat; fun n _ => _)).
        rewrite (rind_out (closed_interval (cut_lo n) t) x (fun r => Rlt_not_le _ _ u (snd r))),
          (rind_out (fun y => Build_HProp (y ≤ t)) x (Rlt_not_le _ _ u)).
        ring_paths.
  Qed.

  (** * 2. Cuts as Riemann integrals *)

  Lemma riemann_cut_le (n : nat) : Riemann_integrable g (cut_lo n) t.
  Proof.
    refine (continuity_implies_RiemannInt g _ _ (cut_lo_le n) (fun x l _ => _)).
    exact (hc x (Rlt_le_trans _ _ _ (cut_lo_pos n) l)).
  Qed.

  (** [g] read through [clamp] to the cut_le: continuous everywhere. *)
  Definition clamp_g (n : nat) (x : R) : R := g (clamp (cut_lo n) t x).

  Example clamp_g_at (n : nat) (x : R)
    : clamp_g n x = g (Rmax (Rmin (/ INR (S n)) t) (Rmin t x)) := idpath.

  Lemma continuity_clamp_g (n : nat) (x : R) : continuity_pt (clamp_g n) x.
  Proof.
    unfold clamp_g.
    refine (continuity_pt_comp (clamp (cut_lo n) t) g x (continuity_pt_clamp _ _ x) _).
    apply hc. exact (Rlt_le_trans _ _ _ (cut_lo_pos n) (clamp_lo _ _ _)).
  Qed.

  Lemma cut_le_clamp (n : nat)
    : cut_le n = fun x => rind (closed_interval (cut_lo n) t) x * clamp_g n x.
  Proof.
    apply path_forall. intro x. unfold cut_le, clamp_g.
    destruct (LEM (closed_interval (cut_lo n) t x) _) as [[l u] | no].
    - rewrite (clamp_id _ _ x l u). reflexivity.
    - rewrite !(rind_out _ x no). ring_paths.
  Qed.

  #[local] Instance measurable_clamp_g (n : nat) : IsMeasurableMap (clamp_g n)
    := measurable_f _ (continuity_clamp_g n).

  #[local] Instance measurable_cut_le (n : nat) : IsMeasurableMap (cut_le n).
  Proof.
    rewrite cut_le_clamp.
    pose proof (measurable_rind (closed_interval (cut_lo n) t) (borel_closed_interval _ _)).
    exact _.
  Qed.

  Lemma integrable_cut_le (n : nat) : IsIntegrable lebesgue (cut_le n).
  Proof.
    rewrite cut_le_clamp.
    pose proof (locally_bounded_continuous (clamp_g n) (continuity_clamp_g n) _ _ (cut_lo_le n))
      as b.
    strip_truncations. destruct b as [B hB].
    refine (integrable_rind_mult lebesgue _ (borel_closed_interval _ _) _ (clamp_g n) B
              (fun x r => hB x (fst r) (snd r))).
    rewrite (lebesgue_closed_interval _ _ (cut_lo_le n)). exact (of_real_ne_infty _).
  Qed.

  Lemma integral_cut_le (n : nat)
    : integral lebesgue (cut_le n) = RiemannInt g _ _ (riemann_cut_le n).
  Proof.
    rewrite cut_le_clamp,
      (lebesgue_riemann_closed (clamp_g n)
         (locally_bounded_continuous (clamp_g n) (continuity_clamp_g n)) _ _ (cut_lo_le n)),
      <- (lebesgue_riemann_continuous (clamp_g n) (continuity_clamp_g n) _ _ (cut_lo_le n)).
    symmetry. apply RiemannInt_ext_on. intros y l u. unfold clamp_g.
    rewrite (clamp_id _ _ y l u). reflexivity.
  Qed.

  (** * 3. The Lebesgue integral on [(0, t]] *)

  Context (l : R) (hl : is_improper_left g 0 t l).

  Lemma riemann_cut_le_cv : Un_cv (fun n => RiemannInt g _ _ (riemann_cut_le n)) l.
  Proof.
    intros eps pe. pose proof (snd hl eps pe) as a. strip_truncations. destruct a as [d [pd hd]].
    pose proof (archimedes_inv d pd) as b. strip_truncations. destruct b as [N hN].
    refine (tr (N; fun n p => _)). refine (hd (cut_lo n) (riemann_cut_le n) (cut_lo_pos n) _).
    rewrite Rplus_0_l. refine (Rle_lt_trans _ _ _ (Rmin_l _ _) _).
    exact (Rle_lt_trans _ _ _ (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ p)))
             hN).
  Qed.

  Theorem lintegral_half_line_le
    : lintegral lebesgue
        (fun x => of_real (half_line g x * rind (fun y => Build_HProp (y ≤ t)) x))
      = of_real l.
  Proof.
    pose (u := fun n x => of_real (cut_le n x)).
    pose proof integrable_cut_le.
    assert (e : forall x, of_real (half_line g x * rind (fun y => Build_HProp (y ≤ t)) x)
                          = sup_seq (fun n => u n x)).
    { intros x. symmetry. apply sup_seq_of_is_sup.
      exact (is_sup_of_real_cv _ (fun n => cut_le_nonneg n x) (fun n => cut_le_inc n x) _ (cut_le_cv x)). }
    rewrite (lintegral_ext lebesgue _ _ e).
    rewrite (lintegral_sup_seq lebesgue u (fun n => _) (fun n x => of_real_le _ _ (cut_le_inc n x))).
    unfold u.
    rewrite (path_forall _ _ (fun n => lintegral_integral lebesgue _ (cut_le_nonneg n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ (fun n => integral_nonneg lebesgue _ (cut_le_nonneg n)) _ l _).
    - intros n. exact (integral_mono lebesgue _ _ (cut_le_inc n)).
    - exact (Un_cv_ext _ _ _ (fun n => (integral_cut_le n)^) riemann_cut_le_cv).
  Qed.

End HalfLineCdf.
