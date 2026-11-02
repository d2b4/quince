(** Lebesgue integrals from improper integrals on the positive
    half-line. Let [g] be non-negative and continuous at every [x > 0],
    with improper Riemann integrals [l₁] on [[0, 1]], singular at [0] as
    in [is_improper_left], and [l₂] on [[1, ∞[]. Cut to [x > 0]
    ([half_line g]), it is Borel measurable ([measurable_half_line]) and
    its Lebesgue integral is [l₁ + l₂] ([lintegral_improper_pos]). This
    is the case DensityIntegrable's [lintegral_improper] leaves out:
    there [h] is Riemann integrable on every bounded interval, which a
    density like [x^{-1/2} e^{-x/2}] is not.

    The proof cuts [g] to [[1/(n+1), n+1)] ([piece_pos]). On that
    interval [g] agrees with [g ∘ clamp], continuous everywhere
    ([clamp_h]), so the cut is measurable and its Lebesgue integral is
    the Riemann integral ([integral_piece_pos]), which tends to
    [l₁ + l₂]. The cuts increase to [half_line g], so it is measurable
    as their limit, and monotone convergence gives its integral.

    Original; the monotone convergence argument of DensityIntegrable,
    with Folland, *Real Analysis*, Theorem 2.28, for the statement on a
    bounded interval.

    Contents:
    1. The cut-off intervals
    2. Cuts as Riemann integrals
    3. The Lebesgue integral on the half-line

    Layer: Probability.
    Dependencies: Measure MeasurableLimit, LebesgueContinuous, LebesgueRiemann,
    LebesgueIntervals, IndicatorReal, ExtendedIncreasing, IntegralLinear,
    Integrable, IntegralAdditive, Integral, MeasurableExtended, MeasurableReal, ExtendedSup,
    ExtendedSeries, ExtendedReal, LebesgueBorel, Borel, MeasurableMap,
    SigmaAlgebra; Analysis Sequences, LimitAlgebra, LimitOrder,
    Continuity, Integral, IntegralAdditive, IntegralContinuous,
    ExtremeValue, Improper, ImproperLeft, ImproperShift; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Dist,
    MinMax, Archimedean; Hierarchy Operations, Notations, Projective;
    HoTT Basics, Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder Continuity Integral
  IntegralAdditive IntegralContinuous ExtremeValue Improper ImproperLeft ImproperShift.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear ExtendedIncreasing IndicatorReal LebesgueIntervals LebesgueRiemann
  LebesgueContinuous MeasurableLimit.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DensityHalfLine.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. The cut-off intervals *)

  Definition lo_end (n : nat) : R := / INR (S n).
  Definition hi_end (n : nat) : R := INR (S n).

  Example hi_end_zero : hi_end 0 = INR 1 := idpath.
  Example lo_end_zero : lo_end 0 = / INR 1 := idpath.

  Lemma one_le_hi_end (n : nat) : 1 ≤ hi_end n.
  Proof.
    unfold hi_end. pose proof (INR_nonneg n). cbn [INR]. linarith.
  Qed.

  Lemma lo_end_pos (n : nat) : 0 < lo_end n.
  Proof. exact (Rinv_pos _ (INR_S_pos n)). Qed.

  Lemma lo_end_le_1 (n : nat) : lo_end n ≤ 1.
  Proof.
    unfold lo_end. pose proof (Rinv_le_contravar _ _ Rlt_0_1 (one_le_hi_end n)) as q.
    unfold hi_end in q. assert (e : (/ 1 : R) = 1).
    { refine ((Rmult_1_l _)^ @ Rinv_l 1 _). intro z.
      exact (Rlt_irrefl _ (transport (fun w => 0 < w) z Rlt_0_1)). }
    rewrite e in q. exact q.
  Qed.

  Lemma hi_end_mono (n : nat) : hi_end n ≤ hi_end (S n).
  Proof. exact (INR_le _ _ (leq_succ_r (leq_refl _))). Qed.

  Lemma lo_end_anti (n : nat) : lo_end (S n) ≤ lo_end n.
  Proof. exact (Rinv_le_contravar _ _ (INR_S_pos n) (hi_end_mono n)). Qed.

  Lemma lo_le_hi_end (n : nat) : lo_end n ≤ hi_end n.
  Proof. pose proof (lo_end_le_1 n). pose proof (one_le_hi_end n). linarith. Qed.

  (** Every [x > 0] lies in [[1/(N+1), N+1)] for some [N], and so in all later cuts. *)
  Lemma ends_around (x : R) (hx : 0 < x)
    : merely {N : nat & forall n, leq N n -> (lo_end n ≤ x) * (x < hi_end n)}.
  Proof.
    pose proof (archimedes_inv x hx) as a. pose proof (archimedes x) as b.
    strip_truncations. destruct a as [N1 h1], b as [N2 h2].
    refine (tr (N1 + N2; fun n p => _))%nat.
    pose proof (INR_le _ _ (leq_trans (leq_add_r N1 N2) p)) as q1.
    pose proof (INR_le _ _ (leq_trans (leq_add_l N2 N1) p)) as q2.
    split.
    - refine (Rle_trans _ _ _ _ (Rlt_le_incl _ _ h1)).
      apply (Rinv_le_contravar _ _ (INR_S_pos N1)).
      unfold hi_end. cbn [INR]. linarith.
    - unfold hi_end. cbn [INR]. linarith.
  Qed.

  (** [g] cut to the open half-line [x > 0]. *)
  Definition half_line (g : R -> R) (x : R) : R := rind (level_gt (fun y => y) 0) x * g x.

  Example half_line_at (g : R -> R) (x : R)
    : half_line g x = rind (fun y => Build_HProp (0 < y)) x * g x := idpath.

  Context (g : R -> R) (hn : forall x, 0 < x -> 0 ≤ g x)
    (hc : forall x, 0 < x -> continuity_pt g x).

  Lemma half_line_nonneg (x : R) : 0 ≤ half_line g x.
  Proof.
    unfold half_line. destruct (LEM (level_gt (fun y => y) 0 x) _) as [p | p].
    - rewrite (rind_in _ x p). rewrite Rmult_1_l. exact (hn x p).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by ring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Definition piece_pos (n : nat) : R -> R := piece g (lo_end n) (hi_end n).

  Example piece_pos_at (n : nat) (x : R)
    : piece_pos n x = rind (ico (/ INR (S n)) (INR (S n))) x * g x := idpath.

  (** Inside a cut, [g] is non-negative. *)
  Lemma ico_pos (n : nat) (x : R) (p : ico (lo_end n) (hi_end n) x) : 0 < x.
  Proof. destruct p as [l _]. exact (Rlt_le_trans _ _ _ (lo_end_pos n) l). Qed.

  Lemma piece_pos_nonneg (n : nat) (x : R) : 0 ≤ piece_pos n x.
  Proof.
    unfold piece_pos, piece. destruct (LEM (ico (lo_end n) (hi_end n) x) _) as [p | p].
    - rewrite (rind_in _ x p), Rmult_1_l. exact (hn x (ico_pos n x p)).
    - rewrite (rind_out _ x p). assert (e : 0 * g x = 0) by ring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma piece_pos_inc (n : nat) (x : R) : piece_pos n x ≤ piece_pos (S n) x.
  Proof.
    pose proof (lo_end_anti n). pose proof (hi_end_mono n).
    destruct (LEM (ico (lo_end n) (hi_end n) x) _) as [[l u] | no].
    - assert (l1 : lo_end (S n) ≤ x) by linarith. assert (l2 : x < hi_end (S n)) by linarith.
      unfold piece_pos, piece.
      rewrite (rind_in _ x (l, u)), (rind_in (ico (lo_end (S n)) (hi_end (S n))) x (l1, l2)).
      exact (Rle_refl _).
    - refine (Rle_trans _ _ _ _ (piece_pos_nonneg (S n) x)). unfold piece_pos, piece.
      rewrite (rind_out _ x no). assert (e : 0 * g x = 0) by ring_paths. rewrite e.
      exact (Rle_refl 0).
  Qed.

  Lemma piece_pos_cv (x : R) : Un_cv (fun n => piece_pos n x) (half_line g x).
  Proof.
    apply cv_eventually. unfold piece_pos, piece, half_line.
    destruct (Rle_lt_dec x 0) as [l | l].
    - refine (tr (0%nat; fun n _ => _)).
      assert (out : ico (lo_end n) (hi_end n) x -> Empty)
        by (intro p; exact (Rlt_not_le _ _ (ico_pos n x p) l)).
      rewrite (rind_out _ x out),
        (rind_out (level_gt (fun y => y) 0) x (fun t => Rlt_not_le _ _ t l)).
      reflexivity.
    - pose proof (ends_around x l) as a. strip_truncations. destruct a as [N hN].
      refine (tr (N; fun n p => _)).
      rewrite (rind_in _ x (hN n p)), (rind_in (level_gt (fun y => y) 0) x l). reflexivity.
  Qed.

  (** * 2. Cuts as Riemann integrals *)

  (** [h] is continuous on each cut. *)
  Lemma continuous_on_ends (n : nat) : continuous_on g (lo_end n) (hi_end n).
  Proof. intros x l _. exact (hc x (Rlt_le_trans _ _ _ (lo_end_pos n) l)). Qed.

  Lemma riemann_ends (n : nat) : Riemann_integrable g (lo_end n) (hi_end n).
  Proof. exact (continuity_implies_RiemannInt g _ _ (lo_le_hi_end n) (continuous_on_ends n)). Qed.

  (** [h] read through [clamp] to the cut: continuous everywhere. *)
  Definition clamp_h (n : nat) (x : R) : R := g (clamp (lo_end n) (hi_end n) x).

  Example clamp_h_at (n : nat) (x : R)
    : clamp_h n x = g (Rmax (/ INR (S n)) (Rmin (INR (S n)) x)) := idpath.

  Lemma continuity_clamp_h (n : nat) (x : R) : continuity_pt (clamp_h n) x.
  Proof.
    unfold clamp_h.
    refine (continuity_pt_comp (clamp (lo_end n) (hi_end n)) g x (continuity_pt_clamp _ _ x) _).
    apply hc. exact (Rlt_le_trans _ _ _ (lo_end_pos n) (clamp_lo _ _ _)).
  Qed.

  Lemma clamp_h_on (n : nat) (y : R) (p : lo_end n ≤ y) (q : y ≤ hi_end n)
    : g y = clamp_h n y.
  Proof. unfold clamp_h. rewrite (clamp_id _ _ y p q). reflexivity. Qed.

  Lemma piece_pos_clamp (n : nat) : piece_pos n = piece (clamp_h n) (lo_end n) (hi_end n).
  Proof.
    apply path_forall. intro x. unfold piece_pos, piece.
    destruct (LEM (ico (lo_end n) (hi_end n) x) _) as [[l u] | no].
    - rewrite (clamp_h_on n x l (Rlt_le_incl _ _ u)). reflexivity.
    - rewrite !(rind_out _ x no). ring_paths.
  Qed.

  #[local] Instance measurable_clamp_h (n : nat) : IsMeasurableMap (clamp_h n)
    := measurable_f _ (continuity_clamp_h n).

  #[local] Instance measurable_piece_pos (n : nat) : IsMeasurableMap (piece_pos n).
  Proof.
    rewrite piece_pos_clamp. unfold piece.
    pose proof (measurable_rind (ico (lo_end n) (hi_end n)) (measurable_ico _ _)). exact _.
  Qed.

  (** So [half_line g], the limit of its cuts, is measurable. *)
  Theorem measurable_half_line : IsMeasurableMap (half_line g).
  Proof. exact (measurable_real_lim _ measurable_piece_pos (half_line g) piece_pos_cv). Qed.

  Lemma integrable_piece_pos (n : nat) : IsIntegrable lebesgue (piece_pos n).
  Proof.
    rewrite piece_pos_clamp. refine (integrable_piece _ (locally_bounded_riemann _ _) _ _).
    intros a b ab. exact (continuity_implies_RiemannInt _ a b ab
                            (fun x _ _ => continuity_clamp_h n x)).
  Qed.

  Lemma integral_piece_pos (n : nat)
    : integral lebesgue (piece_pos n) = RiemannInt g _ _ (riemann_ends n).
  Proof.
    rewrite piece_pos_clamp,
      <- (lebesgue_riemann_continuous (clamp_h n) (continuity_clamp_h n) _ _ (lo_le_hi_end n)).
    symmetry. apply RiemannInt_ext_on. exact (clamp_h_on n).
  Qed.

  (** * 3. The Lebesgue integral on the half-line *)

  Context (l1 l2 : R) (h1 : is_improper_left g 0 1 l1) (h2 : is_improper_from g 1 l2).

  Lemma riemann_ends_cv : Un_cv (fun n => RiemannInt g _ _ (riemann_ends n)) (l1 + l2).
  Proof.
    pose (p1 := fun n => fst h1 (lo_end n) (lo_end_pos n) (lo_end_le_1 n)).
    pose (p2 := fun n => fst h2 (hi_end n) (one_le_hi_end n)).
    refine (Un_cv_ext (fun n => RiemannInt g _ _ (p1 n) + RiemannInt g _ _ (p2 n)) _ _
              (fun n => RiemannInt_Chasles g _ _ _ (p1 n) (p2 n) (riemann_ends n)) _).
    apply CV_plus.
    - intros eps pe. pose proof (snd h1 eps pe) as a. strip_truncations. destruct a as [d [pd hd]].
      pose proof (archimedes_inv d pd) as b. strip_truncations. destruct b as [N hN].
      refine (tr (N; fun n p => _)). refine (hd (lo_end n) (p1 n) (lo_end_pos n) _).
      rewrite Rplus_0_l.
      exact (Rle_lt_trans _ _ _ (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ p)))
               hN).
    - intros eps pe. pose proof (snd h2 eps pe) as a. strip_truncations. destruct a as [B hB].
      pose proof (archimedes B) as b. strip_truncations. destruct b as [N hN].
      refine (tr (N; fun n p => _)). refine (hB (hi_end n) (p2 n) _).
      pose proof (INR_le _ _ p). unfold hi_end. cbn [INR]. linarith.
  Qed.

  Theorem lintegral_improper_pos
    : lintegral lebesgue (fun x => of_real (half_line g x)) = of_real (l1 + l2).
  Proof.
    pose (u := fun n x => of_real (piece_pos n x)).
    pose proof integrable_piece_pos.
    assert (e : forall x, of_real (half_line g x) = sup_seq (fun n => u n x)).
    { intros x. symmetry. apply sup_seq_of_is_sup.
      exact (is_sup_of_real_cv _ (fun n => piece_pos_nonneg n x) (fun n => piece_pos_inc n x)
               _ (piece_pos_cv x)). }
    rewrite (lintegral_ext lebesgue _ _ e).
    rewrite (lintegral_sup_seq lebesgue u (fun n => _)
               (fun n x => of_real_le _ _ (piece_pos_inc n x))).
    unfold u.
    rewrite (path_forall _ _ (fun n => lintegral_integral lebesgue _ (piece_pos_nonneg n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _ (fun n => integral_nonneg lebesgue _ (piece_pos_nonneg n)) _
              (l1 + l2) _).
    - intros n. exact (integral_mono lebesgue _ _ (piece_pos_inc n)).
    - exact (Un_cv_ext _ _ _ (fun n => (integral_piece_pos n)^) riemann_ends_cv).
  Qed.

End DensityHalfLine.
