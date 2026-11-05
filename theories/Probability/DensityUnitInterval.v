(** Lebesgue integrals from improper integrals on the open unit
    interval. Let [g] be non-negative and continuous on [0 < x < 1],
    with improper Riemann integrals [l₁] of [g] on [[0, 1/2]] and [l₂]
    of its mirror [t ↦ g (1 - t)] on [[0, 1/2]], both singular at [0]
    as in [is_improper_left]. Cut to [0 < x < 1] ([unit_cut g]), it is
    Borel measurable ([measurable_unit_cut]) and its Lebesgue integral
    is [l₁ + l₂] ([lintegral_unit_cut]). This is the shape of the Beta
    function in Analysis/BetaReal, whose two heads are the halves here,
    and the unit-interval companion of DensityHalfLine.

    The proof integrates the cuts of Probability/UnitIntervalCuts,
    [g] on [[1/(n+3), 1 - 1/(n+3))] ([piece_unit]). On that interval [g]
    agrees with [g ∘ clamp], continuous everywhere, so the cut is
    measurable and its Lebesgue integral is the Riemann integral
    ([integral_piece_unit]). That integral splits at [1/2], and the
    substitution [t ↦ 1 - t] (Analysis/IntegralReflect) turns the right
    half into the mirror's integral on [[1/(n+3), 1/2]]
    ([riemann_reflect]), so it tends to [l₁ + l₂]. The cuts increase to
    [unit_cut g], and monotone convergence gives its integral.

    Original; the monotone convergence argument of DensityHalfLine.

    Contents:
    1. Cuts as Riemann integrals
    2. The Lebesgue integral on the unit interval

    Layer: Probability.
    Dependencies: Probability UnitIntervalCuts; Measure MeasurableLimit,
    LebesgueContinuous, LebesgueRiemann, LebesgueIntervals,
    IndicatorReal, ExtendedIncreasing, IntegralLinear, Integrable,
    IntegralAdditive, Integral, ExtendedSup, ExtendedSeries,
    ExtendedReal, LebesgueBorel, MeasurableReal, MeasurableExtended,
    Borel, MeasurableMap, SigmaAlgebra; Analysis IntegralReflect,
    Sequences, LimitAlgebra, Continuity, Integral, IntegralAdditive,
    IntegralContinuous, IntegralLinear, ExtremeValue, ImproperLeft,
    ImproperShift, Primitive; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, MinMax, Archimedean; Hierarchy Operations, Notations,
    Projective; HoTT Basics, Types, Truncations.Core, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Integral IntegralAdditive
  IntegralContinuous IntegralLinear ExtremeValue ImproperLeft ImproperShift Primitive
  IntegralReflect.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSup
  ExtendedSeries LebesgueBorel MeasurableReal MeasurableExtended Integral IntegralAdditive
  Integrable IntegralLinear ExtendedIncreasing IndicatorReal LebesgueIntervals LebesgueRiemann
  LebesgueContinuous MeasurableLimit.
From Quince.Probability Require Import UnitIntervalCuts.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section DensityUnitInterval.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Context (g : R -> R) (hn : forall x, 0 < x -> x < 1 -> 0 ≤ g x)
    (hc : forall x, 0 < x -> x < 1 -> continuity_pt g x).

  (** * 1. Cuts as Riemann integrals *)

  Lemma continuous_on_unit (a b : R) (ha : 0 < a) (hb : b < 1) : continuous_on g a b.
  Proof. intros x l u. exact (hc x (Rlt_le_trans _ _ _ ha l) (Rle_lt_trans _ _ _ u hb)). Qed.

  Lemma uend_hi_lt_1 (n : nat) : 1 - uend n < 1.
  Proof. pose proof (uend_pos n). linarith. Qed.

  Lemma riemann_unit (n : nat) : Riemann_integrable g (uend n) (1 - uend n).
  Proof.
    exact (continuity_implies_RiemannInt g _ _ (uend_le_hi n)
             (continuous_on_unit _ _ (uend_pos n) (uend_hi_lt_1 n))).
  Qed.

  (** [g] read through [clamp] to the cut: continuous everywhere. *)
  Definition clamp_unit (n : nat) (x : R) : R := g (clamp (uend n) (1 - uend n) x).

  Example clamp_unit_at (n : nat) (x : R)
    : clamp_unit n x = g (clamp (uend n) (1 - uend n) x) := idpath.

  Lemma continuity_clamp_unit (n : nat) (x : R) : continuity_pt (clamp_unit n) x.
  Proof.
    unfold clamp_unit.
    refine (continuity_pt_comp (clamp (uend n) (1 - uend n)) g x (continuity_pt_clamp _ _ x) _).
    apply hc.
    - exact (Rlt_le_trans _ _ _ (uend_pos n) (clamp_lo _ _ _)).
    - exact (Rle_lt_trans _ _ _ (clamp_hi _ _ _ (uend_le_hi n)) (uend_hi_lt_1 n)).
  Qed.

  Lemma clamp_unit_on (n : nat) (y : R) (p : uend n ≤ y) (q : y ≤ 1 - uend n)
    : g y = clamp_unit n y.
  Proof. unfold clamp_unit. rewrite (clamp_id _ _ y p q). reflexivity. Qed.

  Lemma piece_unit_clamp (n : nat)
    : piece_unit g n = piece (clamp_unit n) (uend n) (1 - uend n).
  Proof.
    apply path_forall. intro x. unfold piece_unit, piece.
    destruct (LEM (ico (uend n) (1 - uend n) x) _) as [[l u] | no].
    - rewrite (clamp_unit_on n x l (Rlt_le_incl _ _ u)). reflexivity.
    - rewrite !(rind_out _ x no). ring_paths.
  Qed.

  #[local] Instance measurable_clamp_unit (n : nat) : IsMeasurableMap (clamp_unit n)
    := measurable_f _ (continuity_clamp_unit n).

  #[local] Instance measurable_piece_unit (n : nat) : IsMeasurableMap (piece_unit g n).
  Proof.
    rewrite piece_unit_clamp. unfold piece.
    pose proof (measurable_rind (ico (uend n) (1 - uend n)) (measurable_ico _ _)). exact _.
  Qed.

  (** So [unit_cut g], the limit of its cuts, is measurable. *)
  Theorem measurable_unit_cut : IsMeasurableMap (unit_cut g).
  Proof. exact (measurable_real_lim _ measurable_piece_unit (unit_cut g) (piece_unit_cv g)). Qed.

  Lemma integrable_piece_unit (n : nat) : IsIntegrable lebesgue (piece_unit g n).
  Proof.
    rewrite piece_unit_clamp. refine (integrable_piece _ (locally_bounded_riemann _ _) _ _).
    intros a b ab. exact (continuity_implies_RiemannInt _ a b ab
                            (fun x _ _ => continuity_clamp_unit n x)).
  Qed.

  Lemma integral_piece_unit (n : nat)
    : integral lebesgue (piece_unit g n) = RiemannInt g _ _ (riemann_unit n).
  Proof.
    rewrite piece_unit_clamp,
      <- (lebesgue_riemann_continuous (clamp_unit n) (continuity_clamp_unit n) _ _
            (uend_le_hi n)).
    symmetry. apply RiemannInt_ext_on. exact (clamp_unit_on n).
  Qed.

  (** The right half of a cut is the mirror's integral on [[uend n, 1/2]]. *)
  Lemma riemann_reflect (n : nat)
    (p : Riemann_integrable g (/ 2) (1 - uend n))
    (q : Riemann_integrable (fun t => g (1 - t)) (uend n) (/ 2))
    : RiemannInt g (/ 2) (1 - uend n) p = RiemannInt (fun t => g (1 - t)) (uend n) (/ 2) q.
  Proof.
    pose proof (uend_lt_half n) as hl. pose proof (uend_pos n) as hp.
    assert (half : 1 - / 2 = / 2).
    { pose proof (Rhalf_sum 1) as e. assert (e2 : (1 : R) / 2 = / 2) by ring_paths.
      rewrite e2 in e. linarith. }
    assert (hcl : forall t, uend n ≤ t -> t ≤ / 2 -> g (1 - t) = clamp_unit n (1 - t)).
    { intros t l u. apply clamp_unit_on; linarith. }
    pose proof (continuity_clamp_unit n) as cc. pose proof (cont_integrable _ cc) as ci.
    rewrite (RiemannInt_ext_on _ (fun t => clamp_unit n (1 - t)) _ _ q
               (continuity_implies_RiemannInt _ _ _ (Rlt_le_incl _ _ hl)
                  (fun t _ _ => continuity_pt_comp (fun t => 1 - t) _ t
                                  (continuity_pt_minus _ _ t (continuity_pt_const 1 t)
                                     (continuity_pt_id t)) (cc _))) hcl).
    assert (le1 : 1 - / 2 ≤ 1 - uend n) by linarith.
    assert (le2 : / 2 ≤ 1 - uend n) by linarith.
    rewrite (riemann_reflect_continuous _ cc _ _ hl _ (ci _ _ le1)),
      (RiemannInt_ext_on _ (clamp_unit n) _ _ p (ci _ _ le2)
         (fun t l u => clamp_unit_on n t ltac:(linarith) u)).
    clear hcl q p. generalize (ci (/ 2) (1 - uend n) le2) (ci (1 - / 2) (1 - uend n) le1).
    clear le1. rewrite half. intros. apply RiemannInt_ext. reflexivity.
  Qed.

  (** * 2. The Lebesgue integral on the unit interval *)

  Context (l1 l2 : R) (h1 : is_improper_left g 0 (/ 2) l1)
    (h2 : is_improper_left (fun t => g (1 - t)) 0 (/ 2) l2).

  (** Each head, read along [uend n], tends to its limit. *)
  Lemma head_uend_cv (f : R -> R) (l : R) (h : is_improper_left f 0 (/ 2) l)
    : Un_cv (fun n => RiemannInt f _ _
                        (fst h (uend n) (uend_pos n) (Rlt_le_incl _ _ (uend_lt_half n)))) l.
  Proof.
    intros eps pe. pose proof (snd h eps pe) as a. strip_truncations. destruct a as [d [pd hd]].
    pose proof (archimedes_inv d pd) as b. strip_truncations. destruct b as [N hN].
    refine (tr (N; fun n r => _)). refine (hd (uend n) _ (uend_pos n) _).
    rewrite Rplus_0_l. refine (Rle_lt_trans _ _ _ _ hN).
    apply (Rinv_le_contravar _ _ (INR_S_pos N)). apply INR_le.
    exact (leq_trans (leq_succ r) (leq_succ_r (leq_succ_r (leq_refl _)))).
  Qed.

  Lemma riemann_unit_cv : Un_cv (fun n => RiemannInt g _ _ (riemann_unit n)) (l1 + l2).
  Proof.
    pose (le := fun n => Rlt_le_incl _ _ (uend_lt_half n)).
    pose (p1 := fun n => fst h1 (uend n) (uend_pos n) (le n)).
    pose (q1 := fun n => fst h2 (uend n) (uend_pos n) (le n)).
    assert (p2 : forall n, Riemann_integrable g (/ 2) (1 - uend n)).
    { intro n. pose proof (uend_lt_half n). assert (l : / 2 ≤ 1 - uend n) by linarith.
      exact (continuity_implies_RiemannInt g _ _ l
               (continuous_on_unit _ _ (Rinv_pos 2 Rlt_0_2) (uend_hi_lt_1 n))). }
    refine (Un_cv_ext
              (fun n => RiemannInt g _ _ (p1 n) + RiemannInt (fun t => g (1 - t)) _ _ (q1 n)) _ _
              (fun n => _) (CV_plus _ _ _ _ (head_uend_cv g l1 h1) (head_uend_cv _ l2 h2))).
    rewrite <- (riemann_reflect n (p2 n)).
    exact (RiemannInt_Chasles g _ _ _ (p1 n) (p2 n) (riemann_unit n)).
  Qed.

  Theorem lintegral_unit_cut
    : lintegral lebesgue (fun x => of_real (unit_cut g x)) = of_real (l1 + l2).
  Proof.
    pose (u := fun n x => of_real (piece_unit g n x)).
    pose proof integrable_piece_unit.
    assert (e : forall x, of_real (unit_cut g x) = sup_seq (fun n => u n x)).
    { intros x. symmetry. apply sup_seq_of_is_sup.
      exact (is_sup_of_real_cv _ (fun n => piece_unit_nonneg g hn n x)
               (fun n => piece_unit_inc g hn n x) _ (piece_unit_cv g x)). }
    rewrite (lintegral_ext lebesgue _ _ e).
    rewrite (lintegral_sup_seq lebesgue u (fun n => _)
               (fun n x => of_real_le _ _ (piece_unit_inc g hn n x))).
    unfold u.
    rewrite (path_forall _ _ (fun n => lintegral_integral lebesgue _ (piece_unit_nonneg g hn n))).
    apply sup_seq_of_is_sup.
    refine (is_sup_of_real_cv _
              (fun n => integral_nonneg lebesgue _ (piece_unit_nonneg g hn n)) _ (l1 + l2) _).
    - intros n. exact (integral_mono lebesgue _ _ (piece_unit_inc g hn n)).
    - exact (Un_cv_ext _ _ _ (fun n => (integral_piece_unit n)^) riemann_unit_cv).
  Qed.

End DensityUnitInterval.
