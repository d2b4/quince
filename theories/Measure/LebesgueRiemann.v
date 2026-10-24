(** The Lebesgue integral of a Riemann integrable function on an
    interval agrees with section 5's integral. For [f] Borel measurable
    on [R] and bounded on bounded intervals, as a Riemann integrable
    function is on its interval by a lower and an upper sum, [f] times the
    indicator of [[a, c)] is integrable, and these pieces add over
    adjacent intervals (LebesgueIntervals). A lower Darboux sum of [f] on [[a, b]] is a sum
    of [m (c - a)] over adjacent pieces with [m ≤ f] on [[a, c]];
    [m (c - a)] is the integral of [m] times the indicator, so by
    monotonicity, induction on the sum and additivity it is at most the
    Lebesgue integral of [f] on [[a, b)], and dually for upper sums. The
    integral is therefore the one value between all lower and all upper
    sums, [RiemannInt f a b] (Integral). Over [[a, b]] the integral is
    the same, the point [b] being null. LebesgueContinuous applies this
    to continuous functions.

    Original; Folland, *Real Analysis*, section 2.4 (Theorem 2.28 a), for
    the statement.

    Contents:
    1. Pieces of a measurable function bounded on bounded intervals
    2. Darboux sums and the Lebesgue integral
    3. Closed intervals

    Layer: Measure.
    Dependencies: LebesgueIntervals, IndicatorReal, IntegralLinear,
    Integrable, IntegralScaling, LebesgueBorel, IntervalLength,
    MeasurableReal, Borel,
    Measure, SigmaAlgebra, MeasurableMap, ExtendedReal, ExtendedSeries;
    Analysis DarbouxSums, Integral; Topology CompactInterval; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, MinMax;
    Hierarchy Operations, Notations, Orders; HoTT Basics,
  Types, Truncations, ExcludedMiddle, Hierarchy/Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedSquares Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import DarbouxSums Integral.
From Quince.Topology Require Import CompactInterval.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel IntervalLength ExtendedReal
  ExtendedSeries Measure LebesgueBorel MeasurableReal
  IntegralScaling Integrable IntegralLinear IndicatorReal LebesgueIntervals.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section LebesgueRiemann.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. Pieces of a measurable function bounded on bounded intervals *)

  Definition locally_bounded (f : R -> R) : Type
    := forall a c, a ≤ c -> merely {B : R & forall x, a ≤ x -> x ≤ c -> Rabs (f x) ≤ B}.

  Example locally_bounded_at (f : R -> R)
    : locally_bounded f
      = forall a c, a ≤ c -> merely {B : R & forall x, a ≤ x -> x ≤ c -> Rabs (f x) ≤ B}
    := idpath.

  (** A Riemann integrable function is bounded, by a lower and an upper
      sum. *)
  Lemma riemann_bounded (f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
    : merely {B : R & forall x, a ≤ x -> x ≤ b -> Rabs (f x) ≤ B}.
  Proof.
    pose proof (pr 1 Rlt_0_1) as w. strip_truncations. destruct w as [s [S [[hs hS] _]]].
    destruct (lower_sum_bound f a b s hs) as [m hm], (upper_sum_bound f a b S hS) as [M hM].
    refine (tr (Rmax (- m) M; _)). intros x p q. apply Rabs_le.
    - pose proof (hm x p q). pose proof (Rmax_l (- m) M). linarith.
    - pose proof (hM x p q). pose proof (Rmax_r (- m) M). linarith.
  Qed.

  Corollary locally_bounded_riemann (f : R -> R)
    (h : forall a b, a ≤ b -> Riemann_integrable f a b)
    : locally_bounded f.
  Proof. intros a c p. exact (riemann_bounded f a c (h a c p)). Qed.

  Context (f : R -> R) `{!IsMeasurableMap f} (hb : locally_bounded f).

  (** [f] on [[a, c)], and [0] elsewhere. *)
  Definition piece (a c : R) (x : R) : R := rind (ico a c) x * f x.

  Example piece_at (a c x : R) : piece a c x = rind (ico a c) x * f x := idpath.

  Lemma integrable_piece (a c : R) : IsIntegrable lebesgue (piece a c).
  Proof.
    pose proof (measurable_rind (ico a c) (measurable_ico a c)).
    split; [unfold piece; exact _ |].
    destruct (Rle_lt_dec a c) as [l | l].
    - pose proof (hb a c l) as b. strip_truncations. destruct b as [B hB].
      exact (@integrable_finite _ _ _ _ lebesgue (piece a c)
               (integrable_rind_mult lebesgue (ico a c) (measurable_ico a c)
                  (lebesgue_ico_finite a c) f B
                  (fun x r => hB x (fst r) (Rlt_le_incl _ _ (snd r))))).
    - assert (hB : forall x, ico a c x -> Rabs (f x) ≤ 0).
      2: exact (@integrable_finite _ _ _ _ lebesgue (piece a c)
                  (integrable_rind_mult lebesgue (ico a c) (measurable_ico a c)
                     (lebesgue_ico_finite a c) f 0 hB)).
      intros x [lx ux]. exact (Empty_rec (Rlt_not_le _ _ (Rle_lt_trans _ _ _ lx ux) (Rlt_le_incl _ _ l))).
  Qed.

  #[local] Existing Instance integrable_piece.

  Lemma integral_ext (g h : R -> R) (e : forall x, g x = h x)
    : integral lebesgue g = integral lebesgue h.
  Proof. exact (ap (integral lebesgue) (path_forall _ _ e)). Qed.

  Lemma integral_piece_split (a c b : R) (p : a ≤ c) (q : c ≤ b)
    : integral lebesgue (piece a b) = integral lebesgue (piece a c) + integral lebesgue (piece c b).
  Proof.
    rewrite <- (integral_plus lebesgue (piece a c) (piece c b)). apply integral_ext. intros x.
    unfold piece. rewrite (rind_ico_split a c b x p q). ring_paths.
  Qed.

  Lemma integral_piece_degenerate (a : R) : integral lebesgue (piece a a) = 0.
  Proof.
    pose proof (measurable_rind (ico a a) (measurable_ico a a)).
    rewrite (integral_ext _ (fun x => 0 * rind (ico a a) x)).
    - rewrite (integral_scal lebesgue 0 (rind (ico a a))). ring_paths.
    - intros x. unfold piece. rewrite rind_out; [ring_paths |].
      intros [l u]. exact (Rlt_not_le _ _ u l).
  Qed.

  (** The integral of [m] on [[a, c)]. *)
  Lemma integral_const_piece (m a c : R) (p : a ≤ c)
    : integral lebesgue (fun x => m * rind (ico a c) x) = m * (c - a).
  Proof.
    pose proof (measurable_rind (ico a c) (measurable_ico a c)).
    rewrite (integral_scal lebesgue m (rind (ico a c))),
      (integral_rind lebesgue (ico a c) (measurable_ico a c)), (lebesgue_ico a c p).
    rewrite (to_real_of_real _ (sub_nonneg_of_le _ _ p)). reflexivity.
  Qed.

  (** * 2. Darboux sums and the Lebesgue integral *)

  Lemma lower_le_lebesgue (a b s : R) (hs : lower_sum f a b s)
    : s ≤ integral lebesgue (piece a b).
  Proof.
    induction hs as [a | a c b m s hac hm hs IH].
    - rewrite integral_piece_degenerate. exact (Rle_refl 0).
    - pose proof (lower_sum_le f c b s hs) as hcb.
      pose proof (measurable_rind (ico a c) (measurable_ico a c)).
      pose proof (integrable_rind lebesgue (ico a c) (measurable_ico a c)
                    (lebesgue_ico_finite a c)).
      rewrite (integral_piece_split a c b hac hcb), <- (integral_const_piece m a c hac).
      assert (l : integral lebesgue (fun x => m * rind (ico a c) x)
                  ≤ integral lebesgue (piece a c)).
      { refine (integral_mono lebesgue _ _ _). intros x. unfold piece.
        destruct (LEM (ico a c x) _) as [[lx ux] | n].
        - rewrite (rind_in (ico a c) x (lx, ux)).
          pose proof (hm x lx (Rlt_le_incl _ _ ux)). linarith.
        - rewrite (rind_out _ x n). assert (e : m * 0 = 0 * f x) by ring_paths.
          rewrite e. exact (Rle_refl _). }
      linarith.
  Qed.

  Lemma lebesgue_le_upper (a b S : R) (hS : upper_sum f a b S)
    : integral lebesgue (piece a b) ≤ S.
  Proof.
    induction hS as [a | a c b M S hac hM hS IH].
    - rewrite integral_piece_degenerate. exact (Rle_refl 0).
    - pose proof (upper_sum_le f c b S hS) as hcb.
      pose proof (measurable_rind (ico a c) (measurable_ico a c)).
      pose proof (integrable_rind lebesgue (ico a c) (measurable_ico a c)
                    (lebesgue_ico_finite a c)).
      rewrite (integral_piece_split a c b hac hcb), <- (integral_const_piece M a c hac).
      assert (l : integral lebesgue (piece a c)
                  ≤ integral lebesgue (fun x => M * rind (ico a c) x)).
      { refine (integral_mono lebesgue _ _ _). intros x. unfold piece.
        destruct (LEM (ico a c x) _) as [[lx ux] | n].
        - rewrite (rind_in (ico a c) x (lx, ux)).
          pose proof (hM x lx (Rlt_le_incl _ _ ux)). linarith.
        - rewrite (rind_out _ x n). assert (e : 0 * f x = M * 0) by ring_paths.
          rewrite e. exact (Rle_refl _). }
      linarith.
  Qed.

  Theorem lebesgue_riemann (a b : R) (pr : Riemann_integrable f a b)
    : RiemannInt f a b pr = integral lebesgue (piece a b).
  Proof.
    apply RiemannInt_unique. split.
    - exact (lower_le_lebesgue a b).
    - exact (lebesgue_le_upper a b).
  Qed.

  (** * 3. Closed intervals *)

  Theorem lebesgue_riemann_closed (a b : R) (hab : a ≤ b)
    : integral lebesgue (fun x => rind (closed_interval a b) x * f x)
      = integral lebesgue (piece a b).
  Proof.
    pose proof (measurable_rind (point b) (measurable_point b)).
    assert (z : lebesgue (point b) = 0) by exact (lebesgue_point b).
    pose proof (integrable_rind lebesgue (point b) (measurable_point b)
                  (transport (fun t => t <> infty) z^ (fun q => inl_ne_inr _ _ q))).
    rewrite (integral_ext _ (fun x => piece a b x + f b * rind (point b) x)).
    - rewrite (integral_plus lebesgue (piece a b) (fun x => f b * rind (point b) x)),
        (integral_scal lebesgue (f b) (rind (point b))),
        (integral_rind lebesgue (point b) (measurable_point b)), z, to_real_zero.
      ring_paths.
    - intros x. unfold piece.
      destruct (Rle_lt_dec b x) as [bx | xb].
      + destruct (Rle_lt_dec x b) as [xb' | bx'].
        * pose proof (Rle_antisym _ _ xb' bx) as e. destruct e.
          rewrite (rind_in (closed_interval a x) x (hab, Rle_refl x)),
            (rind_out (ico a x) x (fun r => Rlt_irrefl _ (snd r))),
            (rind_in (point x) x idpath).
          ring_paths.
        * rewrite (rind_out (closed_interval a b) x (fun r => Rlt_not_le _ _ bx' (snd r))),
            (rind_out (ico a b) x (fun r => Rlt_not_le _ _ (snd r) bx)),
            (rind_out (point b) x (fun r => Rlt_irrefl b (transport (fun t => b < t) r bx'))).
          ring_paths.
      + rewrite (rind_out (point b) x (fun r => Rlt_irrefl b (transport (fun t => t < b) r xb))).
        destruct (Rle_lt_dec a x) as [ax | xa].
        * rewrite (rind_in (closed_interval a b) x (ax, Rlt_le_incl _ _ xb)),
            (rind_in (ico a b) x (ax, xb)).
          ring_paths.
        * rewrite (rind_out (closed_interval a b) x (fun r => Rlt_not_le _ _ xa (fst r))),
            (rind_out (ico a b) x (fun r => Rlt_not_le _ _ xa (fst r))).
          ring_paths.
  Qed.

End LebesgueRiemann.
