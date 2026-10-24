(** The integral of a continuous function over a box in [R]ⁿ⁺¹ as an
    iterated integral. For [f] continuous on [Fin n.+1 -> R] with the
    sup metric, each section [s ↦ f (vec_snoc (y, s))] is continuous,
    since [s ↦ vec_snoc (y, s)] does not increase distances; [f] is
    bounded on a box, the image of a compact box being compact, and
    measurable (VecGrid), so [f] times the box's indicator is integrable.
    The indicator of a box at [vec_snoc (y, t)] is the product of the
    indicators of the first [n] sides at [y] and of the last side at
    [t], so IteratedVec's [integral_lebesgue_vec_S] and section 13's
    agreement of the Lebesgue and Riemann integrals of a continuous
    function on [[a, b]] give the integral over the box as the integral
    over [R]ⁿ of the Riemann integral along the last side. Example: the
    indicator of a box in [R]¹ along [vec_snoc].

    Original; Lebl, *Basic Analysis II*, version 6.3, Theorem 10.2.3
    (Fubini version B) and the corollary after it, p. 106, for the
    statement, which Lebl gives for the Riemann integral on rectangles;
    here the integral over the box is the Lebesgue integral.

    Contents:
    1. Sections along the last coordinate
    2. Integrability on a box
    3. The integral over a box
    4. Examples

    Layer: Measure.
    Dependencies: IteratedVec, LebesgueVec, VecGrid, VecSigma,
    LebesgueContinuous, LebesgueRiemann, LebesgueBorel, IndicatorReal,
    IntegralLinear, Integrable, Measure, MeasurableReal, MeasurableMap,
    Borel, SigmaAlgebra, ExtendedReal, ExtendedSeries; Topology Space, Metric, MetricLimit,
    RealMetric, SupMetric, Compact, MetricCompact, CompactInterval,
    CompactBox; Analysis Continuity, Integral, IntegralContinuous;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, Dist; Combinatorics FiniteTypes; Hierarchy Fin, Operations,
    Notations, Orders, Subsets, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders Subsets Projective.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Integral IntegralContinuous.
From Quince.Topology Require Import Space Metric MetricLimit RealMetric SupMetric Compact MetricCompact
  CompactInterval CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries MeasurableReal
  Measure Integrable IntegralLinear IndicatorReal LebesgueBorel LebesgueRiemann
  LebesgueContinuous VecSigma VecGrid LebesgueVec IteratedVec.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Instance open_vec (n : nat) : Open (Fin n -> R) := open_metric sup_dist.

Section BoxContinuous.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. Sections along the last coordinate *)

  Lemma continuous_snoc_last (n : nat) (y : Fin n -> R)
    : IsContinuous (fun s : R => vec_snoc (y, s)).
  Proof.
    apply (continuous_of_continuous_at Rdist). intro t.
    apply (snd (continuous_at_metric_iff Rdist sup_dist _ t)).
    intros e pe. refine (tr (e; (pe, fun q hq => _))).
    refine (Rle_lt_trans _ _ _ (sup_dist_le _ _ (Rdist t q) (Rdist_pos t q) _) hq).
    intros [i | []]; cbn.
    - rewrite Rdist_eq. exact (Rdist_pos t q).
    - exact (Rle_refl _).
  Qed.

  Lemma continuous_last (n : nat) (f : (Fin n.+1 -> R) -> R) `{!IsContinuous f}
    (y : Fin n -> R) (t : R)
    : continuity_pt (fun s => f (vec_snoc (y, s))) t.
  Proof.
    pose proof (continuous_snoc_last n y).
    exact (snd (continuity_iff _) (continuous_compose (fun s => vec_snoc (y, s)) f) t).
  Qed.

  (** * 2. Integrability on a box *)

  Lemma bounded_box_continuous (n : nat) (f : (Fin n -> R) -> R) `{!IsContinuous f}
    (a b : Fin n -> R)
    : merely {B : R & forall x, vec_box a b x -> Rabs (f x) ≤ B}.
  Proof.
    pose proof (compact_bounded Rdist _ (compact_image f _ (compact_box n a b)) 0) as h.
    strip_truncations. destruct h as [M hM]. refine (tr (M; fun x bx => _)).
    pose proof (hM (f x) (tr (x; (bx, idpath)))) as d.
    change (Rdist 0 (f x) < M) in d. rewrite Rdist_sym in d. unfold Rdist in d.
    refine (Rlt_le_incl _ _ (transport (fun z => Rabs z < M) _ d)). ring_paths.
  Qed.

  Lemma integrable_box_continuous (n : nat) (f : (Fin n -> R) -> R) `{!IsContinuous f}
    (a b : Fin n -> R) (hab : forall i, a i ≤ b i)
    : IsIntegrable (lebesgue_vec n) (fun x => rind (vec_box a b) x * f x).
  Proof.
    pose proof (measurable_vec_continuous n f).
    assert (fin : lebesgue_vec n (vec_box a b) <> infty).
    { rewrite (lebesgue_vec_box n a b hab). exact (of_real_ne_infty _). }
    snapply Build_IsIntegrable.
    - pose proof (measurable_rind (vec_box a b) (measurable_vec_box n a b)). exact _.
    - pose proof (bounded_box_continuous n f a b) as h. strip_truncations. destruct h as [B hB].
      pose proof (integrable_rind_mult (lebesgue_vec n) _ (measurable_vec_box n a b) fin f B hB)
        as I.
      exact (@integrable_finite _ _ _ _ _ _ I).
  Qed.

  (** * 3. The integral over a box *)

  Lemma rind_box_snoc (n : nat) (a b : Fin n.+1 -> R) (y : Fin n -> R) (t : R)
    : rind (vec_box a b) (vec_snoc (y, t))
      = rind (vec_box (vec_init a) (vec_init b)) y
        * rind (closed_interval (a (inr tt)) (b (inr tt))) t.
  Proof.
    destruct (LEM (vec_box (vec_init a) (vec_init b) y) _) as [p | p];
      destruct (LEM (closed_interval (a (inr tt)) (b (inr tt)) t) _) as [q | q].
    - rewrite (rind_in _ _ p), (rind_in _ _ q), (rind_in (vec_box a b)); [ring_paths |].
      intros [i | []]; [exact (p i) | exact q].
    - rewrite (rind_out _ _ q), (rind_out (vec_box a b)); [ring_paths |].
      intro h. exact (q (h (inr tt))).
    - rewrite (rind_out _ _ p), (rind_out (vec_box a b)); [ring_paths |].
      intro h. exact (p (fun i => h (inl i))).
    - rewrite (rind_out _ _ p), (rind_out (vec_box a b)); [ring_paths |].
      intro h. exact (p (fun i => h (inl i))).
  Qed.

  (** Lebl's Theorem 10.2.3, one coordinate at a time: the integral over
      a box in [R]ⁿ⁺¹ is the integral over [R]ⁿ of the Riemann integral
      along the last side. *)
  Theorem integral_box_continuous_S (n : nat) (f : (Fin n.+1 -> R) -> R) `{!IsContinuous f}
    (a b : Fin n.+1 -> R) (hab : forall i, a i ≤ b i)
    : integral (lebesgue_vec n.+1) (fun x => rind (vec_box a b) x * f x)
      = integral (lebesgue_vec n)
          (fun y => rind (vec_box (vec_init a) (vec_init b)) y
                    * RiemannInt (fun s => f (vec_snoc (y, s))) (a (inr tt)) (b (inr tt))
                        (continuity_implies_RiemannInt _ _ _ (hab (inr tt))
                           (fun s _ _ => continuous_last n f y s))).
  Proof.
    pose proof (integrable_box_continuous n.+1 f a b hab) as I.
    refine (integral_lebesgue_vec_S n _ @ _).
    apply (ap (integral (lebesgue_vec n))). apply path_forall. intros y.
    rewrite (lebesgue_riemann_continuous _ (continuous_last n f y) _ _ (hab (inr tt))).
    pose proof (@borel_continuous_R _ _ (iscontinuous_of_pt _ (continuous_last n f y))).
    rewrite <- (lebesgue_riemann_closed _ (locally_bounded_continuous _ (continuous_last n f y))
                  _ _ (hab (inr tt))).
    pose proof (measurable_rind (closed_interval (a (inr tt)) (b (inr tt)))
                  (borel_closed_interval _ _)).
    rewrite <- integral_scal; [| exact _ | exact _].
    apply LebesgueRiemann.integral_ext. intros t. rewrite rind_box_snoc. ring_paths.
  Qed.

End BoxContinuous.

(** * 4. Examples *)

Example rind_box_snoc_zero `{Univalence} `{ExcludedMiddle} (a b : Fin 1 -> R) (y : Fin 0 -> R)
  (t : R)
  : rind (vec_box a b) (vec_snoc (y, t)) = rind (closed_interval (a (inr tt)) (b (inr tt))) t.
Proof.
  rewrite rind_box_snoc, (rind_in _ y (fun i => Empty_rec i)). ring_paths.
Qed.
