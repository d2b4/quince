(** Half-open intervals and points under Lebesgue measure. The interval
    [[a, c)] is Borel, the set where [a ≤ x] and [x < c], and its
    Lebesgue measure is [c - a], since it lies between [(a, c)] and
    [[a, c]] (LebesgueBorel); it is finite for all [a], [c]. For
    [a ≤ c ≤ b] the indicator of [[a, b)] is the sum of those of [[a, c)]
    and [[c, b)]. A point is Borel, as the interval [[t, t]].

    Original; Folland, *Real Analysis*, section 1.5, for the statements.

    Contents:
    1. Half-open intervals
    2. Points

    Layer: Measure.
    Dependencies: IndicatorReal, IntegralScaling, LebesgueBorel,
    LebesgueOuter, Caratheodory, IntervalLength, MeasurableReal, Borel,
    MeasurableMap, SigmaAlgebra, ExtendedReal, ExtendedSeries; Topology
    RealMetric, CompactInterval; Reals Axioms, Derived, Ring, Order,
    Inequalities, MinMax; Hierarchy Operations, Notations, Orders,
    HPropLattice, Subsets; HoTT Basics, Types, ExcludedMiddle,
  Hierarchy/Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice
 Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Topology Require Import RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel IntervalLength ExtendedReal ExtendedSeries
  Caratheodory LebesgueOuter LebesgueBorel MeasurableReal IntegralScaling IndicatorReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Intervals.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** * 1. Half-open intervals *)

  Definition ico (a c : R) : R -> HProp := fun x => Build_HProp ((a ≤ x) * (x < c)).

  Example ico_at (a c x : R) : ico a c x = Build_HProp ((a ≤ x) * (x < c)) := idpath.

  Lemma measurable_ico (a c : R) : measurable_R (ico a c).
  Proof.
    refine (measurable_ext (complement (level_lt idmap a) ⊓ level_lt idmap c) _ _ _
              (measurable_meet _ _ (measurable_compl _ (measurable_real_lt idmap a))
                 (measurable_real_lt idmap c))).
    - intros x [p q]. split; [| exact q].
      destruct (Rle_lt_dec a x) as [l | l]; [exact l | exact (Empty_rec (p l))].
    - intros x [p q]. split; [| exact q]. intros r. exact (Rlt_not_le _ _ r p).
  Qed.

  Lemma lebesgue_ico (a c : R) (p : a ≤ c) : lebesgue (ico a c) = of_real (c - a).
  Proof.
    apply (antisymmetry (≤)).
    - rewrite <- (lebesgue_closed_interval a c p). apply outer_mono.
      intros x [l u]. exact (l, Rlt_le_incl _ _ u).
    - rewrite <- (lebesgue_open_interval a c p). apply outer_mono.
      intros x [l u]. exact (Rlt_le_incl _ _ l, u).
  Qed.

  Lemma lebesgue_ico_finite (a c : R) : lebesgue (ico a c) <> infty.
  Proof.
    refine (finite_le _ (lebesgue (ico a (Rmax a c))) _ _).
    - apply outer_mono. intros x [l u]. exact (l, Rlt_le_trans _ _ _ u (Rmax_r _ _)).
    - rewrite (lebesgue_ico a _ (Rmax_l _ _)). unfold of_real.
      destruct (Rle_lt_dec _ 0); intros q; exact (inl_ne_inr _ _ q).
  Qed.

  Lemma rind_ico_split (a c b x : R) (p : a ≤ c) (q : c ≤ b)
    : rind (ico a b) x = rind (ico a c) x + rind (ico c b) x.
  Proof.
    destruct (Rle_lt_dec a x) as [ax | xa].
    2: { rewrite !rind_out; [ring_paths | ..]; intros [l _]; exact (Rlt_not_le _ _ xa l)
         || exact (Rlt_not_le _ _ (Rlt_le_trans _ _ _ xa p) l). }
    destruct (Rle_lt_dec c x) as [cx | xc].
    - destruct (Rle_lt_dec b x) as [bx | xb].
      + rewrite !rind_out; [ring_paths | ..]; intros [_ u].
        * exact (Rlt_not_le _ _ u bx).
        * exact (Rlt_not_le _ _ u cx).
        * exact (Rlt_not_le _ _ u bx).
      + rewrite (rind_in (ico a b) x (ax, xb)), (rind_out (ico a c) x (fun r => Rlt_not_le _ _ (snd r) cx)),
          (rind_in (ico c b) x (cx, xb)).
        ring_paths.
    - rewrite (rind_in (ico a b) x (ax, Rlt_le_trans _ _ _ xc q)), (rind_in (ico a c) x (ax, xc)),
        (rind_out (ico c b) x (fun r => Rlt_not_le _ _ xc (fst r))).
      ring_paths.
  Qed.


  (** * 2. Points *)

  Definition point (t : R) : R -> HProp := fun y => Build_HProp (y = t).

  Example point_at (t y : R) : point t y = Build_HProp (y = t) := idpath.

  Lemma measurable_point (t : R) : measurable_R (point t).
  Proof.
    refine (measurable_ext (closed_interval t t) _ _ _ (borel_closed_interval t t)).
    - intros y [l u]. exact (Rle_antisym _ _ u l).
    - intros y p. change (y = t) in p.
      exact (transport (closed_interval t t) p^ (Rle_refl t, Rle_refl t)).
  Qed.


End Intervals.
