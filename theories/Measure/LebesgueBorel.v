(** Lebesgue measure on the Borel subsets of the reals. Open rays
    [x < t] are unions of the closed rays [x ≤ t - 1 / (n + 1)], so open
    intervals are Carathéodory measurable for [lebesgue_outer]; an open
    subset is the union of the grid intervals inside it (RealGrid), so
    opens are, and since the Carathéodory measurable subsets form a
    σ-algebra, every Borel subset is. [lebesgue], the outer measure on
    the Borel σ-algebra [measurable_R], is a measure, and gives
    [[a, b]] and [(a, b)] the length [b - a].

    Original; Folland, *Real Analysis*, section 1.5 (Lebesgue measure on
    the Borel subsets, the measure of an interval), for the statements.

    Contents:
    1. Open rays and open intervals
    2. Open and Borel subsets
    3. Lebesgue measure
    4. The length of an interval

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CompleteLattice Subsets OrderedSquares Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space RealMetric CompactInterval.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated Borel IntervalLength
  OuterMeasure ExtendedReal ExtendedSup ExtendedSeries Measure Caratheodory
  CaratheodoryMeasure LebesgueOuter LebesgueInterval LebesgueHalfLine RealGrid.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.

Section Borel.

  Context `{HasTrChoice 0 nat}.

  #[local] Instance measurable_lebesgue_outer `{lem : ExcludedMiddle} `{ua : Univalence}
      : Measurable R := caratheodory lebesgue_outer.

  #[local] Instance issigmaalgebra_lebesgue_outer `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsSigmaAlgebra R
    := issigmaalgebra_caratheodory lebesgue_outer.

  (** * 1. Open rays and open intervals *)

  Definition half_line_lt (t : R) : R -> HProp := fun x => Build_HProp (x < t).

  Example half_line_lt_at (t x : R) : half_line_lt t x = Build_HProp (x < t) := idpath.

  Lemma caratheodory_half_line_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : R) : caratheodory lebesgue_outer (half_line_lt t).
  Proof.
    refine (measurable_ext (sup (fun n => half_line_le (t - / INR (S n)))) _ _ _
              (measurable_sup _ (fun n => caratheodory_half_line_le _))).
    - intros x w. strip_truncations. destruct w as [n le]. change (x ≤ t - / INR (S n)) in le.
      pose proof (Rinv_pos _ (INR_S_pos n)). change (x < t). linarith.
    - intros x lt. change (x < t) in lt.
      assert (pt : 0 < t - x) by linarith.
      pose proof (archimedes_inv (t - x) pt) as an. strip_truncations. destruct an as [n hn].
      refine (tr (n; _)). change (x ≤ t - / INR (S n)). linarith.
  Qed.

  Lemma caratheodory_open_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      (c d : R) : caratheodory lebesgue_outer (open_interval c d).
  Proof.
    refine (measurable_ext (half_line_gt c ⊓ half_line_lt d) _ _ _
              (measurable_meet _ _ (caratheodory_half_line c) (caratheodory_half_line_lt d))).
    - intros x w. exact (fst w, snd w).
    - intros x w. exact (fst w, snd w).
  Qed.

  (** * 2. Open and Borel subsets *)

  Lemma caratheodory_grid_piece `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) (i : nat)
    : caratheodory lebesgue_outer (grid_piece U i).
  Proof.
    destruct (LEM (subset (grid_interval i) U) _) as [s | ns].
    - refine (measurable_ext (grid_interval i) (grid_piece U i) _ _ _);
        [intros x g; exact (g, s) | intros x w; exact (fst w)
        | exact (caratheodory_open_interval _ _)].
    - refine (measurable_ext ⊥ (grid_piece U i) _ _ measurable_bot);
        [intros x e; exact (Empty_rec e) | intros x w; exact (Empty_rec (ns (snd w)))].
  Qed.

  Theorem caratheodory_open `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) (oU : is_open U) : caratheodory lebesgue_outer U.
  Proof.
    exact (measurable_ext (sup (grid_piece U)) U (subset_sup_grid_piece U)
             (open_sup_grid_piece U oU) (measurable_sup _ (caratheodory_grid_piece U))).
  Qed.

  Theorem caratheodory_borel `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) (bU : measurable_R U)
    : caratheodory lebesgue_outer U.
  Proof. exact (generated_least is_open caratheodory_open U bU). Qed.

  (** * 3. Lebesgue measure *)

  (** Lebesgue measure: the outer measure, a measure on the Borel subsets. *)
  Definition lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
      : (R -> HProp) -> ennreal := lebesgue_outer.

  Example lebesgue_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : R -> HProp) : lebesgue U = lebesgue_outer U := idpath.

  Global Instance ismeasure_lebesgue `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsMeasure (X := R) (H := measurable_R) lebesgue
    := ismeasure_sub _ _ _ caratheodory_borel (ismeasure_caratheodory lebesgue_outer).

  (** * 4. The length of an interval *)

  Theorem lebesgue_closed_interval `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (p : a ≤ b)
    : lebesgue (closed_interval a b) = of_real (b - a).
  Proof.
    rewrite (of_real_fin _ (sub_nonneg_of_le _ _ p)).
    exact (fst (lebesgue_outer_iff _ _ _) (outer_measure_interval a b p)).
  Qed.

  Lemma lebesgue_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : lebesgue (fun y => Build_HProp (y = x)) = 0.
  Proof. exact (fst (lebesgue_outer_iff _ 0 (Rle_refl 0)) (outer_measure_point x)). Qed.

  Theorem lebesgue_open_interval `{lem : ExcludedMiddle} `{ua : Univalence} (c d : R) (p : c ≤ d)
    : lebesgue (open_interval c d) = of_real (d - c).
  Proof.
    apply (antisymmetry (≤)); [exact (lebesgue_outer_interval c d p) |].
    rewrite <- (lebesgue_closed_interval c d p).
    pose (pt := fun t : R => fun y => Build_HProp (y = t)).
    transitivity (lebesgue (open_interval c d ⊔ (pt c ⊔ pt d))).
    - apply outer_mono. intros x [l u].
      destruct (Rle_lt_dec x c) as [xc | cx].
      + exact (tr (inr (tr (inl (Rle_antisym _ _ xc l))))).
      + destruct (Rle_lt_dec d x) as [dx | xd].
        * exact (tr (inr (tr (inr (Rle_antisym _ _ u dx))))).
        * exact (tr (inl (cx, xd))).
    - refine (transitivity (outer_join_le lebesgue_outer _ _) _).
      refine (transitivity (ennreal_plus_le_compat _ _ _ _ (reflexivity _)
                              (outer_join_le lebesgue_outer _ _)) _).
      change (lebesgue (open_interval c d) + (lebesgue (pt c) + lebesgue (pt d))
              ≤ lebesgue (open_interval c d)).
      rewrite (lebesgue_point c), (lebesgue_point d), ennreal_plus_zero_l,
        ennreal_plus_comm, ennreal_plus_zero_l.
      reflexivity.
  Qed.

End Borel.
