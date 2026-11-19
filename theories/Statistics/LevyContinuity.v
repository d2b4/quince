(** Lévy's continuity theorem: if the characteristic functions of
    probability measures [Qₙ] on [R] converge pointwise to that of a
    probability measure [Q₀], then [Qₙ] converges weakly to [Q₀]
    ([levy_continuity]); with [char_fn_weak], the two are equivalent
    ([levy_continuity_iff]).

    The route is the outline of Avigad, Hölzl and Serafin. The [Qₙ] are
    tight (Statistics/CharFnTight). For a tight sequence, Helly's
    selection theorem gives a subsequence whose distribution functions
    converge to a monotone, right-continuous [G] at its continuity
    points; tightness gives [G] the limits [0] and [1] at [∓∞]
    ([cdf_limit_tail_neg], [cdf_limit_tail_pos]), so [G] is the
    distribution function of a law (Statistics/QuantileLaw), and the
    subsequence converges weakly to that law ([tight_subseq]). Along any
    subsequence of [Qₙ], a further subsequence so converges to some
    [Q']; its characteristic functions converge both to that of [Q']
    and to that of [Q₀], so the two agree, and Lévy's uniqueness theorem
    makes the distribution functions of [Q'] and [Q₀] equal. So at each
    continuity point of [F₀] every subsequence of [Fₙ(t)] has a further
    subsequence converging to [F₀(t)], and Analysis/SubsequenceLimit
    gives [Fₙ(t) → F₀(t)], which is weak convergence by
    Probability/WeakConverse.

    Original. Avigad, Hölzl and Serafin, "A formally verified proof of
    the central limit theorem", arXiv 1405.7012v3, section 4.4, p. 30
    (the six-step outline of the proof) and p. 31
    ([tight_imp_convergent_subsubsequence]), for the route and the
    statements.

    Contents:
    1. Tails of a distribution function
    2. The limit of a tight sequence of distribution functions
    3. Tight sequences have weakly convergent subsequences
    4. Lévy's continuity theorem
    5. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Abs AbsTriangle
  Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Complex LimitOrder MonotoneSubsequence
  MonotoneContinuity SubsequenceLimit.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal MeasureMonotone.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable UnitUniform
  DistributionFunction WeakConvergence WeakConverse Slutsky.
From Quince.Statistics Require Import CharacteristicFunction LevyUniqueness HellySelection
  QuantileLaw CharFnTight.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section LevyContinuity.


  (** * 1. Tails of a distribution function *)

  (** Below [-M], the distribution function is at most the mass beyond [M]. *)
  Lemma left_tail_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (M c : R)
    (hc : c < - M)
    : distribution_function Q c ≤ Q (level_gt (fun x => Rabs x) M).
  Proof.
    refine (measure_mono Q _ _ (measurable_real_le idmap c) (measurable_abs_gt idmap _ M) _).
    intros x hx. change (x ≤ c) in hx. change (M < Rabs x).
    pose proof (Rabs_opp_le x). linarith.
  Qed.

  (** Above [M], one less the distribution function is at most the mass beyond [M]. *)
  Lemma right_tail_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : (R -> HProp) -> R) `{!IsProbabilityMeasure Q} (M c : R)
    (hc : M < c)
    : 1 - distribution_function Q c ≤ Q (level_gt (fun x => Rabs x) M).
  Proof.
    pose proof (measurable_real_le idmap c) as m.
    change (distribution_function Q c) with (Q (Subsets.preimage idmap (ray_le c))).
    rewrite <- (prob_compl Q _ m).
    refine (measure_mono Q _ _ (measurable_compl _ m) (measurable_abs_gt idmap _ M) _).
    intros x hx. change (~ (x ≤ c)) in hx. change (M < Rabs x).
    destruct (Rle_lt_dec x c) as [l | l]; [destruct (hx l) |].
    pose proof (Rle_abs x). linarith.
  Qed.

  (** * 2. The limit of a tight sequence of distribution functions *)

  Section CdfLimit.

    Context (Q : nat -> (R -> HProp) -> R).

    Lemma cdf_limit_ge `{lem : ExcludedMiddle} `{ua : Univalence}
        (G : R -> R) (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        (c t : R) (hc : continuity_pt G c) (p : c ≤ t) (b : R)
      (hb : forall k, b ≤ distribution_function (Q k) c)
      : b ≤ G t.
    Proof. exact (Rle_trans _ _ _ (Un_cv_ge_const _ _ _ (hconv c hc) hb) (hm _ _ p)). Qed.

    Lemma cdf_limit_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (G : R -> R) (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        (c t : R) (hc : continuity_pt G c) (p : t ≤ c) (b : R)
      (hb : forall k, distribution_function (Q k) c ≤ b)
      : G t ≤ b.
    Proof. exact (Rle_trans _ _ _ (hm _ _ p) (Un_cv_le_const _ _ _ (hconv c hc) hb)). Qed.

    Lemma cdf_limit_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        `{H : forall n, IsProbabilityMeasure (Q n)} (G : R -> R)
        (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        (t : R) : 0 ≤ G t.
    Proof.
      destruct (monotone_continuity_point G hm (t - 1) t ltac:(linarith)) as [c [[_ q] hc]].
      exact (cdf_limit_ge G hm hconv c t hc (Rlt_le_incl _ _ q) 0 (fun k => distribution_nonneg (Q k) c)).
    Qed.

    Lemma cdf_limit_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
        `{H : forall n, IsProbabilityMeasure (Q n)} (G : R -> R)
        (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        (t : R) : G t ≤ 1.
    Proof.
      destruct (monotone_continuity_point G hm t (t + 1) ltac:(linarith)) as [c [[q _] hc]].
      exact (cdf_limit_le G hm hconv c t hc (Rlt_le_incl _ _ q) 1 (fun k => distribution_le_one (Q k) c)).
    Qed.

    (** No mass escapes to [-∞]: past [-(M + 1)], a continuity point
        below [-M] bounds [G] by the uniform tail. *)
    Lemma cdf_limit_tail_neg `{lem : ExcludedMiddle} `{ua : Univalence}
        `{H : forall n, IsProbabilityMeasure (Q n)} (ht : tight Q) (G : R -> R)
        (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        : Un_cv (fun n => G (- INR n)) 0.
    Proof.
      intros eps he. assert (he2 : 0 < eps / 2) by linarith.
      pose proof (ht _ he2) as t. strip_truncations. destruct t as [M hM].
      pose proof (archimedes (M + 1)) as a. strip_truncations. destruct a as [N hN].
      refine (tr (N; fun n hn => _)). pose proof (INR_le _ _ hn).
      destruct (monotone_continuity_point G hm (- INR n) (- INR n + 1) ltac:(linarith))
        as [c [[q1 q2] hc]].
      assert (hcM : c < - M) by linarith.
      pose proof (cdf_limit_le G hm hconv c (- INR n) hc (Rlt_le_incl _ _ q1) (eps / 2)
                    (fun k => Rlt_le_incl _ _
                                (Rle_lt_trans _ _ _ (left_tail_le (Q k) M c hcM) (hM k)))).
      pose proof (cdf_limit_nonneg G hm hconv (- INR n)).
      apply Rdist_lt_of_bounds; linarith.
    Qed.

    (** No mass escapes to [+∞]. *)
    Lemma cdf_limit_tail_pos `{lem : ExcludedMiddle} `{ua : Univalence}
        `{H : forall n, IsProbabilityMeasure (Q n)} (ht : tight Q) (G : R -> R)
        (hm : forall s t, s ≤ t -> G s ≤ G t)
        (hconv : forall t, continuity_pt G t
                 -> Un_cv (fun k => distribution_function (Q k) t) (G t))
        : Un_cv (fun n => G (INR n)) 1.
    Proof.
      intros eps he. assert (he2 : 0 < eps / 2) by linarith.
      pose proof (ht _ he2) as t. strip_truncations. destruct t as [M hM].
      pose proof (archimedes (M + 1)) as a. strip_truncations. destruct a as [N hN].
      refine (tr (N; fun n hn => _)). pose proof (INR_le _ _ hn).
      destruct (monotone_continuity_point G hm (INR n - 1) (INR n) ltac:(linarith))
        as [c [[q1 q2] hc]].
      assert (hcM : M < c) by linarith.
      pose proof (cdf_limit_ge G hm hconv c (INR n) hc (Rlt_le_incl _ _ q2) (1 - eps / 2)
                    (fun k => ltac:(pose proof (Rle_lt_trans _ _ _ (right_tail_le (Q k) M c hcM)
                                                  (hM k)); linarith))).
      pose proof (cdf_limit_le_one G hm hconv (INR n)).
      apply Rdist_lt_of_bounds; linarith.
    Qed.

  End CdfLimit.

  (** Right-continuity in Helly's ε–δ form gives it along [t + 1/(n+1)],
      the form Statistics/QuantileLaw takes. *)
  Lemma right_continuous_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (hm : forall s t, s ≤ t -> G s ≤ G t)
    (hr : forall t e, 0 < e
          -> merely {d : R & (0 < d) * forall s, t ≤ s -> s < t + d -> G s < G t + e}%type)
    (t : R)
    : Un_cv (fun n => G (t + / INR (S n))) (G t).
  Proof.
    intros eps he. pose proof (hr t eps he) as r. strip_truncations. destruct r as [d [hd hs]].
    pose proof (archimedes_inv d hd) as a. strip_truncations. destruct a as [N hN].
    refine (tr (N; fun n hn => _)).
    pose proof (Rinv_pos _ (INR_S_pos n)) as p.
    pose proof (Rinv_le_contravar _ _ (INR_S_pos N) (INR_le _ _ (leq_succ hn))) as q.
    pose proof (hs (t + / INR (S n)) ltac:(linarith) ltac:(linarith)).
    pose proof (hm t (t + / INR (S n)) ltac:(linarith)).
    apply Rdist_lt_of_bounds; linarith.
  Qed.

  (** * 3. Tight sequences have weakly convergent subsequences *)

  Theorem tight_subseq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (ht : tight Q)
    : {ψ : nat -> nat & increasing_index ψ * {Q' : (R -> HProp) -> R &
        {_ : IsProbabilityMeasure Q' & weak_conv (fun k => Q (ψ k)) Q'}}}%type.
  Proof.
    assert (hb : forall n t, Rabs (distribution_function (Q n) t) ≤ 1).
    { intros n t. pose proof (distribution_nonneg (Q n) t).
      pose proof (distribution_le_one (Q n) t). apply Rabs_le; linarith. }
    destruct (helly_selection (fun n => distribution_function (Q n)) 1
                (fun n => distribution_mono (Q n)) hb) as [ψ [hψ [G [[[gm _] gr] gc]]]].
    assert (htψ : tight (fun k => Q (ψ k))).
    { intros eps he. pose proof (ht eps he) as t. strip_truncations. destruct t as [M hM].
      exact (tr (M; fun k => hM (ψ k))). }
    pose (hr := right_continuous_seq G gm gr).
    pose (hlo := cdf_limit_tail_neg _ htψ G gm gc).
    pose (hhi := cdf_limit_tail_pos _ htψ G gm gc).
    pose (Q' := law unit_uniform (quantile G gm hlo hhi)).
    exists ψ. refine (hψ, _). exists Q'.
    exists (isprobabilitymeasure_quantile_law G gm hr hlo hhi).
    pose proof (isprobabilitymeasure_quantile_law G gm hr hlo hhi) as pQ.
    refine (snd (weak_conv_iff_distribution _ Q') _).
    assert (e : distribution_function Q' = G).
    { apply path_forall. exact (quantile_law_distribution G gm hr hlo hhi). }
    rewrite e. exact gc.
  Qed.

  (** * 4. Lévy's continuity theorem *)

  Theorem levy_continuity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (hc : forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t))
                    * Un_cv (fun n => Im (char_fn (Q n) t)) (Im (char_fn Q0 t)))
    : weak_conv Q Q0.
  Proof.
    pose proof (tight_of_char_fn Q Q0 (fun t => fst (hc t))) as ht.
    refine (snd (weak_conv_iff_distribution Q Q0) _). intros t ct.
    apply Un_cv_of_subseq. intros φ hφ.
    assert (htφ : tight (fun k => Q (φ k))).
    { intros eps he. pose proof (ht eps he) as m. strip_truncations. destruct m as [M hM].
      exact (tr (M; fun k => hM (φ k))). }
    destruct (tight_subseq _ htφ) as [ψ [hψ [Q' [pQ' w]]]].
    refine (tr (ψ; (hψ, _))).
    pose proof (increasing_index_ge _ (increasing_index_compose _ _ hφ hψ)) as hge.
    (* The limit [Q'] has the characteristic function of [Q0]. *)
    assert (ec : forall s, char_fn Q' s = char_fn Q0 s).
    { intros s. destruct (char_fn_weak _ _ w s) as [r i]. apply path_C.
      - exact (UL_sequence _ _ _ r (Un_cv_subseq _ _ _ hge (fst (hc s)))).
      - exact (UL_sequence _ _ _ i (Un_cv_subseq _ _ _ hge (snd (hc s)))). }
    assert (e : distribution_function Q' = distribution_function Q0).
    { apply path_forall. exact (levy_uniqueness Q' Q0 ec). }
    pose proof (fst (weak_conv_iff_distribution _ Q') w t) as k. rewrite e in k. exact (k ct).
  Qed.

  Corollary levy_continuity_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    : weak_conv Q Q0
      <-> (forall t, Un_cv (fun n => Re (char_fn (Q n) t)) (Re (char_fn Q0 t))
                     * Un_cv (fun n => Im (char_fn (Q n) t)) (Im (char_fn Q0 t))).
  Proof.
    split.
    - exact (char_fn_weak Q Q0).
    - exact (levy_continuity Q Q0).
  Qed.

End LevyContinuity.

(** * 5. Examples *)

(** A constant sequence converges weakly to its own value. *)
Example levy_continuity_constant `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
  : weak_conv (fun _ => Q0) Q0.
Proof. exact (levy_continuity (fun _ => Q0) Q0 (fun t => (Un_cv_const _, Un_cv_const _))). Qed.
