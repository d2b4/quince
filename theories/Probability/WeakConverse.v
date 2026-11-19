(** The converse of WeakDistribution: if the distribution functions of
    laws [Q n] on the reals converge to that of [Q0] at every point where
    the latter is continuous, the laws converge weakly
    ([distribution_weak_conv]). So the two definitions of convergence in
    distribution agree ([weak_conv_iff_distribution]), and for random
    variables convergence of [P (f n ≤ t)] at the continuity points of
    the limit gives convergence in distribution
    ([converges_in_distribution_of_cdf]).

    For a bounded continuous [g], two tails of [Q0] of mass below a
    small [τ] leave a bounded interval, on which [g] is uniformly
    continuous. A grid of continuity points of the limit's distribution
    function (MonotoneContinuity), one in each half-cell of a fine mesh,
    gives a step function (StepApprox) within [eps / 8] of [g] on the
    interval; its expectations converge, and the tails cost at most
    [eps / 8] each, under [Q n] for large [n] as under [Q0].

    Original; Avigad, Hölzl and Serafin, A formally verified proof of
    the central limit theorem, arXiv 1405.7012v3, section 4.1, pages 25
    and 26, the Portmanteau theorem, condition 1 giving condition 3,
    for the statement only. The paper goes from 1 to 3 through
    condition 2, by Skorohod's theorem; its "continuous step
    functions" (page 26) approximate an indicator, for condition 3
    giving condition 1 (WeakDistribution). The proof here approximates
    [g] by step functions with jumps at continuity points.

    Contents:
    1. A grid of continuity points
    2. A fine mesh
    3. Distribution functions give weak convergence
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders
 HPropLattice CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs MinMax Dist Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity LimitAlgebra UniformContinuity
  MonotoneContinuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Integrable.
From Quince.Probability Require Import ProbabilityMeasure RandomVariable LebesgueExpectation
  DistributionFunction StepApprox WeakConvergence WeakDistribution.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section WeakConverse.


  (** * 1. A grid of continuity points *)

  Section Grid.

    Context (Q0 : (R -> HProp) -> R) (p h : R) (hh : 0 < h).

    Lemma half_cell `{lem : ExcludedMiddle} `{ua : Univalence}
        (i : nat) : p + INR i * h < p + INR i * h + h / 2.
    Proof. linarith. Qed.

    (** A continuity point of the distribution function of [Q0] in the
        left half of the [i]-th cell [(p + i h, p + (i + 1) h)]. *)
    Definition continuity_grid `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0} (i : nat) : R
      := (monotone_continuity_point (distribution_function Q0) (distribution_mono Q0)
            _ _ (half_cell i)).1.

    Lemma grid_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0}
        (i : nat) : (p + INR i * h < continuity_grid i) * (continuity_grid i < p + INR i * h + h / 2).
    Proof. exact (fst (monotone_continuity_point _ _ _ _ (half_cell i)).2). Qed.

    Lemma grid_cont `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0}
        (i : nat) : continuity_pt (distribution_function Q0) (continuity_grid i).
    Proof. exact (snd (monotone_continuity_point _ _ _ _ (half_cell i)).2). Qed.

    Lemma INR_S_mult `{ua : Univalence} (i : nat) : INR (S i) * h = INR i * h + h.
    Proof.
      change (INR (S i)) with (1 + INR i). cring_paths.
    Qed.

    Lemma grid_lt `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0}
        (i : nat) : continuity_grid i < continuity_grid (S i).
    Proof.
      destruct (grid_bounds i). destruct (grid_bounds (S i)). rewrite INR_S_mult in *. linarith.
    Qed.

    Lemma grid_gap `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0}
        (i : nat) : continuity_grid (S i) - continuity_grid i < h + h / 2.
    Proof.
      destruct (grid_bounds i). destruct (grid_bounds (S i)). rewrite INR_S_mult in *. linarith.
    Qed.

    (** Over the first [n] cells, inside [[lo - 1, hi + 1]] where [g] has
        modulus [d] for [e], [g] moves by at most [e] across a cell. *)
    Lemma grid_modulus `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure Q0} (g : R -> R) (lo hi e d : R) (n : nat)
      (hd : modulus_upto g (lo - 1) (hi + 1) e d) (hlo : lo - 1 ≤ p)
      (hhi : p + INR n * h + h / 2 ≤ hi + 1) (hgap : h + h / 2 < d)
      (k : nat) (x : R) (hk : (k < n)%nat) (h1 : continuity_grid k < x) (h2 : x ≤ continuity_grid (S k))
      : Rdist (g x) (g (continuity_grid (S k))) ≤ e.
    Proof.
      destruct (grid_bounds k). destruct (grid_bounds (S k)). pose proof (grid_gap k).
      pose proof (Rmult_le_compat_r h _ _ (Rlt_le_incl _ _ hh) (INR_le _ _ hk)).
      pose proof (Rmult_le_pos _ _ (INR_nonneg k) (Rlt_le_incl _ _ hh)).
      apply Rlt_le_incl. apply hd; try linarith.
      apply Rdist_lt_of_bounds; linarith.
    Qed.

  End Grid.

  (** * 2. A fine mesh *)

  (** [L] is [n] cells of width [h], for some [h] below [d]. *)
  Lemma fine_mesh `{lem : ExcludedMiddle} `{ua : Univalence} (L d : R) (hL : 0 < L) (hd : 0 < d)
    : merely {n : nat & prod (prod (0 < L / INR n) (L / INR n < d)) (INR n * (L / INR n) = L)}.
  Proof.
    refine (Trunc_functor (-1) _ (archimedes_inv (d / L) (Rdiv_pos _ _ hd hL))).
    intros [N hN]. exists (S N). pose proof (INR_S_pos N).
    refine (_, _, _).
    - exact (Rdiv_pos _ _ hL X).
    - assert (0 < / INR (S N)) by (apply Rinv_pos; exact X).
      exact (Rmult_bound_lt L L _ d hL (Rle_refl L) (Rlt_le_incl _ _ X0) hN).
    - cfield_paths. exact (Rlt_neq _ X).
  Qed.

  (** * 3. Distribution functions give weak convergence *)

  Lemma left_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0} (tau : R) (ht : 0 < tau)
    : merely {lo : R & prod (lo ≤ 0) (distribution_function Q0 lo < tau)}.
  Proof.
    refine (Trunc_functor (-1) _ (distribution_lim_neg Q0 tau ht)). intros [N hN].
    exists (- INR N). pose proof (INR_nonneg N).
    destruct (Rdist_lt_bounds _ _ _ (hN N (leq_refl N))). split; linarith.
  Qed.

  Lemma right_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0} (tau : R) (ht : 0 < tau)
    : merely {hi : R & prod (0 ≤ hi) (1 - tau < distribution_function Q0 hi)}.
  Proof.
    refine (Trunc_functor (-1) _ (distribution_lim_pos Q0 tau ht)). intros [N hN].
    exists (INR N). pose proof (INR_nonneg N).
    destruct (Rdist_lt_bounds _ _ _ (hN N (leq_refl N))). split; linarith.
  Qed.

  (** [c u] is small when [u] is small against [c + 1]. *)
  Lemma scaled_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (c u e : R) (hc : 0 ≤ c) (hu : 0 ≤ u) (h : u < e / (c + 1)) : c * u < e.
  Proof. refine (Rmult_bound_lt (c + 1) c u e _ _ hu h); linarith. Qed.

  Theorem distribution_weak_conv `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    (hF : forall t, continuity_pt (distribution_function Q0) t
          -> Un_cv (fun n => distribution_function (Q n) t) (distribution_function Q0 t))
    : weak_conv Q Q0.
  Proof.
    intros g cg c bg eps he.
    assert (hc : 0 ≤ c) by exact (Rle_trans _ _ _ (Rabs_pos (g 0)) (bg 0)).
    (* [eps] is eight times [e]. *)
    pose proof (Rhalf_sum eps) as s1. pose proof (Rhalf_sum (eps / 2)) as s2.
    pose proof (Rhalf_sum (eps / 2 / 2)) as s3.
    set (e := eps / 2 / 2 / 2) in *. set (b := eps / 2 / 2) in *. set (a := eps / 2) in *.
    clearbody e b a. destruct s1, s2, s3.
    assert (pe : 0 < e) by linarith.
    assert (pX : 0 < e / (c + 1)) by (apply Rdiv_pos; linarith).
    set (X := e / (c + 1)) in *.
    assert (pt : 0 < X / 2) by linarith.
    (* Two tails, uniform continuity between them, and a fine mesh. *)
    refine (Trunc_rec _ (left_tail Q0 _ pt)). intros [lo [hlo0 hlo]].
    refine (Trunc_rec _ (right_tail Q0 _ pt)). intros [hi [hhi0 hhi]].
    refine (Trunc_rec _ (Heine_cor2 g (lo - 1) (hi + 1) (fun x _ _ => cg x) _ pe)).
    intros [d [pd hd]].
    assert (pd' : 0 < Rmin (d / 2) (/ 2)) by (apply Rmin_pos; linarith).
    assert (pL : 0 < hi - lo + 1) by linarith.
    refine (Trunc_rec _ (fine_mesh (hi - lo + 1) _ pL pd')). intros [n [[ph hhd] hn]].
    set (h := (hi - lo + 1) / INR n) in *. clearbody h.
    pose proof (Rmin_l (d / 2) (/ 2)). pose proof (Rmin_r (d / 2) (/ 2)).
    assert (hnh1 : INR n * h ≤ hi - lo + 1) by (rewrite hn; exact (Rle_refl _)).
    assert (hnh2 : hi - lo + 1 ≤ INR n * h) by (rewrite hn; exact (Rle_refl _)).
    (* The grid of continuity points. *)
    pose proof (grid_modulus Q0 (lo - h) h ph g lo hi e d n hd
                  ltac:(linarith) ltac:(linarith) ltac:(linarith)) as hmod.
    pose proof (fun k => hF _ (grid_cont Q0 (lo - h) h ph k)) as hFs.
    pose proof (grid_bounds Q0 (lo - h) h ph 0) as [_ hs0].
    pose proof (grid_bounds Q0 (lo - h) h ph n) as [hsn _].
    pose proof (grid_lt Q0 (lo - h) h ph) as hlt.
    set (s := continuity_grid Q0 (lo - h) h ph) in *. clearbody s.
    change (INR 0) with (0 : R) in hs0.
    assert (hs0' : s 0%nat < lo) by linarith. assert (hsn' : hi < s n) by linarith.
    pose proof (distribution_mono Q0 _ _ (Rlt_le_incl _ _ hs0')).
    pose proof (distribution_mono Q0 _ _ (Rlt_le_incl _ _ hsn')).
    pose proof (distribution_le_one Q0 (s n)). pose proof (distribution_nonneg Q0 (s 0%nat)).
    pose proof (measurable_continuous_R g cg) as mg.
    pose proof (fun m => integrable_bounded (Q m) g c bg). pose proof (integrable_bounded Q0 g c bg).
    pose proof (expectation_step_fn_close g s hlt Q0 e c (Rlt_le_incl _ _ pe) bg n hmod) as B3.
    (* Convergence on the grid. *)
    refine (Trunc_rec _ (step_fn_conv g s Q Q0 hFs n e pe)). intros [M3 h3].
    refine (Trunc_rec _ (hFs 0%nat _ pt)). intros [M4 h4].
    refine (Trunc_rec _ (hFs n _ pt)). intros [M5 h5].
    refine (tr (nat_max M3 (nat_max M4 M5); fun m hm => _)).
    pose proof (expectation_step_fn_close g s hlt (Q m) e c (Rlt_le_incl _ _ pe) bg n hmod) as B1.
    destruct (Rdist_lt_bounds _ _ _
      (h4 m (leq_trans (leq_trans (leq_nat_max_l M4 M5) (leq_nat_max_r M3 _)) hm))) as [l4 u4].
    destruct (Rdist_lt_bounds _ _ _
      (h5 m (leq_trans (leq_trans (leq_nat_max_r M4 M5) (leq_nat_max_r M3 _)) hm))) as [l5 u5].
    pose proof (h3 m (leq_trans (leq_nat_max_l M3 _) hm)) as B2.
    pose proof (distribution_le_one (Q m) (s n)). pose proof (distribution_nonneg (Q m) (s 0%nat)).
    (* The four tail terms. *)
    pose proof (scaled_small c (distribution_function (Q m) (s 0%nat)) e hc ltac:(linarith)
                  ltac:(unfold X in *; linarith)).
    pose proof (scaled_small c (1 - distribution_function (Q m) (s n)) e hc ltac:(linarith)
                  ltac:(unfold X in *; linarith)).
    pose proof (scaled_small c (distribution_function Q0 (s 0%nat)) e hc ltac:(linarith)
                  ltac:(unfold X in *; linarith)).
    pose proof (scaled_small c (1 - distribution_function Q0 (s n)) e hc ltac:(linarith)
                  ltac:(unfold X in *; linarith)).
    pose proof (Rdist_tri (expectation (Q m) g) (expectation Q0 g) (expectation (Q m) (step_fn g s n))).
    pose proof (Rdist_tri (expectation (Q m) (step_fn g s n)) (expectation Q0 g)
                  (expectation Q0 (step_fn g s n))).
    rewrite (Rdist_sym (expectation Q0 (step_fn g s n)) (expectation Q0 g)) in *.
    linarith.
  Qed.

  Corollary weak_conv_iff_distribution `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q : nat -> (R -> HProp) -> R)
    `{forall n, IsProbabilityMeasure (Q n)} (Q0 : (R -> HProp) -> R) `{!IsProbabilityMeasure Q0}
    : weak_conv Q Q0
      <-> (forall t, continuity_pt (distribution_function Q0) t
           -> Un_cv (fun n => distribution_function (Q n) t) (distribution_function Q0 t)).
  Proof.
    split.
    - exact (weak_conv_distribution Q Q0).
    - exact (distribution_weak_conv Q Q0).
  Qed.

  Corollary converges_in_distribution_of_cdf `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P} (f : nat -> X -> R)
    `{forall n, IsMeasurableMap (f n)} (f0 : X -> R) `{!IsMeasurableMap f0}
    (hF : forall t, continuity_pt (distribution_function (law P f0)) t
          -> Un_cv (fun n => P (fun x => Build_HProp (f n x ≤ t)))
               (P (fun x => Build_HProp (f0 x ≤ t))))
    : converges_in_distribution P f f0.
  Proof. exact (distribution_weak_conv (fun n => law P (f n)) (law P f0) hF). Qed.

End WeakConverse.

(** * 4. Examples *)

Example grid_first_cell `{lem : ExcludedMiddle} `{ua : Univalence} (Q0 : (R -> HProp) -> R)
  `{!IsProbabilityMeasure Q0}
  : (0 < continuity_grid Q0 0 1 Rlt_0_1 0) * (continuity_grid Q0 0 1 Rlt_0_1 0 < / 2).
Proof.
  destruct (grid_bounds Q0 0 1 Rlt_0_1 0) as [l u]. change (INR 0) with (0 : R) in l, u.
  split; linarith.
Qed.

Example weak_conv_const `{lem : ExcludedMiddle} `{ua : Univalence} (Q0 : (R -> HProp) -> R)
  `{!IsProbabilityMeasure Q0}
  : weak_conv (fun _ => Q0) Q0
  := distribution_weak_conv (fun _ => Q0) Q0 (fun t _ => Un_cv_const _).
