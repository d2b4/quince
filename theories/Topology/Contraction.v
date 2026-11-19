(** Contractions and the Banach fixed-point theorem. A map [f] on a
    metric space is a contraction with constant [k]
    ([IsContraction d k f]) when [0 ≤ k < 1] and [f] shrinks every
    distance by the factor [k]. Its iterates from any point form a
    Cauchy sequence: consecutive iterates are within [k ^ n] times the
    first step, so [(1 - k)] times the distance from the [m]th iterate
    to any later one is at most [k ^ m] times the first step. A
    contraction has at most one fixed point, so having a fixed point is
    a proposition, and the [n]th iterate is within [k ^ n] times the
    starting distance of one. If the metric is complete and the space merely
    inhabited, the contraction has a fixed point (Banach), and the
    iterates from every point tend to it. Example: [x ↦ x / 2 + 1] on
    [R] has the fixed point [2].

    Original over CompleteMetric; textbook statements (Munkres,
    Topology, section 43, exercise 7 of section 45), with Mathlib's
    Topology.MetricSpace.Contracting ([ContractingWith.fixedPoint],
    [ContractingWith.fixedPoint_unique],
    [ContractingWith.tendsto_iterate_fixedPoint]) read for the
    statement shapes.

    Contents:
    1. Contractions
    2. Iterates
    3. Fixed points
    4. The Banach fixed-point theorem
    5. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist Pow.
From Quince.Analysis Require Import Sequences LimitAlgebra PowLimit.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit
  RealMetric CompleteMetric.

Local Open Scope hierarchy_scope.

(** * 1. Contractions *)

Class IsContraction {X : Type} (d : X -> X -> R) (k : R) (f : X -> X) := {
  contraction_nonneg : 0 ≤ k ;
  contraction_lt_1 : k < 1 ;
  contraction_dist : forall x y, d (f x) (f y) ≤ k * d x y }.

Section Contraction.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d} (k : R) (f : X -> X)
    `{!IsContraction d k f}.

  #[local] Instance open_X : Open X := open_metric d.

  Lemma contraction_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : X) : d (f x) (f y) ≤ d x y.
  Proof.
    refine (Rle_trans _ _ _ (contraction_dist x y) (Rle_rewrite_r (Rmult_1_l _) _)).
    exact (Rmult_le_compat_r _ _ _ (dist_nonneg d x y) (Rlt_le_incl _ _ contraction_lt_1)).
  Qed.

  Lemma is_lim_contraction `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> X) (x : X) (l : is_lim u eventually x)
    : is_lim (fun n => f (u n)) eventually (f x).
  Proof.
    apply (snd (is_lim_sequence_metric_iff d _ (f x))). intros e p.
    refine (Trunc_functor (-1) _ (fst (is_lim_sequence_metric_iff d u x) l e p)).
    intros [N h]. exact (N; fun n q => Rle_lt_trans _ _ _ (contraction_le x (u n)) (h n q)).
  Qed.

  (** * 2. Iterates *)

  Lemma iter_step `{ua : Univalence} (x : X) (n : nat)
    : d (nat_iter n f x) (nat_iter (S n) f x) ≤ pow k n * d x (f x).
  Proof.
    induction n as [| n IH].
    - refine (Rle_rewrite_r _ (Rle_refl _)). rewrite pow_0. cring_paths.
    - refine (Rle_trans _ _ _ (contraction_dist _ _) _).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ contraction_nonneg IH)).
      rewrite pow_S. cring_paths.
  Qed.

  Definition one_minus_k_nonneg `{ua : Univalence} : 0 ≤ 1 - k
    := Rlt_le_incl _ _ (Rlt_minus_pos _ _ contraction_lt_1).

  Lemma iter_tail `{ua : Univalence} (x : X) (m p : nat)
    : (1 - k) * d (nat_iter m f x) (nat_iter (p + m)%nat f x)
      ≤ pow k m * (1 - pow k p) * d x (f x).
  Proof.
    induction p as [| p IH].
    - refine (Rle_rewrite_l (x := 0) _ (Rle_rewrite_r (y := 0) _ (Rle_refl 0))).
      + cbn. rewrite dist_self. cring_paths.
      + rewrite pow_0. cring_paths.
    - change ((1 - k) * d (nat_iter m f x) (nat_iter (S (p + m))%nat f x)
              ≤ pow k m * (1 - pow k (S p)) * d x (f x)).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ one_minus_k_nonneg
                                 (dist_tri _ (nat_iter (p + m)%nat f x) _)) _).
      refine (Rle_rewrite_l
                (x := (1 - k) * d (nat_iter m f x) (nat_iter (p + m)%nat f x)
                      + (1 - k) * d (nat_iter (p + m)%nat f x) (nat_iter (S (p + m))%nat f x))
                _ _).
      { cring_paths. }
      refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ IH
                                 (Rmult_le_compat_l _ _ _ one_minus_k_nonneg
                                    (iter_step x (p + m)%nat)))).
      rewrite pow_plus, pow_S. cring_paths.
  Qed.

  Lemma iter_tail_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) (m p : nat)
    : (1 - k) * d (nat_iter m f x) (nat_iter (p + m)%nat f x) ≤ pow k m * d x (f x).
  Proof.
    refine (Rle_trans _ _ _ (iter_tail x m p) _).
    refine (Rle_rewrite_r (ap (fun t => t * d x (f x)) (Rmult_1_r _))
              (Rmult_le_compat_r _ _ _ (dist_nonneg d x (f x))
                 (Rmult_le_compat_l _ _ _ (pow_le k m contraction_nonneg) _))).
    exact (Rle_rewrite_r (Rplus_0_r 1)
             (Rplus_le_compat_l 1 _ _ (Ropp_le_0 _ (pow_le k p contraction_nonneg)))).
  Qed.

  Lemma iter_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : IsCauchy d (fun n => nat_iter n f x).
  Proof.
    intros e p.
    pose proof (Rlt_minus_pos _ _ contraction_lt_1) as k1.
    assert (conv : Un_cv (fun n => d x (f x) * pow k n) 0).
    { refine (transport (Un_cv _) _ (CV_scal (d x (f x)) _ 0 (pow_lt_1_zero k _))).
      - cring_paths.
      - exact (Rlt_rewrite_l (Rabs_pos_eq k contraction_nonneg)^ contraction_lt_1). }
    refine (Trunc_functor (-1) _ (conv _ (Rmult_lt_0_compat _ _ p k1))). intros [N h].
    assert (tail : forall a b, (N <= a)%nat -> (a <= b)%nat
                   -> d (nat_iter a f x) (nat_iter b f x) < e).
    { intros a b ha hab.
      refine (transport (fun t => d _ (nat_iter t f x) < e) (nat_add_sub_l_cancel hab) _).
      apply (Rmult_lt_reg_l (1 - k) _ _ k1).
      refine (Rle_lt_trans _ _ _ (iter_tail_le x a (b - a)%nat) _).
      refine (Rle_lt_trans _ _ _ _ (Rlt_rewrite_r (Rmult_comm _ _) (h a ha))).
      exact (Rle_rewrite_l (Rmult_comm _ _) (Rle_rewrite_r (Rdist_0_r _)^ (Rle_abs _))). }
    exists N. intros m n hm hn. destruct (leq_dichotomy m n) as [l | g].
    - exact (tail m n hm l).
    - exact (Rlt_rewrite_l (dist_sym _ _) (tail n m hn (leq_succ_l g))).
  Qed.

  (** * 3. Fixed points *)

  Lemma fixed_point_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : X) (fx : f x = x) (fy : f y = y) : x = y.
  Proof.
    apply dist_eq.
    pose proof (transport (fun t => t ≤ k * d x y) (ap011 d fx fy) (contraction_dist x y)) as h.
    destruct (dist_nonneg d x y) as [l | q].
    - refine (Empty_rec (Rlt_not_le _ _ (Rmult_lt_0_compat _ _ (Rlt_minus_pos _ _ contraction_lt_1) l) _)).
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (- (k * d x y)) h)));
        cring_paths.
    - exact q^.
  Qed.

  (** The [n]th iterate is within [k ^ n] times the starting distance
      of a fixed point. *)
  Lemma iter_fixed_dist `{ua : Univalence} (x y : X) (fy : f y = y) (n : nat)
    : d (nat_iter n f x) y ≤ pow k n * d x y.
  Proof.
    induction n as [| n IH].
    - refine (Rle_rewrite_r _ (Rle_refl _)). rewrite pow_0. cring_paths.
    - change (d (f (nat_iter n f x)) y ≤ pow k (S n) * d x y).
      refine (Rle_trans _ _ _ (transport (fun z => d _ z ≤ _) fy (contraction_dist _ y)) _).
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ contraction_nonneg IH)).
      rewrite pow_S. cring_paths.
  Qed.

  Global Instance ishprop_fixed_point `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsHProp {x : X & f x = x}.
  Proof.
    pose proof (ishset_metric d). apply hprop_allpath. intros [x fx] [y fy].
    apply path_sigma_hprop. exact (fixed_point_unique x y fx fy).
  Qed.

  (** The limit of the iterates from any point is a fixed point. *)

  Lemma iter_lim_fixed `{lem : ExcludedMiddle} `{ua : Univalence}
      (x0 x : X) (l : is_lim (fun n => nat_iter n f x0) eventually x)
    : f x = x.
  Proof.
    refine (lim_unique d (fun n => nat_iter (S n) f x0) (f x) x (is_lim_contraction _ x l) _).
    apply (snd (is_lim_sequence_metric_iff d _ x)). intros e p.
    refine (Trunc_functor (-1) _ (fst (is_lim_sequence_metric_iff d _ x) l e p)).
    intros [N h]. exact (N; fun n q => h (S n) (leq_succ_r q)).
  Qed.

  (** * 4. The Banach fixed-point theorem *)

  Context `{Funext} `{!IsComplete d}.

  Theorem banach_fixed_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : merely X) : {x : X & f x = x}.
  Proof.
    refine (Trunc_rec _ h). intro x0.
    destruct (lim_complete d _ (iter_cauchy x0)) as [x l].
    exact (x; iter_lim_fixed x0 x l).
  Qed.

  Theorem banach_iter_lim `{lem : ExcludedMiddle} `{ua : Univalence} (x0 : X)
    : is_lim (fun n => nat_iter n f x0) eventually (banach_fixed_point (tr x0)).1.
  Proof.
    destruct (lim_complete d _ (iter_cauchy x0)) as [x l].
    exact (transport _ (fixed_point_unique x _ (iter_lim_fixed x0 x l)
                          (banach_fixed_point (tr x0)).2) l).
  Qed.

End Contraction.

(** * 5. Examples *)

Example nat_iter_example : nat_iter 3%nat S O = 3%nat := idpath.

Definition half_plus_one `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R := x / 2 + 1.

Example half_plus_one_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : half_plus_one x = x * / 2 + 1 := idpath.

Global Instance iscontraction_half_plus_one `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsContraction Rdist (1 / 2) half_plus_one.
Proof.
  split.
  - exact (Rlt_le_incl _ _ (Rhalf_pos 1 Rlt_0_1)).
  - refine (Rlt_rewrite_r (Rhalf_sum 1) (Rlt_plus_pos _ _ (Rhalf_pos 1 Rlt_0_1))).
  - intros x y. unfold half_plus_one.
    refine (Rle_trans _ _ _ (Rdist_plus _ _ _ _) _).
    refine (Rle_rewrite_l (x := Rdist (x / 2) (y / 2)) _ (Rle_rewrite_r _ (Rle_refl _))).
    + rewrite Rdist_eq. cring_paths.
    + refine (ap011 Rdist (Rmult_comm _ _) (Rmult_comm _ _) @ Rdist_mult_l _ _ _ @ _).
      rewrite (Rabs_pos_eq (/ 2) (Rlt_le_incl _ _ (Rinv_pos 2 Rlt_0_2))). cring_paths.
Qed.

Example banach_half_plus_one `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext}
  : (banach_fixed_point Rdist (1 / 2) half_plus_one (tr 0)).1 = 2.
Proof.
  apply (fixed_point_unique Rdist (1 / 2) half_plus_one).
  - exact (banach_fixed_point Rdist (1 / 2) half_plus_one (tr 0)).2.
  - unfold half_plus_one. pose proof (Rhalf_sum 1) as h.
    refine (concat _ (concat (ap (fun t => t + 1) h) _)); cring_paths.
Qed.
