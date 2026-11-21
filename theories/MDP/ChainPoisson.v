(** The Poisson equation of a chain that mixes geometrically. Under
    Doeblin's condition with [m ≥ 1] steps and weight [0 < δ ≤ 1], and a
    stationary distribution [d], let [g] have values in [[a, b]] and
    [E_d g = 0]. The partial sums of [Σₙ (Pⁿ g) s] are Cauchy
    ([ChainPoissonBounds]); their limit [h s] is within
    [(1 - δ)ᵏ m (b - a) / δ] of the [k m]-th partial sum, and so within
    [m (b - a) / δ] of zero. Since expectation under a mass function
    commutes with limits, [(P h) s] is the limit of
    [Σ_{n<N} (Pⁿ⁺¹ g) s], which is [h s - g s]: [h] solves the Poisson
    equation [h - P h = g], and [E_d h = 0]. A bounded function with
    [w = P w] is constant, its range shrinking by [1 - δ] every [m]
    steps; so two bounded solutions differ by a constant, and [h] is the
    only bounded solution with [E_d h = 0].

    Original, following A. Benveniste, M. Métivier and P. Priouret,
    *Adaptive Algorithms and Stochastic Approximations*, part II,
    chapter 2, for the solution of the Poisson equation as the series of
    iterates; nothing copied.

    Contents:
    1. The solution and the Poisson equation
    2. Uniqueness
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedRing RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra LimitOrder PowLimit
  CauchyComplete Series.
From Quince.MDP Require Import Pmf PmfExpectation PmfSeries StationaryNorm ChainMixing
  ChainPoissonBounds.

Local Open Scope hierarchy_scope.

(** * 1. The solution and the Poisson equation *)

Section Solution.

  Context {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (g : X -> R) (a b : R)
    (ha : forall x, a ≤ g x) (hb : forall x, g x ≤ b) (hg0 : pmf_expect d g = 0).

  Local Notation poisson_cauchy hst := (poisson_cauchy t hd hm hδ hδ1 d hst g a b ha hb hg0).
  Local Notation poisson_tail_bound hst := (poisson_tail_bound t hd hm hδ hδ1 d hst g a b ha hb hg0).

  (** [h s = Σₙ (Pⁿ g) s]. *)
  Definition poisson_sol `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (s : X) : R := (R_complete _ ((poisson_cauchy hst) s)).1.

  Theorem poisson_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (s : X) : Un_cv (fun N => poisson_partial t g N s) (poisson_sol hst s).
  Proof. exact (R_complete _ ((poisson_cauchy hst) s)).2. Qed.

  Corollary poisson_series `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (s : X)
    : infinite_sum (fun n => chain_iter t n g s) (poisson_sol hst s).
  Proof. exact (Un_cv_shift_S _ _ (poisson_cv hst s)). Qed.

  (** The series converges geometrically along multiples of [m]. *)
  Theorem poisson_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (k : nat) (s : X)
    : Rabs (poisson_sol hst s - poisson_partial t g (k * m) s)
      ≤ pow (1 - δ) k * (of_nat m * (b - a) / δ).
  Proof.
    refine (Un_cv_le_const _ _ _ _ (fun L => (poisson_tail_bound hst) k L s)).
    exact (cv_cvabs _ _ (CV_minus _ _ _ _ (Un_cv_shift _ _ (k * m) (poisson_cv hst s))
                           (Un_cv_const _))).
  Qed.

  Corollary poisson_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (s : X) : Rabs (poisson_sol hst s) ≤ of_nat m * (b - a) / δ.
  Proof.
    pose proof (poisson_rate hst 0 s) as h.
    change (Rabs (poisson_sol hst s - 0) ≤ 1 * (of_nat m * (b - a) / δ)) in h.
    assert (e1 : poisson_sol hst s - 0 = (poisson_sol hst) s) by cring_paths.
    assert (e2 : 1 * (of_nat m * (b - a) / δ) = of_nat m * (b - a) / δ) by cring_paths.
    rewrite e1, e2 in h. exact h.
  Qed.

  (** [h - P h = g]. *)
  Theorem poisson_equation `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t)
      (s : X) : poisson_sol hst s - chain_expect t (poisson_sol hst) s = g s.
  Proof.
    pose proof (pmf_expect_limit (t s) (fun N x => poisson_partial t g N x) (poisson_sol hst)
                  (poisson_cv hst)) as h.
    assert (h' : Un_cv (fun N => pmf_expect (t s) (fun x => poisson_partial t g N x))
                   (poisson_sol hst s - g s)).
    { refine (Un_cv_ext (fun N => poisson_partial t g (S N) s - g s) _ _ (fun N => _)
                (CV_minus _ _ _ _ (Un_cv_shift_S _ _ (poisson_cv hst s)) (Un_cv_const _))).
      unfold poisson_partial. rewrite (pmf_expect_sum_range _).
      rewrite <- (nat_add_1 N), sum_range_add_tail.
      change (sum_range (fun n => chain_iter t n g s) 1) with (0 + g s).
      transitivity (sum_range (fun i => chain_iter t (i + 1) g s) N); [cring_paths |].
      apply fold_range_ext. intros i _. rewrite nat_add_1. reflexivity. }
    pose proof (UL_sequence _ _ _ h h') as e.
    change (chain_expect t (poisson_sol hst) s) with (pmf_expect (t s) (poisson_sol hst)).
    rewrite e. cring_paths.
  Qed.

  (** [E_d h = 0]. *)
  Theorem poisson_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) : pmf_expect d (poisson_sol hst) = 0.
  Proof.
    pose proof (pmf_expect_limit d (fun N x => poisson_partial t g N x) (poisson_sol hst)
                  (poisson_cv hst)) as h.
    refine (UL_sequence _ _ _ h (Un_cv_ext (fun _ => 0) _ _ (fun N => _) (Un_cv_const 0))).
    unfold poisson_partial. rewrite (pmf_expect_sum_range _).
    transitivity (sum_range (fun _ : nat => (0 : R)) N).
    - rewrite sum_range_const. cring_paths.
    - apply fold_range_ext. intros n _. exact (stationary_iter t d hst n g @ hg0)^.
  Qed.

End Solution.

(** * 2. Uniqueness *)

Section Uniqueness.

  Context {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1).

  (** A bounded function that [P] fixes is constant. *)
  Theorem doeblin_harmonic_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : X -> R) (a b : R) (ha : forall x, a ≤ w x)
    (hb : forall x, w x ≤ b) (hw : forall x, chain_expect t w x = w x) (s s' : X)
    : w s = w s'.
  Proof.
    assert (hn : forall n x, chain_iter t n w x = w x).
    { intro n. induction n as [| n IH]; intro x; [reflexivity |].
      exact (pmf_expect_ext (t x) _ _ IH @ hw x). }
    assert (hk : forall k, Rabs (w s - w s') ≤ pow (1 - δ) k * (b - a)).
    { intro k. destruct (doeblin_iter t hd k w a b ha hb) as [c hc].
      pose proof (hc s) as [h1 h2]. pose proof (hc s') as [h3 h4].
      rewrite hn in h1, h2, h3, h4. apply Rabs_le; linarith. }
    assert (hq : Rabs (1 - δ) < 1) by (apply Rabs_def1; linarith).
    pose proof (CV_mult _ _ 0 (b - a) (pow_lt_1_zero _ hq) (Un_cv_const (b - a))) as hc.
    pose proof (Un_cv_ge_const _ _ _ hc hk) as h0.
    assert (e : 0 * (b - a) = 0) by cring_paths. rewrite e in h0.
    assert (h2 : w s - w s' = 0) by exact (Rabs_eq_0 _ (Rle_antisym _ _ h0 (Rabs_pos _))).
    transitivity ((w s - w s') + w s'); [cring_paths |].
    rewrite h2. cring_paths.
  Qed.

  (** Two bounded solutions of [h - P h = g] differ by a constant, so
      they agree when their means under [d] agree. *)
  Theorem poisson_solutions_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      (d : Pmf X) (g h1 h2 : X -> R) (a1 b1 a2 b2 : R)
    (ha1 : forall x, a1 ≤ h1 x) (hb1 : forall x, h1 x ≤ b1)
    (ha2 : forall x, a2 ≤ h2 x) (hb2 : forall x, h2 x ≤ b2)
    (he1 : forall x, h1 x - chain_expect t h1 x = g x)
    (he2 : forall x, h2 x - chain_expect t h2 x = g x)
    (hmean : pmf_expect d h1 = pmf_expect d h2) (s : X)
    : h1 s = h2 s.
  Proof.
    set (w := fun x => h1 x - h2 x).
    assert (hw : forall x, chain_expect t w x = w x).
    { intro x. unfold w. rewrite (chain_expect_minus _).
      assert (c1 : chain_expect t h1 x = h1 x - g x) by (rewrite <- (he1 x); cring_paths).
      assert (c2 : chain_expect t h2 x = h2 x - g x) by (rewrite <- (he2 x); cring_paths).
      rewrite c1, c2. cring_paths. }
    assert (hlo : forall x, a1 - b2 ≤ w x)
      by (intro x; pose proof (ha1 x); pose proof (hb2 x); unfold w; linarith).
    assert (hhi : forall x, w x ≤ b1 - a2)
      by (intro x; pose proof (hb1 x); pose proof (ha2 x); unfold w; linarith).
    assert (hc : forall x, w x = w s)
      by (intro x; exact (doeblin_harmonic_const w _ _ hlo hhi hw x s)).
    assert (hm0 : pmf_expect d w = 0).
    { unfold w. rewrite pmf_expect_minus, hmean. cring_paths. }
    rewrite (pmf_expect_ext d _ _ hc), pmf_expect_const in hm0.
    change (h1 s - h2 s = 0) in hm0.
    transitivity ((h1 s - h2 s) + h2 s); [cring_paths |].
    rewrite hm0. cring_paths.
  Qed.

  Context (hm : (1 <= m)%nat) (d : Pmf X) (g : X -> R) (a b : R) (ha : forall x, a ≤ g x)
    (hb : forall x, g x ≤ b) (hg0 : pmf_expect d g = 0).

  (** A bounded solution of [h' - P h' = g] with [E_d h' = 0] is [h]. *)
  Theorem poisson_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (hst : is_stationary d t) (h' : X -> R) (a' b' : R) (ha' : forall x, a' ≤ h' x)
    (hb' : forall x, h' x ≤ b') (he : forall x, h' x - chain_expect t h' x = g x)
    (h0 : pmf_expect d h' = 0) (s : X)
    : h' s = poisson_sol t hd hm hδ hδ1 d g a b ha hb hg0 hst s.
  Proof.
    pose proof (poisson_bounded t hd hm hδ hδ1 d g a b ha hb hg0 hst) as hB.
    refine (poisson_solutions_agree d g h' _ a' b' (- (of_nat m * (b - a) / δ))
              (of_nat m * (b - a) / δ) ha' hb' _ _ he
              (poisson_equation t hd hm hδ hδ1 d g a b ha hb hg0 hst)
              (h0 @ (poisson_mean t hd hm hδ hδ1 d g a b ha hb hg0 hst)^) s).
    - intro x. pose proof (Rabs_opp_le (poisson_sol t hd hm hδ hδ1 d g a b ha hb hg0 hst x)).
      pose proof (hB x). linarith.
    - intro x. exact (Rle_trans _ _ _ (Rle_abs _) (hB x)).
  Qed.

End Uniqueness.

(** * 3. Examples *)

(** For the chain that jumps to [ν] from every state, [P g = E_ν g = 0],
    so the solution of the Poisson equation is [g] itself. *)
Example poisson_sol_jump `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (ν : Pmf X) (g : X -> R) (a b : R)
  (ha : forall x, a ≤ g x) (hb : forall x, g x ≤ b) (hg0 : pmf_expect ν g = 0) (s : X)
  : poisson_sol (fun _ => ν) (doeblin_jump ν) (leq_refl 1) Rlt_0_1 (Rle_refl 1) ν
      g a b ha hb hg0 (stationary_jump ν) s
    = g s.
Proof.
  symmetry. refine (poisson_unique (fun _ => ν) (doeblin_jump ν) Rlt_0_1 (Rle_refl 1)
                      (leq_refl 1) ν g a b ha hb hg0 (stationary_jump ν) g a b ha hb _ hg0 s).
  intro x. change (g x - pmf_expect ν g = g x). rewrite hg0. cring_paths.
Qed.
