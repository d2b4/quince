(** Partial sums of the Poisson series of a chain that mixes
    geometrically. Under Doeblin's condition with [m ≥ 1] steps and
    weight [0 < δ ≤ 1], and a stationary distribution [d], let [g] have
    values in [[a, b]] and [E_d g = 0]. Then [|(Pⁿ g) s| ≤ (1 - δ)ᵏ (b - a)]
    for [n = r + k m] ([ChainMixing]), so, summing [m] terms at a time
    against the geometric series, the partial sums
    [Σ_{n<N} |(Pⁿ g) s|] are at most [m (b - a) / δ]. Applied to
    [P^{km} g], whose values lie in an interval of length
    [(1 - δ)ᵏ (b - a)] and whose mean under [d] is still zero, this bounds
    every tail of [Σₙ (Pⁿ g) s] after [k m] terms by
    [(1 - δ)ᵏ m (b - a) / δ]; so the partial sums are Cauchy.
    [ChainPoisson] takes their limit.

    Original, following A. Benveniste, M. Métivier and P. Priouret,
    *Adaptive Algorithms and Stochastic Approximations*, part II,
    chapter 2; nothing copied. Bounds on functions stand in for the
    total-variation distance, as in [ChainMixing].

    Contents:
    1. Partial sums and their bound
    2. Tails and the Cauchy property
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedRing OrderedField
  RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist Pow Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra PowLimit CauchyComplete GeometricSeries
  AbsoluteSeries.
From Quince.MDP Require Import Pmf PmfExpectation StationaryNorm ChainMixing.

Local Open Scope hierarchy_scope.

(** * 1. Partial sums and their bound *)

(** [Σ_{n<N} (Pⁿ g) s]. *)
Definition poisson_partial {X : Type} (t : X -> Pmf X) (g : X -> R) (N : nat) (s : X) : R
  := sum_range (fun n => chain_iter t n g s) N.

(** The first [L m] terms, in [L] blocks of [m]. *)
Lemma sum_range_blocks `{ua : Univalence} (f : nat -> R) (m L : nat)
  : sum_range f (L * m) = sum_range (fun k => sum_range (fun r => f (r + k * m)%nat) m) L.
Proof.
  induction L as [| L IH].
  - reflexivity.
  - change (S L * m)%nat with (m + L * m)%nat.
    rewrite sum_range_add_tail, IH. reflexivity.
Qed.

Lemma poisson_partial_split `{ua : Univalence}
    {X : Type} (t : X -> Pmf X) (g : X -> R) (N L : nat) (s : X)
  : poisson_partial t g (L + N) s
    = poisson_partial t g N s + poisson_partial t (chain_iter t N g) L s.
Proof.
  unfold poisson_partial. rewrite sum_range_add_tail.
  apply ap. apply fold_range_ext. intros i _. exact (chain_iter_add t i N g s).
Qed.

Section Bounds.

  (** [|(P^{r + k m} g) s| ≤ (1 - δ)ᵏ (b - a)] when [E_d g = 0]. *)
  Lemma mixing_centred `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν) (d : Pmf X)
      (hst : is_stationary d t)
      (g : X -> R) (a b : R) (ha : forall x, a ≤ g x) (hb : forall x, g x ≤ b)
    (hg0 : pmf_expect d g = 0) (k r : nat) (s : X)
    : Rabs (chain_iter t (r + k * m) g s) ≤ pow (1 - δ) k * (b - a).
  Proof.
    pose proof (doeblin_mixing t hd d hst g a b ha hb k r s) as h.
    rewrite hg0 in h.
    assert (e : chain_iter t (k * m + r) g s - 0 = chain_iter t (r + k * m) g s)
      by (rewrite (nat_add_comm (k * m) r); cring_paths).
    rewrite e in h. exact h.
  Qed.

  (** The partial sums of [|(Pⁿ g) s|] are at most [m (b - a) / δ]. *)
  Theorem poisson_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
      (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (hst : is_stationary d t)
      (g : X -> R) (a b : R) (ha : forall x, a ≤ g x)
    (hb : forall x, g x ≤ b) (hg0 : pmf_expect d g = 0) (L : nat) (s : X)
    : sum_range (fun n => Rabs (chain_iter t n g s)) L ≤ of_nat m * (b - a) / δ.
  Proof.
    set (f := fun n => Rabs (chain_iter t n g s)).
    assert (hab : 0 ≤ b - a) by (pose proof (ha s); pose proof (hb s); linarith).
    assert (h1 : sum_range f L ≤ sum_range f (L * m)).
    { destruct m as [| m']; [destruct (not_lt_zero_r _ hm) |].
      rewrite nat_mul_succ_r, sum_range_add_tail.
      pose proof (sum_range_nonneg (fun i => f (i + L)%nat) (L * m') (fun i _ => Rabs_pos _)).
      linarith. }
    assert (h2 : sum_range f (L * m)
                 ≤ sum_range (fun k => of_nat m * (pow (1 - δ) k * (b - a))) L).
    { rewrite sum_range_blocks. apply sum_range_le. intros k _.
      rewrite <- sum_range_const. apply sum_range_le. intros r _.
      exact (mixing_centred t hd d hst g a b ha hb hg0 k r s). }
    assert (e : sum_range (fun k => of_nat m * (pow (1 - δ) k * (b - a))) L
                = of_nat m * (b - a) * sum_range (fun k => pow (1 - δ) k) L).
    { rewrite <- sum_range_mult_l, <- (sum_range_mult_r (b - a) (fun k => pow (1 - δ) k)).
      cring_paths. }
    rewrite e in h2.
    assert (hg : δ * sum_range (fun k => pow (1 - δ) k) L = 1 - pow (1 - δ) L).
    { destruct L as [| n]; [change (δ * 0 = 1 - 1); cring_paths |].
      change (δ * sum_f_R0 (fun k => pow (1 - δ) k) n = 1 - pow (1 - δ) (S n)).
      transitivity (- (sum_f_R0 (fun k => pow (1 - δ) k) n * ((1 - δ) - 1))); [cring_paths |].
      rewrite GP_finite. cring_paths. }
    assert (hq : 0 ≤ pow (1 - δ) L) by (apply pow_le; linarith).
    set (S := sum_range (fun k => pow (1 - δ) k) L) in *.
    set (C := of_nat m * (b - a)) in *.
    assert (hC : 0 ≤ C) by exact (Rmult_le_pos _ _ (of_nat_nonneg _) hab).
    assert (e2 : C / δ - C * S = C * (1 - δ * S) * / δ)
      by (cfield_paths; repeat split; positivity).
    assert (h3 : 0 ≤ C * (1 - δ * S) * / δ).
    { assert (h4 : 0 ≤ 1 - δ * S) by (rewrite hg; linarith).
      apply Rmult_le_pos; [exact (Rmult_le_pos _ _ hC h4) |].
      pose proof (inv_pos _ hδ). linarith. }
    refine (Rle_trans _ _ _ h1 (Rle_trans _ _ _ h2 _)).
    pose proof (Rplus_le_compat_l (C * S) _ _ h3) as h5. rewrite <- e2 in h5.
    assert (e6 : C * S + 0 = C * S) by cring_paths.
    assert (e7 : C * S + (C / δ - C * S) = C / δ) by cring_paths.
    rewrite e6, e7 in h5. exact h5.
  Qed.

  (** * 2. Tails and the Cauchy property *)

  (** Every tail after [k m] terms is at most [(1 - δ)ᵏ B]. *)
  Theorem poisson_tail_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
      (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (hst : is_stationary d t)
      (g : X -> R) (a b : R) (ha : forall x, a ≤ g x) (hb : forall x, g x ≤ b)
      (hg0 : pmf_expect d g = 0) (k L : nat) (s : X)
    : Rabs (poisson_partial t g (L + k * m) s - poisson_partial t g (k * m) s)
      ≤ pow (1 - δ) k * (of_nat m * (b - a) / δ).
  Proof.
    destruct (doeblin_iter t hd k g a b ha hb) as [c hc].
    rewrite poisson_partial_split.
    assert (e : poisson_partial t g (k * m) s + poisson_partial t (chain_iter t (k * m) g) L s
                - poisson_partial t g (k * m) s
                = poisson_partial t (chain_iter t (k * m) g) L s) by cring_paths.
    rewrite e.
    refine (Rle_trans _ _ _ (Rabs_sum_range_le _ L) _).
    refine (Rle_trans _ _ _
              (poisson_abs_bound t hd hm hδ hδ1 d hst (chain_iter t (k * m) g) c (c + pow (1 - δ) k * (b - a))
                 (fun x => fst (hc x)) (fun x => snd (hc x))
                 (stationary_iter t d hst _ g @ hg0) L s) _).
    right. cring_paths.
  Qed.

  Lemma poisson_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (t : X -> Pmf X) {m : nat} {δ : R} {ν : Pmf X} (hd : doeblin t m δ ν)
      (hm : (1 <= m)%nat) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (d : Pmf X) (hst : is_stationary d t)
      (g : X -> R) (a b : R) (ha : forall x, a ≤ g x) (hb : forall x, g x ≤ b)
      (hg0 : pmf_expect d g = 0) (s : X) : Cauchy_crit (fun N => poisson_partial t g N s).
  Proof.
    intros eps he.
    set (B := of_nat m * (b - a) / δ).
    assert (hq : Rabs (1 - δ) < 1) by (apply Rabs_def1; linarith).
    pose proof (CV_mult _ _ 0 B (pow_lt_1_zero _ hq) (Un_cv_const B)) as hc.
    refine (Trunc_rec _ (hc (eps / 2) (Rhalf_pos _ he))). intros [K hK].
    apply tr. exists (K * m)%nat. intros n n' hn hn'.
    assert (hb' : forall N, (K * m <= N)%nat
                  -> Rdist (poisson_partial t g N s) (poisson_partial t g (K * m) s) < eps / 2).
    { intros N hN. pose proof (hK K (leq_refl _)) as hK'.
      unfold Rdist in hK' |- *.
      assert (e : pow (1 - δ) K * B - 0 * B = pow (1 - δ) K * B) by cring_paths.
      rewrite e in hK'.
      pose proof (poisson_tail_bound t hd hm hδ hδ1 d hst g a b ha hb hg0 K (N - K * m) s) as ht.
      rewrite (nat_add_sub_l_cancel hN) in ht.
      exact (Rle_lt_trans _ _ _ ht (Rle_lt_trans _ _ _ (Rle_abs _) hK')). }
    refine (Rle_lt_trans _ _ _ (Rdist_tri _ _ (poisson_partial t g (K * m) s)) _).
    pose proof (hb' n hn). pose proof (hb' n' hn').
    rewrite (Rdist_sym (poisson_partial t g (K * m) s)).
    pose proof (Rhalf_sum eps). linarith.
  Qed.

End Bounds.

(** * 3. Examples *)

Example poisson_partial_zero {X : Type} (t : X -> Pmf X) (g : X -> R) (s : X)
  : poisson_partial t g 0 s = 0
  := idpath.

Example poisson_partial_one {X : Type} (t : X -> Pmf X) (g : X -> R) (s : X)
  : poisson_partial t g 1 s = 0 + g s
  := idpath.
