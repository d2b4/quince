(** A lower bound on every score while one score stays above a level.
    In the setting of SoftmaxUnbounded, take a state [x] with
    [μ(x) > 0] and an action [a] whose advantage is below [-c] from
    time [T] on. Then [a]'s score falls by at least
    [η μ(x) c π_k(a | x)] at each step from [T]. A listed score falls by
    at most [fall_coef = η / (1 - γ)²] times its weight in one step; one
    at or below [a]'s has weight at most [π_k(a | x)], so its fall is
    paid for, at the rate [pay_coef = 1 / ((1 - γ)² μ(x) c)], by the
    fall of [a]'s score. So while [a]'s score stays at or above [L],
    every listed score stays above one bound (Agarwal et al. sum over
    the times another score falls). Examples: the coefficients unfold.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, the proof of lemma C.11
    (pages 65 and 66); nothing copied.

    Contents:
    1. One step of a listed score, and of [a]'s
    2. Every score bounded while [a]'s stays above [L]
    3. Examples

    Layer: MDP.
    Dependencies: SoftmaxUnbounded, SoftmaxScores, SoftmaxVanish,
    SoftmaxLimits, SoftmaxImprove, SoftmaxDirection, SoftmaxRate,
    SoftmaxStep, SoftmaxGradient, SoftmaxPolicy, BanditLists,
    StochasticPolicy, Mdp, Pmf; Analysis Sequences,
    MonotoneConvergence, Exp; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Reals Axioms, Ring, Order, Inequalities, MinMax;
    Numbers Linarith; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, OrderedField; HoTT Basics, Types, Truncations,
    Spaces.List, Spaces.Nat, Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core
  Spaces.Finite.Fin Spaces.Finite.Finite ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences MonotoneConvergence Exp.
From Quince.MDP Require Import Pmf Mdp StochasticPolicy SoftmaxPolicy SoftmaxGradient
  SoftmaxStep SoftmaxRate SoftmaxDirection SoftmaxImprove SoftmaxLimits SoftmaxVanish
  SoftmaxScores SoftmaxUnbounded BanditLists.
Local Open Scope hierarchy_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** Order facts, proved apart from the section, whose terms carry
    proofs that [linarith] cannot read as atoms. *)
Lemma trail_low (tb tb' ta ta' ta0 B K q qa : R) (h1 : tb - q ≤ tb') (h2 : q ≤ qa)
  (h3 : qa ≤ K * (ta - ta')) (h4 : B - K * (ta0 - ta) ≤ tb)
  : B - K * (ta0 - ta') ≤ tb'.
Proof.
  assert (e : K * (ta0 - ta') = K * (ta0 - ta) + K * (ta - ta')) by ring_paths.
  rewrite e. linarith.
Qed.

Lemma trail_high (tb tb' L q m B d : R) (h1 : tb - q ≤ tb') (h2 : q ≤ m) (h3 : L < tb)
  (h4 : B ≤ L - m) (h5 : 0 ≤ d) : B - d ≤ tb'.
Proof. linarith. Qed.

Lemma neg_sub_le (q v i : R) (hq : 0 ≤ q) (hv : v ≤ i) : - (q - v) ≤ i.
Proof. linarith. Qed.

Lemma step_low (u s f : R) (h : - f ≤ s) : u - f ≤ u + s.
Proof. linarith. Qed.

Lemma lt_neg_of_lt_opp (u c : R) (h : u < - c) : c < - u.
Proof. linarith. Qed.

Lemma le_of_sub_nonneg (u v : R) (h : 0 ≤ v - u) : u ≤ v.
Proof. linarith. Qed.

Lemma trail_base (r tb f K z : R) (h1 : r ≤ tb) (h2 : 0 ≤ f) : r - f - K * (z - z) ≤ tb.
Proof. assert (e : K * (z - z) = 0) by ring_paths. rewrite e. linarith. Qed.

Lemma sub_le_sub (u v w : R) (h : u ≤ v) : u - w ≤ v - w.
Proof. linarith. Qed.

Lemma sub_le_sub_l (u v w : R) (h : u ≤ v) : w - v ≤ w - u.
Proof. linarith. Qed.

Lemma sub_nonneg_of_le (u v : R) (h : u ≤ v) : 0 ≤ v - u.
Proof. linarith. Qed.

Lemma trail_combine (r r' f P P' : R) (h1 : r ≤ r') (h2 : P' ≤ P) : r - f - P ≤ r' - f - P'.
Proof. linarith. Qed.

Section Trail.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ1 : fsum μ = 1) (θ1 : forall s, A s -> R) (x : X) (hμ : 0 < μ x).

  Local Notation ι := (/ (1 - γ)).
  Local Notation η := (step_size γ).
  Local Notation th k := (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 k).
  Local Notation V k := (pol_value t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation Q k := (pol_q t reward acts (softmax acts ne (th k)) γ hγ0 hγ1).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation g k := (softmax_grad t reward acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation d k := (softmax_visits t acts ne γ hγ0 hγ1 μ (th k)).
  Local Notation Al := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ1 θ1).

  (** The most a score at or below [a]'s falls in one step, per unit of
      [a]'s weight. *)
  Definition fall_coef : R := η * (ι * ι).

  (** * 1. One step of a listed score, and of [a]'s *)

  Lemma iota_pos : 0 < ι.
  Proof. exact (Rinv_pos _ (Rlt_minus_pos _ _ hγ1)). Qed.

  Lemma fall_coef_nonneg : 0 ≤ fall_coef.
  Proof.
    pose proof iota_pos as hi. unfold fall_coef.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (step_size_pos γ hγ0 hγ1)
                              (Rmult_lt_0_compat _ _ hi hi))).
  Qed.

  (** A listed score falls by at most [fall_coef] times its weight. *)
  Lemma score_fall_le (k : nat) (b : A x) : th k x b - fall_coef * p k x b ≤ th (S k) x b.
  Proof.
    destruct (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 hμ1 (th k) x) as [hd0 hd1].
    destruct (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 (softmax acts ne (th k)) x b) as [hq0 _].
    destruct (pol_value_bounds t reward hr0 hr1 acts γ hγ0 hγ1 (softmax acts ne (th k)) x)
      as [_ hv1].
    pose proof (softmax_nonneg acts ne (th k) x b) as hp.
    pose proof (Rlt_le_incl _ _ (step_size_pos γ hγ0 hγ1)) as he.
    pose proof (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hd0
                                   (Rmult_le_compat_l _ _ _ hp (neg_sub_le _ _ _ hq0 hv1)))
                  (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hp (Rlt_le_incl _ _ iota_pos)) hd1))
      as h1.
    pose proof (Rmult_le_compat_l _ _ _ he h1) as h2.
    change (th k x b - fall_coef * p k x b ≤ th k x b + η * g k x b).
    apply step_low. unfold softmax_grad, fall_coef.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Ropp_le_contravar _ _ h2))); ring_paths.
  Qed.

  Context (a : A x) (c : R) (hc : 0 < c) (T : nat)
    (hA : forall k, (T <= k)%nat -> Q k x a - V k x < - c).

  (** A score at or below [a]'s has weight at most [a]'s. *)
  Lemma weight_mono (k : nat) (b : A x) (h : th k x b ≤ th k x a) : p k x b ≤ p k x a.
  Proof.
    unfold softmax_weight.
    exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (softmax_Z_pos acts ne (th k) x)))
             (exp_le _ _ h)).
  Qed.

  (** The fall of [a]'s score pays for [fall_coef] times its weight. *)
  Definition pay_coef : R := ι * ι / (μ x * c).

  Lemma pay_coef_nonneg : 0 ≤ pay_coef.
  Proof.
    pose proof iota_pos as hi. unfold pay_coef.
    apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hi hi)) |].
    exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hμ hc))).
  Qed.

  (** The fall of [a]'s score in one step. *)
  Lemma score_fall_eq (k : nat)
    : th k x a - th (S k) x a = η * (d k x * (p k x a * - (Q k x a - V k x))).
  Proof.
    change (th k x a - (th k x a + η * g k x a)
            = η * (d k x * (p k x a * - (Q k x a - V k x)))).
    unfold softmax_grad. ring_paths.
  Qed.

  Lemma score_fall_lower (k : nat) (hk : (T <= k)%nat)
    : η * (μ x * (p k x a * c)) ≤ th k x a - th (S k) x a.
  Proof.
    rewrite score_fall_eq.
    pose proof (fst (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 hμ1 (th k) x)) as hd0.
    pose proof (softmax_nonneg acts ne (th k) x a) as hp.
    pose proof (Rlt_le_incl _ _ (step_size_pos γ hγ0 hγ1)) as he.
    apply (Rmult_le_compat_l _ _ _ he).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rmult_le_pos _ _ hp (Rlt_le_incl _ _ hc))
                               (visits_ge_start t reward acts ne γ hγ0 hγ1 μ hμ0 θ1 k x)) _).
    apply (Rmult_le_compat_l _ _ _ hd0), (Rmult_le_compat_l _ _ _ hp).
    exact (Rlt_le_incl _ _ (lt_neg_of_lt_opp _ _ (hA k hk))).
  Qed.

  Lemma score_fall_pays (k : nat) (hk : (T <= k)%nat)
    : fall_coef * p k x a ≤ pay_coef * (th k x a - th (S k) x a).
  Proof.
    assert (e : pay_coef * (η * (μ x * (p k x a * c))) = fall_coef * p k x a).
    { unfold pay_coef, fall_coef.
      transitivity (η * (ι * ι) * p k x a * (/ (μ x * c) * (μ x * c))); [ring_paths |].
      rewrite (Rinv_l_left _ (Rlt_neq _ (Rmult_lt_0_compat _ _ hμ hc))). ring_paths. }
    rewrite <- e. exact (Rmult_le_compat_l _ _ _ pay_coef_nonneg (score_fall_lower k hk)).
  Qed.

  Lemma score_falls (k : nat) (hk : (T <= k)%nat) : th (S k) x a ≤ th k x a.
  Proof.
    apply le_of_sub_nonneg. refine (Rle_trans _ _ _ _ (score_fall_lower k hk)).
    pose proof (Rlt_le_incl _ _ (step_size_pos γ hγ0 hγ1)) as he.
    pose proof (softmax_nonneg acts ne (th k) x a) as hp.
    exact (Rmult_le_pos _ _ he (Rmult_le_pos _ _ (hμ0 x) (Rmult_le_pos _ _ hp (Rlt_le_incl _ _ hc)))).
  Qed.

  (** * 2. Every score bounded while [a]'s stays above [L] *)

  Context (L : R) (hL : forall k, (T <= k)%nat -> L ≤ th k x a).

  Lemma score_trail (b : A x) (i : InList b (acts x)) (k : nat) (hk : (T <= k)%nat)
    : Rmin L (th T x b) - fall_coef - pay_coef * (th T x a - th k x a) ≤ th k x b.
  Proof.
    induction hk as [| k hk IH].
    - exact (trail_base _ _ _ _ _ (Rmin_r _ _) fall_coef_nonneg).
    - pose proof (score_fall_le k b) as h1.
      destruct (Rle_lt_dec (th k x b) L) as [hb | hb].
      + (** At or below [L], the fall of [b] is paid by that of [a]. *)
        pose proof (weight_mono k b (Rle_trans _ _ _ hb (hL k hk))) as hw.
        exact (trail_low _ _ _ _ _ _ _ _ _ h1 (Rmult_le_compat_l _ _ _ fall_coef_nonneg hw)
                 (score_fall_pays k hk) IH).
      + (** Above [L], [b] falls by at most [fall_coef] in one step. *)
        pose proof (Rmult_le_compat_l _ _ _ fall_coef_nonneg
                      (weight_le_one t reward acts ne γ hγ0 hγ1 μ θ1 x k b i)) as h2.
        assert (e : fall_coef * 1 = fall_coef) by ring_paths. rewrite e in h2.
        pose proof (shrinking_from (fun k => th k x a) T score_falls (S k) (leq_succ_r hk)) as h5.
        exact (trail_high _ _ _ _ _ _ _ h1 h2 hb (sub_le_sub _ _ _ (Rmin_l _ _))
                 (Rmult_le_pos _ _ pay_coef_nonneg (sub_nonneg_of_le _ _ h5))).
  Qed.

  Theorem scores_bounded
    : {B : R & forall b k, InList b (acts x) -> (T <= k)%nat -> B ≤ th k x b}.
  Proof.
    destruct (list_lower (acts x) (th T x)) as [m0 hm0].
    exists (Rmin L m0 - fall_coef - pay_coef * (th T x a - L)). intros b k i hk.
    refine (Rle_trans _ _ _ _ (score_trail b i k hk)). apply trail_combine.
    - exact (Rmin_glb _ _ _ (Rmin_l _ _) (Rle_trans _ _ _ (Rmin_r _ _) (hm0 b i))).
    - exact (Rmult_le_compat_l _ _ _ pay_coef_nonneg (sub_le_sub_l _ _ _ (hL k hk))).
  Qed.

End Trail.

(** * 3. Examples *)

Example fall_coef_unfold (γ : R) : fall_coef γ = step_size γ * (/ (1 - γ) * / (1 - γ)).
Proof. reflexivity. Qed.

Example pay_coef_unfold (γ : R) (μ : Unit -> R) (c : R)
  : pay_coef γ μ tt c = / (1 - γ) * / (1 - γ) / (μ tt * c).
Proof. reflexivity. Qed.
