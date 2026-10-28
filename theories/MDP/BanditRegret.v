(** The summed gaps of exact softmax policy gradient on a bandit, from
    scores that rank an optimal arm first. With [K] listed arms,
    [K π_s(a⋆) ≥ 1] turns [BanditAscent]'s step into
    [c δ_s² ≤ K² (δ_s - δ_{s+1})], [c = η (1 - η/2)]; summing and
    telescoping gives [c Σ_{s<T} δ_s² ≤ K²], and Cauchy–Schwarz
    [c (Σ_{s<T} δ_s)² ≤ K² T]. At [η = 2/5], [c = 8/25], so
    [Σ_{s<T} δ_s ≤ K √(5T)]; summing [BanditRanked]'s rate
    [δ_s ≤ 5K²/(s + 1)] over [s ≥ 1], with the harmonic sums at most
    [ln] ([Analysis/HarmonicSeries.harmonic_ln_upper]), gives
    [Σ_{s≤T} δ_s ≤ 5K² ln (T + 1) + 1], the [1] being [δ_0]. Their
    minimum is Mei et al.'s bound on the sum of the gaps. Example: with
    no steps the summed gaps are the empty sum [0].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, theorem 3 (its bound on
    [Σ_{t=1}^T (π* - π_{θ_t})ᵀ r], p. 4) and lemma 4's second part
    (proved on pp. 14-15 and 19), for the statements; nothing copied.
    Their [t] is [s + 1], and their [T] terms are [S T] here in the
    [log] bound. With smoothness constant [1] in place of their [5/2],
    the [√] bound's constant is [25/8 ≤ 5].

    Contents:
    1. The summed squared gaps
    2. At Mei et al.'s step
    3. Examples

    Layer: MDP.
    Dependencies: BanditRanked, BanditAscent, BanditSoftmax; Analysis
    HarmonicSeries, SquareSums, AbelSummation, Sqrt, Ln; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, MinMax; Numbers Linarith;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, RangeSum,
    List; HoTT Basics, Types, Spaces.Nat, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders Monoid Ring RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt SquareSums AbelSummation HarmonicSeries.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditRanked.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The summed squared gaps *)

Section Regret.

  Context `{Funext} `{ExcludedMiddle} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r η θ1 s)).
  Local Notation K := (INR (length l)).

  (** Mei et al.'s lemma 4, one step: [c δ_s² ≤ K² (δ_s - δ_{s+1})]. *)
  Lemma bandit_gap_step_ranked (s : nat)
    : ascent_coef η * (δ s * δ s) ≤ K * K * (δ s - δ (S s)).
  Proof.
    pose proof (bandit_gap_step l ne r hr0 hr1 η hη0 hη2 astar ia (bandit_iter l r η θ1 s)) as h.
    change (bandit_update l r η (bandit_iter l r η θ1 s)) with (bandit_iter l r η θ1 (S s)) in h.
    pose proof (bandit_iter_pi_lower l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 hθ1 s) as hp.
    pose proof (fst (ascent_coef_bounds η hη0 hη2)) as hc.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 s))) as hd.
    set (p := bandit_pi l (bandit_iter l r η θ1 s) astar) in *.
    set (d := δ s) in *. set (d' := δ (S s)) in *. set (c := ascent_coef η) in *.
    assert (hKp : 1 ≤ (K * p) * (K * p)).
    { assert (h0 : 0 ≤ K * p) by linarith.
      pose proof (Rmult_le_compat_l _ _ _ h0 hp) as q.
      assert (e : K * p * 1 = K * p) by ring_paths. rewrite e in q. linarith. }
    assert (hcd : 0 ≤ c * (d * d)) by exact (Rmult_le_pos _ _ hc (Rle_0_sqr d)).
    pose proof (Rmult_le_compat_l _ _ _ hcd hKp) as q1.
    assert (hx : c * ((p * d) * (p * d)) ≤ d - d') by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr K) hx) as q2.
    assert (e1 : c * (d * d) * 1 = c * (d * d)) by ring_paths.
    assert (e2 : c * (d * d) * ((K * p) * (K * p)) = K * K * (c * ((p * d) * (p * d))))
      by ring_paths.
    rewrite e1, e2 in q1. clearbody p d d' c. linarith.
  Qed.

  (** Summed and telescoped, with [δ_0 ≤ 1] and [δ_T ≥ 0]. *)
  Theorem bandit_gap_sq_sum (T : nat)
    : ascent_coef η * sum_range (fun s => δ s * δ s) T ≤ K * K.
  Proof.
    rewrite sum_range_mult_l.
    refine (Rle_trans _ _ _ (sum_range_le _ _ T (fun s _ => bandit_gap_step_ranked s)) _).
    rewrite <- sum_range_mult_l.
    rewrite (sum_range_telescope (fun s => δ s) T).
    pose proof (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 O)) as h0.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt (bandit_iter l r η θ1 T))) as hT.
    pose proof (Rle_0_sqr K) as hK.
    assert (q : δ O - δ T ≤ 1) by (destruct h0; linarith).
    pose proof (Rmult_le_compat_l _ _ _ hK q) as q'.
    refine (Rle_rewrite_r _ q'). ring_paths.
  Qed.

  (** Cauchy–Schwarz: [c (Σ_{s<T} δ_s)² ≤ K² T]. *)
  Theorem bandit_regret_sq (T : nat)
    : ascent_coef η * (sum_range (fun s => δ s) T * sum_range (fun s => δ s) T)
      ≤ K * K * INR T.
  Proof.
    pose proof (fst (ascent_coef_bounds η hη0 hη2)) as hc.
    pose proof (Rmult_le_compat_l _ _ _ hc (sum_square_le (fun s => δ s) T)) as q1.
    pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg T) (bandit_gap_sq_sum T)) as q2.
    refine (Rle_trans _ _ _ q1 (Rle_rewrite_l _ (Rle_rewrite_r _ q2))); ring_paths.
  Qed.

End Regret.

(** * 2. At Mei et al.'s step *)

Section Mei.

  Context `{Funext} `{ExcludedMiddle} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r (2 / 5) θ1 s)).
  Local Notation K := (INR (length l)).

  Let hη0 : 0 ≤ 2 / 5. Proof. linarith. Qed.
  Let hη2 : 2 / 5 ≤ 2. Proof. linarith. Qed.

  (** [Σ_{s<T} δ_s ≤ K √(5T)]. *)
  Theorem bandit_regret_sqrt (T : nat)
    : sum_range (fun s => δ s) T ≤ K * sqrt (5 * INR T).
  Proof.
    pose proof (bandit_regret_sq l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1 T) as h.
    unfold ascent_coef in h.
    pose proof (INR_nonneg T) as hT. pose proof (INR_nonneg (length l)) as hK.
    set (S := sum_range (fun s => δ s) T) in *.
    assert (hY : 0 ≤ K * K * INR T) by exact (Rmult_le_pos _ _ (Rle_0_sqr K) hT).
    assert (q : S * S ≤ K * K * (5 * INR T)).
    { assert (e : K * K * (5 * INR T) = 5 * (K * K * INR T)) by ring_paths.
      rewrite e. clearbody S. linarith. }
    refine (Rle_trans _ _ _ (Rle_abs S) (Rle_rewrite_r _ (abs_le_sqrt _ _ q))).
    assert (h5 : 0 ≤ 5 * INR T) by linarith.
    rewrite (sqrt_mult_nonneg _ _ (Rle_0_sqr K) h5), (sqrt_square _ hK). reflexivity.
  Qed.

  (** [Σ_{s≤T} δ_s ≤ 5K² ln (T + 1) + 1]. *)
  Theorem bandit_regret_log (T : nat)
    : sum_range (fun s => δ s) (S T) ≤ 5 * (K * K) * ln (INR (S T)) + 1.
  Proof.
    unfold sum_range. rewrite fold_range_shift.
    change (fold_range plus 0 (fun i => δ (S i)) T) with (sum_range (fun s => δ (S s)) T).
    pose proof (snd (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt
                       (bandit_iter l r (2 / 5) θ1 O))) as h0.
    assert (hs : forall s, δ (S s) ≤ 5 * (K * K) * / INR (S (S s))).
    { intros s.
      pose proof (bandit_rate_mei l ne r hr0 hr1 astar ia hopt θ1 hθ1 (S s)) as q.
      pose proof (INR_S_pos (S s)) as p.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ p)) q) as q'.
      refine (Rle_rewrite_l _ q'). field_paths. exact (Rlt_Req_neq' _ p). }
    pose proof (sum_range_le _ _ T (fun s _ => hs s)) as q1.
    rewrite <- sum_range_mult_l in q1.
    assert (h5 : 0 ≤ 5 * (K * K)).
    { assert (h5' : 0 ≤ 5) by linarith. exact (Rmult_le_pos _ _ h5' (Rle_0_sqr K)). }
    pose proof (Rmult_le_compat_l _ _ _ h5 (harmonic_ln_upper T)) as q2.
    linarith.
  Qed.

  (** Mei et al.'s theorem 3, the bound on the sum of the gaps. *)
  Corollary bandit_regret_mei (T : nat)
    : sum_range (fun s => δ s) (S T)
      ≤ Rmin (K * sqrt (5 * INR (S T))) (5 * (K * K) * ln (INR (S T)) + 1).
  Proof.
    exact (Rmin_glb _ _ _ (bandit_regret_sqrt (S T)) (bandit_regret_log T)).
  Qed.

End Mei.

(** * 3. Examples *)

Section Examples.

  Context {B : Type} (b : B).

  (** With no steps, the summed gaps are empty. *)
  Example bandit_regret_empty (θ : B -> R)
    : sum_range (fun s => bandit_gap [b] θ b (bandit_iter [b] θ (2 / 5) θ s)) O = 0.
  Proof. reflexivity. Qed.

End Examples.
