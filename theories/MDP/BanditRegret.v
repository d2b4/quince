(** The summed gaps of exact softmax policy gradient on a bandit, from
    scores that rank an optimal arm first. With [K] listed arms,
    [K π_s(a⋆) ≥ 1] ([BanditRanked.bandit_iter_pi_lower]), so [1/K]
    is a lower bound of the optimal arm's weight at every step
    ([BanditRanked.bandit_iter_pi_inv]), and each bound here is
    BanditRegretWeight's at [c = 1/K]: [c δ_s² ≤ K² (δ_s - δ_{s+1})],
    [c = η (1 - η/2)];
    summed and telescoped, [c Σ_{s<T} δ_s² ≤ K²]; by Cauchy–Schwarz
    [c (Σ_{s<T} δ_s)² ≤ K² T]. At [η = 2/5], [c = 8/25], so
    [Σ_{s<T} δ_s ≤ K √(5T)] and [Σ_{s≤T} δ_s ≤ 5K² ln (T + 1) + 1], the
    [1] being [δ_0]. Their minimum is Mei et al.'s bound on the sum of
    the gaps. Example: with no steps the summed gaps are the empty sum
    [0].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, theorem 3 (its bound on
    [Σ_{t=1}^T (π* - π_{θ_t})ᵀ r], p. 4) and lemma 4's second part
    (proved on pp. 14-15 and 19), for the statements, with [1/K] for
    their [c_T]; nothing copied.
    Their [t] is [s + 1], and their [T] terms are [S T] here in the
    [log] bound. With smoothness constant [1] in place of their [5/2],
    the [√] bound's constant is [25/8 ≤ 5].

    Contents:
    1. The summed squared gaps
    2. At Mei et al.'s step
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid
  RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditRanked BanditRegretWeight.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The summed squared gaps *)

Section Regret.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r η θ1 s)).
  Local Notation K := (INR (length l)).

  Let hK `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < K.
  Proof.
    pose proof (bandit_arms_ge_one l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 hθ1). linarith.
  Qed.

  Let hc `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < / K := Rinv_pos _ hK.
  Let hpw `{lem : ExcludedMiddle} `{ua : Univalence} (s : nat) := bandit_iter_pi_inv l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 hθ1 s.

  (** Mei et al.'s lemma 4, one step: [c δ_s² ≤ K² (δ_s - δ_{s+1})],
      BanditRegretWeight's step at [c = 1/K]. *)
  Lemma bandit_gap_step_ranked `{lem : ExcludedMiddle} `{ua : Univalence} (s : nat)
    : ascent_coef η * (δ s * δ s) ≤ K * K * (δ s - δ (S s)).
  Proof.
    pose proof (bandit_gap_step_weight l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 (/ K) hc s
                  (hpw s)) as h.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr K) h) as q.
    refine (Rle_rewrite_l _ q); cfield_paths; repeat split; positivity.
  Qed.

  (** Summed and telescoped: [c Σ_{s<T} δ_s² ≤ K²]. *)
  Theorem bandit_gap_sq_sum `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : ascent_coef η * sum_range (fun s => δ s * δ s) T ≤ K * K.
  Proof.
    pose proof (bandit_gap_sq_sum_weight l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 (/ K) hc T
                  (fun s _ => hpw s)) as h.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr K) h) as q.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ q)); [cfield_paths; exact (Rlt_neq _ hK) | cring_paths].
  Qed.

  (** Cauchy–Schwarz: [c (Σ_{s<T} δ_s)² ≤ K² T]. *)
  Theorem bandit_regret_sq `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : ascent_coef η * (sum_range (fun s => δ s) T * sum_range (fun s => δ s) T)
      ≤ K * K * INR T.
  Proof.
    pose proof (bandit_regret_sq_weight l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 (/ K) hc T
                  (fun s _ => hpw s)) as h.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr K) h) as q.
    refine (Rle_rewrite_l _ q); cfield_paths; repeat split; positivity.
  Qed.

End Regret.

(** * 2. At Mei et al.'s step *)

Section Mei.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar).

  Local Notation δ s := (bandit_gap l r astar (bandit_iter l r (2 / 5) θ1 s)).
  Local Notation K := (INR (length l)).

  Let hη0 `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ 2 / 5. Proof. linarith. Qed.
  Let hη2 `{lem : ExcludedMiddle} `{ua : Univalence} : 2 / 5 ≤ 2. Proof. linarith. Qed.

  Let hK `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < K.
  Proof.
    pose proof (bandit_arms_ge_one l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1). linarith.
  Qed.

  Let hc `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < / K := Rinv_pos _ hK.

  (** [Σ_{s<T} δ_s ≤ K √(5T)], BanditRegretWeight's bound at [c = 1/K]. *)
  Theorem bandit_regret_sqrt `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : sum_range (fun s => δ s) T ≤ K * sqrt (5 * INR T).
  Proof.
    pose proof (bandit_regret_sqrt_weight l ne r hr0 hr1 astar ia hopt θ1 (/ K) hc T
                  (fun s _ => bandit_iter_pi_inv l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1 s))
      as h.
    refine (Rle_rewrite_r _ h). cfield_paths.
    repeat split; apply Rlt_neq; first [exact hK | exact Rlt_0_1].
  Qed.

  (** [Σ_{s≤T} δ_s ≤ 5K² ln (T + 1) + 1], BanditRegretWeight's bound at
      [c = 1/K]. *)
  Theorem bandit_regret_log `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : sum_range (fun s => δ s) (S T) ≤ 5 * (K * K) * ln (INR (S T)) + 1.
  Proof.
    pose proof (bandit_regret_log_weight l ne r hr0 hr1 astar ia hopt θ1 (/ K) hc T
                  (fun s _ => bandit_iter_pi_inv l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1 s))
      as h.
    refine (Rle_rewrite_r _ h). cfield_paths.
    repeat split; apply Rlt_neq; first [exact hK | exact Rlt_0_1].
  Qed.

  (** Mei et al.'s theorem 3, the bound on the sum of the gaps. *)
  Corollary bandit_regret_mei `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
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
  Example bandit_regret_empty `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R)
    : sum_range (fun s => bandit_gap [b] θ b (bandit_iter [b] θ (2 / 5) θ s)) O = 0.
  Proof. reflexivity. Qed.

End Examples.
