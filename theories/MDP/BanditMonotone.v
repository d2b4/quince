(** Exact softmax policy gradient on a bandit, from any start, for any
    step [0 < η < 2]: the value increases by at least [c G_t], with
    [c = η (1 - η/2) > 0] and [G_t] the squared gradient, so the squared
    gradients from any time on are summable; and two facts used with it,
    [π(a) = e^{θ(a) - θ(b)} π(b)] and [e^{-x} ≤ 1 - x/3] on [[0, 2]].
    BanditPotential, BanditTrail and BanditStall build on them. Example:
    [e^{-x}] at [x = 0].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 5 (page 4), whose proof cites the asymptotic
    convergence of Agarwal, Kakade, Lee and Mahajan (2021); the argument
    here differs; nothing copied.

    Contents:
    1. Softmax ratios and an exponential bound
    2. The value increases
    3. Examples

    Layer: MDP.
    Dependencies: BanditLists, BanditAscent, BanditSmooth,
    BanditSoftmax, SoftmaxPolicy, SoftmaxPartial, SoftmaxGradient,
    StochasticPolicy; Analysis Exp; Combinatorics ListSum; Reals Axioms,
    Ring, Order, Inequalities, Abs, AbsTriangle, MinMax; Numbers
    Linarith; Hierarchy Operations, Notations, Orders, Ring, OrderedRing,
    OrderedField, RangeSum; HoTT Basics, Types, Truncations, Spaces.List,
    Spaces.Nat, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  RangeSum.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import StochasticPolicy SoftmaxPolicy SoftmaxPartial SoftmaxGradient
  BanditSoftmax BanditSmooth BanditAscent BanditLists.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Softmax ratios and an exponential bound *)

Lemma Rmult_le_reg_pos (x a b : R) (hx : 0 < x) (h : x * a ≤ x * b) : a ≤ b.
Proof.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hx)) h) as k.
  assert (e : forall z, / x * (x * z) = z).
  { intros z. transitivity ((/ x * x) * z); [ring_paths |].
    rewrite (Rinv_l_left x (Rlt_neq _ hx)). ring_paths. }
  rewrite !e in k. exact k.
Qed.

(** [e^{-x} ≤ 1 - x/3] on [[0, 2]], from [e^{-x} (1 + x) ≤ 1]. *)
Lemma exp_neg_le (x : R) (h0 : 0 ≤ x) (h2 : x ≤ 2) : exp (0 - x) ≤ 1 - x / 3.
Proof.
  pose proof (exp_ineq1_le x) as k.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (0 - x))) k) as k1.
  assert (e : exp (0 - x) * exp x = 1).
  { rewrite <- exp_plus. refine (_ @ exp_0). apply ap. ring_paths. }
  rewrite e in k1.
  assert (hx : 0 < 1 + x) by linarith.
  assert (h3 : (0 : R) < 3) by (pose proof Rlt_0_2; pose proof Rlt_0_1; linarith).
  apply (Rmult_le_reg_pos (1 + x)); [exact hx |].
  assert (e2 : (1 + x) * (1 - x / 3) = 1 + x * (2 - x) / 3).
  { field_paths. exact (Rlt_Req_neq' _ h3). }
  rewrite e2.
  pose proof (Rmult_le_pos _ _ h0 (ltac:(linarith) : 0 ≤ 2 - x)) as k2.
  pose proof (Rmult_le_pos _ _ k2 (Rlt_le_incl _ _ (Rinv_pos 3 h3))) as k3.
  assert (e3 : (1 + x) * exp (0 - x) = exp (0 - x) * (1 + x)) by ring_paths.
  rewrite e3. clear e e2 e3.
  change (x * (2 - x) / 3) with (x * (2 - x) * / 3). linarith.
Qed.

Section Ratios.

  Context {B : Type} (l : list B) (ne : l <> nil).

  Lemma bandit_pi_pos (θ : B -> R) (a : B) : 0 < bandit_pi l θ a.
  Proof.
    unfold bandit_pi, softmax_weight.
    exact (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos _ (fun _ => ne) _ _))).
  Qed.

  (** [π(a) = e^{θ(a) - θ(b)} π(b)]. *)
  Lemma bandit_pi_ratio (θ : B -> R) (a b : B)
    : bandit_pi l θ a = exp (θ a - θ b) * bandit_pi l θ b.
  Proof.
    unfold bandit_pi, softmax_weight. cbv beta.
    assert (e : exp (θ a) = exp (θ a - θ b) * exp (θ b)).
    { rewrite <- exp_plus. apply ap. ring_paths. }
    rewrite e. ring_paths.
  Qed.

End Ratios.

(** * 2. The value increases *)

Section Monotone.

  Context `{Funext} `{ExcludedMiddle} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 < η) (hη2 : η < 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R).

  Local Notation th t := (bandit_iter l r η θ1 t).
  Local Notation V t := (bandit_value l r (th t)).
  Local Notation p t := (bandit_pi l (th t)).
  Local Notation g t := (bandit_grad l r (th t)).
  Local Notation G t := (list_sum (list_map (fun b => g t b * g t b) l)).
  Local Notation K := (INR (length l)).

  Lemma iter_succ (t : nat) (a : B) : th (S t) a = th t a + η * (p t a * (r a - V t)).
  Proof. reflexivity. Qed.

  Lemma coef_pos : 0 < ascent_coef η.
  Proof.
    unfold ascent_coef. apply Rmult_lt_0_compat; [exact hη0 |].
    assert (e : 1 - η / 2 = (2 - η) * / 2).
    { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
    rewrite e. exact (Rmult_lt_0_compat _ _ (ltac:(linarith) : 0 < 2 - η) (Rinv_pos _ Rlt_0_2)).
  Qed.

  Lemma G_nonneg (t : nat) : 0 ≤ G t.
  Proof. apply list_sum_map_nonneg. intros b. exact (Rle_0_sqr _). Qed.

  Lemma value_step (t : nat) : V t + ascent_coef η * G t ≤ V (S t).
  Proof. exact (bandit_update_improves l ne r hr0 hr1 η (th t)). Qed.

  Lemma value_mono (t : nat) : V t ≤ V (S t).
  Proof.
    pose proof (value_step t) as h.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ coef_pos) (G_nonneg t)). linarith.
  Qed.

  Lemma value_mono_le (s t : nat) (h : (s <= t)%nat) : V s ≤ V t.
  Proof.
    induction h as [| t h IH]; [exact (Rle_refl _) |].
    exact (Rle_trans _ _ _ IH (value_mono t)).
  Qed.

  Lemma value_bounds (t : nat) : (0 ≤ V t) * (V t ≤ 1).
  Proof. exact (bandit_value_bounds l ne r hr0 hr1 (th t)). Qed.

  (** The squared gradients from [t₀] are summable. *)
  Lemma grad_sum (t0 N : nat)
    : ascent_coef η * sum_range (fun k => G (k + t0)%nat) N ≤ 1.
  Proof.
    assert (h : ascent_coef η * sum_range (fun k => G (k + t0)%nat) N ≤ V (N + t0)%nat - V t0).
    { induction N as [| N IH].
      - change (ascent_coef η * 0 ≤ V t0 - V t0).
        refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_refl 0))); ring_paths.
      - change (ascent_coef η * (sum_range (fun k => G (k + t0)%nat) N + G (N + t0)%nat)
                ≤ V (S (N + t0)) - V t0).
        pose proof (value_step (N + t0)%nat) as k.
        assert (e : ascent_coef η * (sum_range (fun k => G (k + t0)%nat) N + G (N + t0)%nat)
                    = ascent_coef η * sum_range (fun k => G (k + t0)%nat) N
                      + ascent_coef η * G (N + t0)%nat) by ring_paths.
        rewrite e. linarith. }
    destruct (value_bounds (N + t0)%nat) as [_ b1]. destruct (value_bounds t0) as [b0 _].
    linarith.
  Qed.

End Monotone.

(** * 3. Examples *)

(** At [x = 0] both sides of the exponential bound are 1. *)
Example exp_neg_le_zero : exp (0 - 0) = 1 - 0 / 3.
Proof.
  transitivity (exp 0); [apply ap; ring_paths |]. rewrite exp_0. ring_paths.
Qed.
