(** The softmax bandit: one state, rewards [r(a)] on a nonempty listed
    support of arms, and the expected reward
    [V(θ) = Σ_a π_θ(a) r(a)] of the softmax policy
    [π_θ(a) = exp θ(a) / Σ_b exp θ(b)], the case of [SoftmaxPolicy]
    with one state and discount 0. Write [E_θ f = Σ_a π_θ(a) f(a)] and
    [Cov_θ(d, f) = E_θ(d f) - E_θ d E_θ f]. Along the line [θ + v d],
    [E f] has derivative [Cov(d, f)], since each weight has derivative
    [π(a) (d(a) - E d)]. So [V] has derivative [Cov(d, r)], which is
    [Σ_a g_θ(a) d(a)] for the softmax gradient
    [g_θ(a) = π_θ(a) (r(a) - V(θ))], and second derivative
    [E((d - E d)² (r - V))], by differentiating the covariance once
    more. Examples: on a one-arm support every mean is the value at the
    arm, so the gradient, the slope and the curvature vanish.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, equation (10), for the gradient;
    nothing copied.

    Contents:
    1. Means against the softmax weights
    2. Their derivatives along a line of scores
    3. The expected reward and its first two derivatives
    4. Examples

    Layer: MDP.
    Dependencies: SoftmaxPolicy, StochasticPolicy, SoftmaxPartial;
    Analysis Derivatives, LimitFiniteSum, Exp; Combinatorics ListSum, ListSumMap;
    Reals Axioms, Ring, Order, Inequalities; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField; HoTT
    Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Derivatives LimitFiniteSum.
From Quince.MDP Require Import StochasticPolicy SoftmaxPolicy SoftmaxPartial.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Means against the softmax weights *)

Lemma list_sum_map_le_inlist {B : Type} (l : list B) (f g : B -> R)
  (h : forall b, InList b l -> f b ≤ g b)
  : list_sum (list_map f l) ≤ list_sum (list_map g l).
Proof.
  induction l as [| c l IH]; [exact (Rle_refl 0) |].
  change (f c + list_sum (list_map f l) ≤ g c + list_sum (list_map g l)).
  pose proof (h c (inl idpath)). pose proof (IH (fun b i => h b (inr i))). linarith.
Qed.

Lemma list_sum_map_zero {B : Type} (l : list B) : list_sum (list_map (fun _ : B => 0) l) = 0.
Proof.
  induction l as [| c l IH]; [reflexivity |].
  change (0 + list_sum (list_map (fun _ => 0) l) = 0). rewrite IH. ring_paths.
Qed.

Section Means.

  Context {B : Type} (l : list B) (ne : l <> nil).

  Definition bandit_pi (θ : B -> R) (a : B) : R
    := softmax_weight (fun _ : Unit => l) (fun _ => θ) tt a.

  Definition bandit_mean (θ f : B -> R) : R := list_sum (list_map (fun b => bandit_pi θ b * f b) l).

  Definition bandit_cov (θ d f : B -> R) : R
    := bandit_mean θ (fun b => d b * f b) - bandit_mean θ d * bandit_mean θ f.

  Lemma bandit_pi_nonneg (θ : B -> R) (a : B) : 0 ≤ bandit_pi θ a.
  Proof. exact (softmax_nonneg (fun _ => l) (fun _ => ne) (fun _ => θ) tt a). Qed.

  Lemma bandit_pi_sum (θ : B -> R) : list_sum (list_map (bandit_pi θ) l) = 1.
  Proof. exact (softmax_sum (fun _ => l) (fun _ => ne) (fun _ => θ) tt). Qed.

  Lemma bandit_pi_le_one (θ : B -> R) (a : B) (i : InList a l) : bandit_pi θ a ≤ 1.
  Proof.
    rewrite <- (bandit_pi_sum θ).
    exact (list_sum_map_inlist l (bandit_pi θ) (bandit_pi_nonneg θ) a i).
  Qed.

  Lemma bandit_mean_ext (θ f g : B -> R) (h : forall b, f b = g b)
    : bandit_mean θ f = bandit_mean θ g.
  Proof. apply list_sum_map_ext'. intros b. rewrite h. reflexivity. Qed.

  Lemma bandit_mean_plus (θ f g : B -> R)
    : bandit_mean θ (fun b => f b + g b) = bandit_mean θ f + bandit_mean θ g.
  Proof.
    unfold bandit_mean. rewrite <- list_sum_map_plus.
    apply list_sum_map_ext'. intros b. ring_paths.
  Qed.

  Lemma bandit_mean_scal (θ : B -> R) (c : R) (f : B -> R)
    : bandit_mean θ (fun b => c * f b) = c * bandit_mean θ f.
  Proof.
    unfold bandit_mean. rewrite <- list_sum_map_mult_l.
    apply list_sum_map_ext'. intros b. ring_paths.
  Qed.

  Lemma bandit_mean_const (θ : B -> R) (c : R) : bandit_mean θ (fun _ => c) = c.
  Proof.
    unfold bandit_mean.
    transitivity (c * list_sum (list_map (bandit_pi θ) l)).
    - rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros b. ring_paths.
    - rewrite bandit_pi_sum. ring_paths.
  Qed.

  Lemma bandit_mean_nonneg (θ f : B -> R) (hf : forall b, InList b l -> 0 ≤ f b)
    : 0 ≤ bandit_mean θ f.
  Proof.
    refine (Rle_rewrite_l _ (list_sum_map_le_inlist l (fun _ => 0) _ (fun b i => _))).
    - exact (list_sum_map_zero l).
    - exact (Rmult_le_pos _ _ (bandit_pi_nonneg θ b) (hf b i)).
  Qed.

  (** A covariance is a mean of centred products. *)
  Lemma bandit_cov_centred (θ d f : B -> R)
    : bandit_cov θ d f = bandit_mean θ (fun b => (d b - bandit_mean θ d) * f b).
  Proof.
    unfold bandit_cov.
    rewrite (bandit_mean_ext θ (fun b => (d b - bandit_mean θ d) * f b)
               (fun b => d b * f b + (- bandit_mean θ d) * f b) (fun b => ltac:(ring_paths))).
    rewrite bandit_mean_plus, bandit_mean_scal. ring_paths.
  Qed.

  (** * 2. Their derivatives along a line of scores *)

  Context (θ d : B -> R).

  Definition bandit_line (v : R) (a : B) : R := θ a + v * d a.

  Lemma derivable_bandit_pi (a : B) (u : R)
    : derivable_pt_lim (fun v => bandit_pi (bandit_line v) a) u
        (bandit_pi (bandit_line u) a * (d a - bandit_mean (bandit_line u) d)).
  Proof. exact (derivable_softmax (fun _ => l) (fun _ => ne) (fun _ => θ) (fun _ => d) tt a u). Qed.

  Theorem derivable_bandit_mean (f : B -> R) (u : R)
    : derivable_pt_lim (fun v => bandit_mean (bandit_line v) f) u (bandit_cov (bandit_line u) d f).
  Proof.
    rewrite bandit_cov_centred.
    refine (derivable_pt_lim_list_sum l (fun b v => bandit_pi (bandit_line v) b * f b) _ u
              (fun b => _)).
    refine (transport (derivable_pt_lim _ u) _
              (derivable_pt_lim_mult _ _ u _ _ (derivable_bandit_pi b u)
                 (derivable_pt_lim_const (f b) u))).
    ring_paths.
  Qed.

End Means.

(** * 3. The expected reward and its first two derivatives *)

Section Value.

  Context {B : Type} (l : list B) (ne : l <> nil) (r : B -> R).

  Definition bandit_value (θ : B -> R) : R := bandit_mean l θ r.

  (** The softmax gradient, Mei et al.'s equation (10). *)
  Definition bandit_grad (θ : B -> R) (a : B) : R := bandit_pi l θ a * (r a - bandit_value θ).

  Lemma bandit_cov_grad (θ d : B -> R)
    : bandit_cov l θ d r = list_sum (list_map (fun b => bandit_grad θ b * d b) l).
  Proof.
    rewrite (bandit_cov_centred l).
    transitivity (bandit_mean l θ (fun b => d b * r b) - bandit_value θ * bandit_mean l θ d).
    - rewrite (bandit_mean_ext l θ (fun b => (d b - bandit_mean l θ d) * r b)
                 (fun b => d b * r b + (- bandit_mean l θ d) * r b) (fun b => ltac:(ring_paths))).
      rewrite (bandit_mean_plus l), (bandit_mean_scal l). unfold bandit_value. ring_paths.
    - unfold bandit_grad, bandit_mean.
      rewrite <- list_sum_map_mult_l, <- list_sum_map_minus.
      apply list_sum_map_ext'. intros b. ring_paths.
  Qed.

  Context (θ d : B -> R).

  Let line := bandit_line θ d.
  Let E (v : R) (f : B -> R) : R := bandit_mean l (line v) f.

  (** The first derivative along [d]. *)
  Definition bandit_slope (v : R) : R := bandit_cov l (line v) d r.

  (** The second derivative along [d]. *)
  Definition bandit_curvature (v : R) : R
    := E v (fun b => (d b - E v d) * (d b - E v d) * (r b - E v r)).

  Theorem derivable_bandit_value (u : R)
    : derivable_pt_lim (fun v => bandit_value (line v)) u (bandit_slope u).
  Proof. exact (derivable_bandit_mean l ne θ d r u). Qed.

  Theorem derivable_bandit_slope (u : R)
    : derivable_pt_lim bandit_slope u (bandit_curvature u).
  Proof.
    pose proof (derivable_bandit_mean l ne θ d (fun b => d b * r b) u) as h1.
    pose proof (derivable_bandit_mean l ne θ d d u) as h2.
    pose proof (derivable_bandit_mean l ne θ d r u) as h3.
    refine (transport (derivable_pt_lim _ u) _
              (derivable_pt_lim_minus _ _ u _ _ h1 (derivable_pt_lim_mult _ _ u _ _ h2 h3))).
    unfold bandit_curvature, bandit_cov. subst E line. cbv beta.
    set (M := bandit_mean l (bandit_line θ d u)). set (D := M d). set (Rr := M r).
    assert (e : M (fun b => (d b - D) * (d b - D) * (r b - Rr))
                = M (fun b => d b * (d b * r b) + ((- Rr) * (d b * d b)
                      + ((- (2 * D)) * (d b * r b) + ((D * D) * r b
                      + ((2 * D * Rr) * d b + (fun _ => - (D * D * Rr)) b)))))).
    { apply (bandit_mean_ext l). intros b. ring_paths. }
    rewrite e. subst M.
    rewrite !(bandit_mean_plus l), !(bandit_mean_scal l), (bandit_mean_const l ne).
    fold Rr D. clearbody D Rr. ring_paths.
  Qed.

End Value.

(** * 4. Examples *)

Section Examples.

  Context {B : Type} (b : B) (r θ d : B -> R).

  Example bandit_line_zero (a : B) : bandit_line θ d 0 a = θ a.
  Proof. unfold bandit_line. ring_paths. Qed.

  (** On a one-arm support every mean is the value at the arm. *)
  Example bandit_mean_one (φ f : B -> R) : bandit_mean [b] φ f = f b.
  Proof.
    unfold bandit_mean. change (bandit_pi [b] φ b * f b + 0 = f b).
    pose proof (softmax_one (X := Unit) (fun _ => b) (fun _ => φ) tt) as h.
    change (bandit_pi [b] φ b = 1) in h. rewrite h. ring_paths.
  Qed.

  Example bandit_cov_one (φ f : B -> R) : bandit_cov [b] φ d f = 0.
  Proof. unfold bandit_cov. rewrite !bandit_mean_one. ring_paths. Qed.

  Example bandit_value_one : bandit_value [b] r θ = r b.
  Proof. exact (bandit_mean_one θ r). Qed.

  Example bandit_grad_one : bandit_grad [b] r θ b = 0.
  Proof. unfold bandit_grad. rewrite bandit_value_one. ring_paths. Qed.

  Example bandit_slope_one (v : R) : bandit_slope [b] r θ d v = 0.
  Proof. exact (bandit_cov_one _ r). Qed.

  Example bandit_curvature_one (v : R) : bandit_curvature [b] r θ d v = 0.
  Proof. unfold bandit_curvature. rewrite !bandit_mean_one. ring_paths. Qed.

End Examples.
