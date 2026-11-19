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

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Analysis Require Import Derivatives LimitFiniteSum.
From Quince.MDP Require Import SoftmaxPolicy.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Means against the softmax weights *)

Section Means.

  Context {B : Type} (l : list B) (ne : l <> nil).

  Definition bandit_pi `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R) (a : B) : R
    := softmax_weight (fun _ : Unit => l) (fun _ => θ) tt a.

  Definition bandit_mean `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ f : B -> R) : R := list_sum (list_map (fun b => bandit_pi θ b * f b) l).

  Definition bandit_cov `{lem : ExcludedMiddle} `{ua : Univalence} (θ d f : B -> R) : R
    := bandit_mean θ (fun b => d b * f b) - bandit_mean θ d * bandit_mean θ f.

  Lemma bandit_pi_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (a : B) : 0 ≤ bandit_pi θ a.
  Proof. exact (softmax_nonneg (fun _ => l) (fun _ => ne) (fun _ => θ) tt a). Qed.

  Lemma bandit_pi_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : list_sum (list_map (bandit_pi θ) l) = 1.
  Proof. exact (softmax_sum (fun _ => l) (fun _ => ne) (fun _ => θ) tt). Qed.

  Lemma bandit_pi_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (a : B) (i : InList a l) : bandit_pi θ a ≤ 1.
  Proof.
    rewrite <- (bandit_pi_sum θ).
    exact (list_sum_map_inlist_le (bandit_pi θ) l (fun b _ => (bandit_pi_nonneg θ) b) a i).
  Qed.

  Lemma bandit_mean_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ f g : B -> R) (h : forall b, f b = g b)
    : bandit_mean θ f = bandit_mean θ g.
  Proof. apply list_sum_map_ext. intros b _. rewrite h. reflexivity. Qed.

  Lemma bandit_mean_plus `{lem : ExcludedMiddle} `{ua : Univalence} (θ f g : B -> R)
    : bandit_mean θ (fun b => f b + g b) = bandit_mean θ f + bandit_mean θ g.
  Proof.
    unfold bandit_mean. rewrite <- list_sum_map_plus.
    apply list_sum_map_ext. intros b _. cring_paths.
  Qed.

  Lemma bandit_mean_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (c : R) (f : B -> R)
    : bandit_mean θ (fun b => c * f b) = c * bandit_mean θ f.
  Proof.
    unfold bandit_mean. rewrite <- list_sum_map_mult_l.
    apply list_sum_map_ext. intros b _. cring_paths.
  Qed.

  Lemma bandit_mean_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (c : R) : bandit_mean θ (fun _ => c) = c.
  Proof.
    unfold bandit_mean.
    transitivity (c * list_sum (list_map (bandit_pi θ) l)).
    - rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros b _. cring_paths.
    - rewrite bandit_pi_sum. cring_paths.
  Qed.

  Lemma bandit_mean_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ f : B -> R) (hf : forall b, InList b l -> 0 ≤ f b)
    : 0 ≤ bandit_mean θ f.
  Proof.
    refine (Rle_rewrite_l _ (list_sum_map_le (fun _ => 0) _ l (fun b i => _))).
    - exact (list_sum_map_zero l).
    - exact (Rmult_le_pos _ _ (bandit_pi_nonneg θ b) (hf b i)).
  Qed.

  (** A covariance is a mean of centred products. *)
  Lemma bandit_cov_centred `{lem : ExcludedMiddle} `{ua : Univalence} (θ d f : B -> R)
    : bandit_cov θ d f = bandit_mean θ (fun b => (d b - bandit_mean θ d) * f b).
  Proof.
    unfold bandit_cov.
    rewrite (bandit_mean_ext θ (fun b => (d b - bandit_mean θ d) * f b)
               (fun b => d b * f b + (- bandit_mean θ d) * f b) (fun b => ltac:(cbv beta; cring_paths))).
    rewrite bandit_mean_plus, bandit_mean_scal. cring_paths.
  Qed.

  (** * 2. Their derivatives along a line of scores *)

  Context (θ d : B -> R).

  Definition bandit_line (v : R) (a : B) : R := θ a + v * d a.

  Lemma derivable_bandit_pi `{lem : ExcludedMiddle} `{ua : Univalence} (a : B) (u : R)
    : derivable_pt_lim (fun v => bandit_pi (bandit_line v) a) u
        (bandit_pi (bandit_line u) a * (d a - bandit_mean (bandit_line u) d)).
  Proof. exact (derivable_softmax (fun _ => l) (fun _ => ne) (fun _ => θ) (fun _ => d) tt a u). Qed.

  Theorem derivable_bandit_mean `{lem : ExcludedMiddle} `{ua : Univalence} (f : B -> R) (u : R)
    : derivable_pt_lim (fun v => bandit_mean (bandit_line v) f) u (bandit_cov (bandit_line u) d f).
  Proof.
    rewrite bandit_cov_centred.
    refine (derivable_pt_lim_list_sum l (fun b v => bandit_pi (bandit_line v) b * f b) _ u
              (fun b => _)).
    refine (transport (derivable_pt_lim _ u) _
              (derivable_pt_lim_mult _ _ u _ _ (derivable_bandit_pi b u)
                 (derivable_pt_lim_const (f b) u))).
    cring_paths.
  Qed.

End Means.

(** * 3. The expected reward and its first two derivatives *)

Section Value.

  Context {B : Type} (l : list B) (ne : l <> nil) (r : B -> R).

  Definition bandit_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : R := bandit_mean l θ r.

  (** The softmax gradient, Mei et al.'s equation (10). *)
  Definition bandit_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (a : B) : R := bandit_pi l θ a * (r a - bandit_value θ).

  Lemma bandit_cov_grad `{lem : ExcludedMiddle} `{ua : Univalence} (θ d : B -> R)
    : bandit_cov l θ d r = list_sum (list_map (fun b => bandit_grad θ b * d b) l).
  Proof.
    rewrite (bandit_cov_centred l).
    transitivity (bandit_mean l θ (fun b => d b * r b) - bandit_value θ * bandit_mean l θ d).
    - rewrite (bandit_mean_ext l θ (fun b => (d b - bandit_mean l θ d) * r b)
                 (fun b => d b * r b + (- bandit_mean l θ d) * r b) (fun b => ltac:(cbv beta; cring_paths))).
      rewrite (bandit_mean_plus l), (bandit_mean_scal l). unfold bandit_value. cring_paths.
    - unfold bandit_grad, bandit_mean.
      rewrite <- list_sum_map_mult_l, <- list_sum_map_minus.
      apply list_sum_map_ext. intros b _. cring_paths.
  Qed.

  Context (θ d : B -> R).

  Let line := bandit_line θ d.
  Let E `{lem : ExcludedMiddle} `{ua : Univalence} (v : R) (f : B -> R) : R := bandit_mean l (line v) f.

  (** The first derivative along [d]. *)
  Definition bandit_slope `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : R) : R := bandit_cov l (line v) d r.

  (** The second derivative along [d]. *)
  Definition bandit_curvature `{lem : ExcludedMiddle} `{ua : Univalence} (v : R) : R
    := E v (fun b => (d b - E v d) * (d b - E v d) * (r b - E v r)).

  Theorem derivable_bandit_value `{lem : ExcludedMiddle} `{ua : Univalence} (u : R)
    : derivable_pt_lim (fun v => bandit_value (line v)) u (bandit_slope u).
  Proof. exact (derivable_bandit_mean l ne θ d r u). Qed.

  Theorem derivable_bandit_slope `{lem : ExcludedMiddle} `{ua : Univalence} (u : R)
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
    { apply (bandit_mean_ext l). intros b. cring_paths. }
    rewrite e. subst M.
    rewrite !(bandit_mean_plus l), !(bandit_mean_scal l), (bandit_mean_const l ne).
    fold Rr D. clearbody D Rr. cring_paths.
  Qed.

End Value.

(** * 4. Examples *)

Section Examples.

  Context {B : Type} (b : B) (r θ d : B -> R).

  Example bandit_line_zero `{ua : Univalence} (a : B) : bandit_line θ d 0 a = θ a.
  Proof. unfold bandit_line. cring_paths. Qed.

  (** On a one-arm support every mean is the value at the arm. *)
  Example bandit_mean_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (φ f : B -> R) : bandit_mean [b] φ f = f b.
  Proof.
    unfold bandit_mean. change (bandit_pi [b] φ b * f b + 0 = f b).
    pose proof (softmax_one (X := Unit) (fun _ => b) (fun _ => φ) tt) as h.
    change (bandit_pi [b] φ b = 1) in h. rewrite h. cring_paths.
  Qed.

  Example bandit_cov_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (φ f : B -> R) : bandit_cov [b] φ d f = 0.
  Proof. unfold bandit_cov. rewrite !bandit_mean_one. cring_paths. Qed.

  Example bandit_value_one `{lem : ExcludedMiddle} `{ua : Univalence} : bandit_value [b] r θ = r b.
  Proof. exact (bandit_mean_one θ r). Qed.

  Example bandit_grad_one `{lem : ExcludedMiddle} `{ua : Univalence} : bandit_grad [b] r θ b = 0.
  Proof. unfold bandit_grad. rewrite bandit_value_one. cring_paths. Qed.

  Example bandit_slope_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : R) : bandit_slope [b] r θ d v = 0.
  Proof. exact (bandit_cov_one _ r). Qed.

  Example bandit_curvature_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : R) : bandit_curvature [b] r θ d v = 0.
  Proof. unfold bandit_curvature. rewrite !bandit_mean_one. cring_paths. Qed.

End Examples.
