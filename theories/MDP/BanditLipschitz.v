(** First-order bounds for the softmax bandit. On listed arms, a mean
    against the softmax weights of a function bounded by [M] in absolute
    value is so bounded; a covariance [Cov(d, f)] with [|d| ≤ m] and
    [|f - c| ≤ M] is at most [2 m M] in absolute value, as it is the
    mean of [(d - E d)(f - c)]. So the derivative of
    [v ↦ E_{θ + v u} f], which is [Cov_{θ + v u}(u, f)], is at most
    [2 m M] for [|u| ≤ m], and the mean is Lipschitz in the scores:
    [|E_{θ + u} f - E_θ f| ≤ 2 m M]. Last, the ascent inequality of
    BanditSmooth scales to rewards in [[0, ρ]]: the quadratic term is
    [ρ Σ_a u(a)² / 2]. MDP/SoftmaxSmooth applies both at every state,
    to the Q-values and to the discounted gradient term. Example: on a
    one-arm support the scores do not move the mean.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, section 3.2.1, for the softmax bandit; nothing copied.

    Contents:
    1. Means and covariances bounded
    2. The mean Lipschitz in the scores
    3. The ascent inequality for rewards in [[0, ρ]]
    4. Examples

    Layer: MDP.
    Dependencies: BanditSoftmax, BanditSmooth, StochasticPolicy; Analysis
    Derivatives, FTC; Combinatorics ListSum, ListSumMap; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField; HoTT
    Basics, Types, Spaces.List, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives FTC.
From Quince.MDP Require Import StochasticPolicy BanditSoftmax BanditSmooth.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Means and covariances bounded *)

Section Lipschitz.

  Context {B : Type} (l : list B) (ne : l <> nil).

  Lemma bandit_mean_abs (θ f : B -> R) (M : R) (hf : forall b, InList b l -> Rabs (f b) ≤ M)
    : Rabs (bandit_mean l θ f) ≤ M.
  Proof.
    pose proof (bandit_mean_nonneg l ne θ (fun b => M + (0 - 1) * f b)
                  (fun b i => ltac:(pose proof (hf b i); pose proof (Rle_abs (f b)); linarith)))
      as h1.
    pose proof (bandit_mean_nonneg l ne θ (fun b => M + 1 * f b)
                  (fun b i => ltac:(pose proof (hf b i); pose proof (Rabs_opp_le (f b)); linarith)))
      as h2.
    rewrite (bandit_mean_plus l), (bandit_mean_scal l), (bandit_mean_const l ne) in h1, h2.
    apply Rabs_le; linarith.
  Qed.

  Lemma bandit_cov_abs (θ d f : B -> R) (m c M : R)
    (hd : forall b, InList b l -> Rabs (d b) ≤ m) (hf : forall b, InList b l -> Rabs (f b - c) ≤ M)
    : Rabs (bandit_cov l θ d f) ≤ 2 * m * M.
  Proof.
    set (D := bandit_mean l θ d).
    assert (hD : Rabs D ≤ m) by exact (bandit_mean_abs θ d m hd).
    assert (e : bandit_cov l θ d f = bandit_mean l θ (fun b => (d b - D) * (f b - c))).
    { rewrite (bandit_cov_centred l).
      rewrite (bandit_mean_ext l θ (fun b => (d b - D) * (f b - c))
                 (fun b => (d b - D) * f b + (- c) * (d b + (0 - 1) * (fun _ => D) b))
                 (fun b => ltac:(cbv beta; ring_paths))).
      rewrite (bandit_mean_plus l), (bandit_mean_scal l), (bandit_mean_plus l),
        (bandit_mean_scal l), (bandit_mean_const l ne).
      unfold D. ring_paths. }
    rewrite e. apply bandit_mean_abs. intros b i.
    rewrite Rabs_mult.
    assert (h1 : Rabs (d b - D) ≤ 2 * m).
    { pose proof (Rabs_triang (d b) (- D)) as t. rewrite Rabs_Ropp in t.
      pose proof (hd b i). linarith. }
    pose proof (Rabs_pos (d b - D)). pose proof (Rabs_pos (f b - c)).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (f b - c)) h1) as h2.
    pose proof (Rmult_le_compat_l (2 * m) _ _ ltac:(linarith) (hf b i)) as h3.
    linarith.
  Qed.

  (** * 2. The mean Lipschitz in the scores *)

  Context `{Funext} `{ExcludedMiddle}.

  Theorem bandit_mean_lipschitz (θ u f : B -> R) (m c M : R)
    (hu : forall b, InList b l -> Rabs (u b) ≤ m) (hf : forall b, InList b l -> Rabs (f b - c) ≤ M)
    : Rabs (bandit_mean l (fun a => θ a + u a) f - bandit_mean l θ f) ≤ 2 * m * M.
  Proof.
    set (F := fun v => bandit_mean l (bandit_line θ u v) f).
    set (F' := fun v => bandit_cov l (bandit_line θ u v) u f).
    assert (dF : forall x, 0 ≤ x -> x ≤ 1 -> derivable_pt_lim F x (F' x))
      by (intros x _ _; exact (derivable_bandit_mean l ne θ u f x)).
    assert (bF : forall y, 0 ≤ y -> y ≤ 1 -> Rabs (F' y) ≤ 2 * m * M)
      by (intros y _ _; exact (bandit_cov_abs _ u f m c M hu hf)).
    pose proof (increment_le_const F F' 0 1 (2 * m * M) (Rlt_le_incl _ _ Rlt_0_1) dF
                  (fun y p q => Rle_trans _ _ _ (Rle_abs _) (bF y p q))) as h1.
    pose proof (increment_ge_const F F' 0 1 (- (2 * m * M)) (Rlt_le_incl _ _ Rlt_0_1) dF
                  (fun y p q => ltac:(pose proof (bF y p q); pose proof (Rabs_opp_le (F' y));
                                      linarith))) as h2.
    assert (e0 : bandit_line θ u 0 = θ).
    { apply path_forall. intros a. unfold bandit_line. ring_paths. }
    assert (e1 : bandit_line θ u 1 = fun a => θ a + u a).
    { apply path_forall. intros a. unfold bandit_line. ring_paths. }
    unfold F in h1, h2. rewrite e0, e1 in h1, h2.
    apply Rabs_le; linarith.
  Qed.

  (** * 3. The ascent inequality for rewards in [[0, ρ]] *)

  Theorem bandit_ascent_scaled (r : B -> R) (ρ : R) (hρ : 0 < ρ)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ ρ) (θ u : B -> R)
    : bandit_value l r θ + list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)
        - ρ * list_sum (list_map (fun b => u b * u b) l) / 2
      ≤ bandit_value l r (fun a => θ a + u a).
  Proof.
    pose proof (Rinv_pos _ hρ) as hi.
    set (r' := fun b => / ρ * r b).
    assert (hr0' : forall b, InList b l -> 0 ≤ r' b)
      by (intros b i; exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hi) (hr0 b i))).
    assert (hr1' : forall b, InList b l -> r' b ≤ 1).
    { intros b i. unfold r'.
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) (hr1 b i))).
      refine (_ @ Rinv_l _ (Rlt_neq _ hρ)). ring_paths. }
    pose proof (bandit_ascent l ne r' hr0' hr1' θ u) as h.
    assert (ev : forall θ', bandit_value l r' θ' = / ρ * bandit_value l r θ')
      by (intros θ'; exact (bandit_mean_scal l θ' (/ ρ) r)).
    assert (eg : list_sum (list_map (fun b => bandit_grad l r' θ b * u b) l)
                 = / ρ * list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)).
    { rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros b.
      unfold bandit_grad. rewrite ev. unfold r'. ring_paths. }
    rewrite !ev, eg in h.
    set (S := list_sum (list_map (fun b => u b * u b) l)) in *.
    set (G := list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)) in *.
    pose proof (Rmult_le_compat_l ρ _ _ (Rlt_le_incl _ _ hρ) h) as k.
    assert (e : forall z, ρ * (/ ρ * z) = z).
    { intros z. transitivity ((ρ * / ρ) * z); [ring_paths |].
      rewrite (Rdiv_self _ (Rlt_neq _ hρ)). ring_paths. }
    assert (e2 : ρ * (/ ρ * bandit_value l r θ + / ρ * G - S / 2)
                 = bandit_value l r θ + G - ρ * S / 2).
    { transitivity (ρ * (/ ρ * (bandit_value l r θ + G)) - ρ * S / 2); [ring_paths |].
      rewrite e. ring_paths. }
    rewrite e2, e in k. exact k.
  Qed.

End Lipschitz.

(** * 4. Examples *)

Section Examples.

  Context {B : Type} (b : B) (θ f : B -> R).

  (** On a one-arm support the scores do not move the mean, so the
      difference that the Lipschitz bound controls is 0. *)
  Example bandit_mean_shift_one_arm (u : B -> R)
    : bandit_mean [b] (fun a => θ a + u a) f - bandit_mean [b] θ f = 0.
  Proof. rewrite !bandit_mean_one. ring_paths. Qed.

End Examples.
