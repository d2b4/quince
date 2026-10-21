(** Smoothness of the softmax bandit. For rewards in [[0, 1]] on the
    listed arms, the second derivative of the expected reward along any
    line [θ + v d] is at least [- Σ_a d(a)²]: it is
    [E((d - E d)² (r - V))], and [r - V ≥ -1], so it is at least
    [- E((d - E d)²) = -(E d² - (E d)²) ≥ - E d² ≥ - Σ_a d(a)²], as
    each weight is at most 1. Hence, by the convexity of
    [V(θ + v u) - v Σ_a g_θ(a) u(a) + (Σ_a u(a)²) v² / 2] in [v], the
    ascent inequality
    [V(θ + u) ≥ V(θ) + Σ_a g_θ(a) u(a) - (Σ_a u(a)²) / 2]. This is the
    lower half of Mei et al.'s lemma 2 (the expected reward is
    [5/2]-smooth), with the constant 1 in place of [5/2]. Example: on a
    one-arm support the first two terms of the ascent inequality sum
    to the arm's reward.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, lemma 2, for the statement; the
    proof differs (theirs bounds the Hessian's spectral norm); nothing
    copied.

    Contents:
    1. Means bounded by sums
    2. The second derivative bounded below
    3. The ascent inequality
    4. Examples

    Layer: MDP.
    Dependencies: BanditSoftmax, SoftmaxPartial; Optimization
    SecondDerivative; Analysis ConvexFunction, ConvexTangent,
    Derivatives; Combinatorics ListSum; Reals Axioms, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy Operations, Notations,
    Orders, Ring, OrderedRing, OrderedField, Subsets; HoTT
    Basics, Types, Spaces.List, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  Subsets.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ConvexFunction ConvexTangent.
From Quince.Optimization Require Import SecondDerivative.
From Quince.MDP Require Import SoftmaxPartial BanditSoftmax.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Means bounded by sums *)

Section Bounds.

  Context {B : Type} (l : list B) (ne : l <> nil).

  Lemma bandit_mean_le_sum (θ f : B -> R) (hf : forall b, InList b l -> 0 ≤ f b)
    : bandit_mean l θ f ≤ list_sum (list_map f l).
  Proof.
    apply list_sum_map_le_inlist. intros b i.
    refine (Rle_rewrite_r _ (Rmult_le_compat_r _ _ _ (hf b i) (bandit_pi_le_one l ne θ b i))).
    ring_paths.
  Qed.

  Context (r : B -> R) (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1).

  Lemma bandit_value_bounds (θ : B -> R) : 0 ≤ bandit_value l r θ /\ bandit_value l r θ ≤ 1.
  Proof.
    split; [exact (bandit_mean_nonneg l ne θ r hr0) |].
    pose proof (bandit_mean_nonneg l ne θ (fun b => 1 + (0 - 1) * r b)
                  (fun b i => ltac:(pose proof (hr1 b i); linarith))) as h.
    rewrite (bandit_mean_plus l), (bandit_mean_scal l), (bandit_mean_const l ne) in h.
    unfold bandit_value. linarith.
  Qed.

  (** * 2. The second derivative bounded below *)

  Theorem bandit_curvature_lower (θ d : B -> R) (v : R)
    : - list_sum (list_map (fun b => d b * d b) l) ≤ bandit_curvature l r θ d v.
  Proof.
    unfold bandit_curvature. cbv beta.
    set (L := bandit_line θ d v). set (D := bandit_mean l L d). set (V := bandit_mean l L r).
    assert (hV : V ≤ 1) by exact (snd (bandit_value_bounds L)).
    assert (h1 : 0 ≤ bandit_mean l L (fun b => (d b - D) * (d b - D) * (r b - V)
                                           + (d b - D) * (d b - D))).
    { apply (bandit_mean_nonneg l ne). intros b i.
      refine (Rle_rewrite_r _ (Rmult_le_pos _ _ (Rle_0_sqr (d b - D)) (_ : 0 ≤ r b - V + 1))).
      - ring_paths.
      - pose proof (hr0 b i). linarith. }
    rewrite (bandit_mean_plus l) in h1.
    assert (h2 : bandit_mean l L (fun b => (d b - D) * (d b - D))
                 = bandit_mean l L (fun b => d b * d b) - D * D).
    { rewrite (bandit_mean_ext l _ (fun b => (d b - D) * (d b - D))
                 (fun b => d b * d b + ((- (2 * D)) * d b + (fun _ => D * D) b))
                 (fun b => ltac:(ring_paths))).
      rewrite !(bandit_mean_plus l), (bandit_mean_scal l), (bandit_mean_const l ne).
      change (bandit_mean l L d) with D. clearbody D. ring_paths. }
    pose proof (bandit_mean_le_sum L (fun b => d b * d b) (fun b _ => Rle_0_sqr (d b))) as h3.
    pose proof (Rle_0_sqr D).
    clearbody L D V. rewrite h2 in h1. linarith.
  Qed.

  (** * 3. The ascent inequality *)

  Context `{Funext} `{ExcludedMiddle}.

  Theorem bandit_ascent (θ u : B -> R)
    : bandit_value l r θ + list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)
        - list_sum (list_map (fun b => u b * u b) l) / 2
      ≤ bandit_value l r (fun a => θ a + u a).
  Proof.
    set (S := list_sum (list_map (fun b => u b * u b) l)).
    set (c := bandit_slope l r θ u 0).
    set (k := fun v => bandit_value l r (bandit_line θ u v) + ((- c) * v + S / 2 * (v * v))).
    set (g := fun v => bandit_slope l r θ u v + (S * v - c)).
    assert (dk : forall x, derivable_pt_lim k x (g x)).
    { intros x.
      refine (transport (derivable_pt_lim k x) _
                (derivable_pt_lim_plus _ _ x _ _ (derivable_bandit_value l ne r θ u x)
                   (derivable_pt_lim_plus _ _ x _ _
                      (derivable_pt_lim_scal (- c) _ x _ (derivable_pt_lim_id x))
                      (derivable_pt_lim_scal (S / 2) _ x _
                         (derivable_pt_lim_mult _ _ x _ _ (derivable_pt_lim_id x)
                            (derivable_pt_lim_id x)))))).
      unfold g. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
    assert (dg : forall x, derivable_pt_lim g x (bandit_curvature l r θ u x + S * 1)).
    { intros x.
      refine (transport (derivable_pt_lim g x) _
                (derivable_pt_lim_plus _ _ x _ _ (derivable_bandit_slope l ne r θ u x)
                   (derivable_pt_lim_minus _ _ x _ _
                      (derivable_pt_lim_scal S _ x _ (derivable_pt_lim_id x))
                      (derivable_pt_lim_const c x)))).
      ring_paths. }
    assert (hk : IsConvexOn ⊤ k).
    { refine (snd (convex_iff_second_nonneg k g _ dk dg) (fun x => _)).
      pose proof (bandit_curvature_lower θ u x). fold S in X. linarith. }
    pose proof (tangent_of_convex ⊤ k hk 0 1 (g 0) tt tt (dk 0)) as h.
    assert (e0 : bandit_line θ u 0 = θ).
    { apply path_forall. intros a. unfold bandit_line. ring_paths. }
    assert (e1 : bandit_line θ u 1 = fun a => θ a + u a).
    { apply path_forall. intros a. unfold bandit_line. ring_paths. }
    assert (ec : c = list_sum (list_map (fun b => bandit_grad l r θ b * u b) l)).
    { unfold c, bandit_slope. rewrite e0. exact (bandit_cov_grad l r θ u). }
    unfold k, g in h. rewrite e0, e1 in h. rewrite <- ec. fold S. fold c in h.
    assert (e : (c + (S * 0 - c)) * (1 - 0) = 0) by ring_paths. rewrite e in h.
    clearbody S c. linarith.
  Qed.

End Bounds.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} `{ExcludedMiddle} {B : Type} (b : B) (r θ u : B -> R).

  (** On a one-arm support the ascent inequality reads
      [r b + 0 - u(b)² / 2 ≤ r b]. *)
  Example bandit_ascent_one
    : bandit_value [b] r θ + list_sum (list_map (fun a => bandit_grad [b] r θ a * u a) [b])
      = r b.
  Proof.
    rewrite bandit_value_one. change (r b + (bandit_grad [b] r θ b * u b + 0) = r b).
    rewrite bandit_grad_one. ring_paths.
  Qed.

End Examples.
