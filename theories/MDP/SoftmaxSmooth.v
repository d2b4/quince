(** Smoothness of the softmax value of an MDP, as an ascent inequality.
    Take rewards in [[0, 1]]. For scores [θ] and
    a direction [u] with [|u(x, a)| ≤ m] and [Σ_a u(x, a)² ≤ B] at every
    state, where [m² ≤ B], the softmax value satisfies
    [V_{θ+u}(s) ≥ V_θ(s) + ⟨∇V_θ(s), u⟩ - 2 B / (1 - γ)³], where
    [⟨∇V_θ(s), u⟩ = Σ γⁿ E_{Pⁿ(s)} Σ_a π_θ(a | x) u(x, a) A(x, a)] is the
    derivative of the value along [u] (SoftmaxPolicy). This is the
    ascent half of Mei et al.'s lemma 7, which states that the value is
    [8/(1 - γ)³]-smooth: with [B] the squared Euclidean norm of [u] over
    all pairs, the constant here is [4/(1 - γ)³].

    The proof uses no second derivative. By the value difference of
    PolicyGradient, [V_{θ+u}(s) - V_θ(s)] is the discounted expectation
    along [π_{θ+u}] of [Δ(x) = Σ_a (π_{θ+u} - π_θ)(a | x) Q_θ(x, a)];
    write [Gd(x)] for the integrand of the gradient. Then
    [V_{θ+u}(s) - V_θ(s) - D_θ Gd = D_{θ+u}(Δ - Gd) + (D_{θ+u} Gd - D_θ Gd)].
    At each state [Δ - Gd ≥ -B/(2(1 - γ))] by the ascent inequality of
    the softmax bandit with the Q-values as rewards in [[0, 1/(1 - γ)]],
    so the first term is at least [-B/(2(1 - γ)²)]. By the simulation
    identity the second is the discounted expectation along [π_{θ+u}] of
    [Σ_a (π_{θ+u} - π_θ)(a | x) γ E_{t(x, a)} W], where [W = D_θ Gd];
    [|Gd| ≤ m/(1 - γ)], being a covariance against Q-values in an
    interval of length [1/(1 - γ)], so [|W| ≤ m/(1 - γ)²], and the
    softmax mean being [2m]-Lipschitz (BanditLipschitz), the second term
    is at least [-2 γ m² / (1 - γ)³]. No new definitions, so no
    examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 7 (page 6), for the statement, and Agarwal,
    Kakade, Lee and Mahajan (2021) for the smoothness of the softmax
    value; the proof differs (theirs bounds the second derivative along
    a line through the inverse of [I - γ P]); nothing copied.

    Contents:
    1. The ascent inequality

    Layer: MDP.
    Dependencies: SoftmaxDirection, BanditLipschitz, BanditSoftmax, SoftmaxPolicy,
    PolicyGradient, PerformanceDifference, BellmanResidual,
    StochasticPolicy, BellmanOptimal, Mdp, Pmf, PmfExpectation; Analysis
    Derivatives; Combinatorics ListSum, ListSumMap; Reals Axioms, Ring, Order,
    Inequalities, Abs, AbsTriangle; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField; HoTT
    Basics, Types, Spaces.List, Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Finite ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanOptimal BellmanResidual
  PerformanceDifference StochasticPolicy PolicyGradient SoftmaxPolicy BanditSoftmax
  BanditLipschitz SoftmaxDirection.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The ascent inequality *)

Section Ascent.

  Context `{Funext} `{ExcludedMiddle} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ u : forall s, A s -> R).

  Local Notation θ' := (fun s a => θ s a + u s a).
  Local Notation pol := (softmax acts ne θ).
  Local Notation pol' := (softmax acts ne θ').
  Local Notation p := (softmax_weight acts θ).
  Local Notation p' := (softmax_weight acts θ').
  Local Notation V := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation V' := (pol_value t reward acts pol' γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation K := (pol_kernel t acts pol).
  Local Notation K' := (pol_kernel t acts pol').
  Local Notation Dθ := (disc_expect K γ hγ0 hγ1 pol_rule).
  Local Notation D' := (disc_expect K' γ hγ0 hγ1 pol_rule).
  Local Notation ι := (/ (1 - γ)).

  Local Notation softmax_dir := (SoftmaxDirection.softmax_dir t reward acts ne γ hγ0 hγ1 θ u).

  Context (m B : R) (hu : forall x a, InList a (acts x) -> Rabs (u x a) ≤ m)
    (hB : forall x, list_sum (list_map (fun a => u x a * u x a) (acts x)) ≤ B) (hmB : m * m ≤ B).

  Local Notation softmax_dir_abs
    := (SoftmaxDirection.softmax_dir_abs t reward hr0 hr1 acts ne γ hγ0 hγ1 θ u m B hu hmB).
  Local Notation state_ascent
    := (SoftmaxDirection.state_ascent t reward hr0 hr1 acts ne γ hγ0 hγ1 θ u m B hB hmB).

  (** The discounted gradient term moves by at most [2 γ m² ι³]. *)
  Lemma dir_shift (s : X) : - (2 * γ * (m * m) * (ι * ι * ι)) ≤ D' s softmax_dir - Dθ s softmax_dir.
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ hg) as hi.
    pose (rg := fun (x : X) (_ : Unit) (_ : X) => softmax_dir x).
    assert (lv : forall pl x, ltv (pol_kernel t acts pl) rg pol_rule γ hγ0 hγ1 x
                             = disc_expect (pol_kernel t acts pl) γ hγ0 hγ1 pol_rule x softmax_dir).
    { intros pl x. rewrite ltv_disc_expect. apply disc_expect_ext. intros y.
      exact (pmf_expect_const _ _). }
    pose (W := ltv K rg pol_rule γ hγ0 hγ1).
    pose (Hq := fun x a => pmf_expect (t x a) (fun y => softmax_dir x + γ * W y)).
    pose (G := fun x => list_sum (list_map (fun a => (p' x a - p x a) * Hq x a) (acts x))).
    assert (e : D' s softmax_dir - Dθ s softmax_dir = D' s G).
    { rewrite <- (lv pol' s), <- (lv pol s).
      refine (simulation K K' rg γ hγ0 hγ1 pol_rule s @ _).
      apply disc_expect_ext. intros x. unfold backup.
      rewrite !pol_kernel_expect, <- list_sum_map_minus.
      apply list_sum_map_ext'. intros a. unfold Hq, W, rg. cbn. ring_paths. }
    assert (hW : forall y, Rabs (W y) ≤ m * ι * ι).
    { intros y. unfold W. rewrite lv. exact (disc_expect_abs_bound _ _ _ _ _ _ _ _ softmax_dir_abs). }
    assert (hH : forall x a, Rabs (Hq x a - softmax_dir x) ≤ γ * (m * ι * ι)).
    { intros x a. unfold Hq.
      rewrite pmf_expect_plus, pmf_expect_const, pmf_expect_scal.
      assert (e1 : softmax_dir x + γ * pmf_expect (t x a) W - softmax_dir x
                   = γ * pmf_expect (t x a) W) by ring_paths.
      rewrite e1, Rabs_mult, (Rabs_pos_eq γ hγ0).
      exact (Rmult_le_compat_l _ _ _ hγ0 (pmf_expect_abs_bound _ _ _ hW)). }
    assert (hG : forall x, Rabs (G x) ≤ 2 * m * (γ * (m * ι * ι))).
    { intros x.
      pose proof (bandit_mean_lipschitz (acts x) (ne x) (θ x) (u x) (Hq x) m (softmax_dir x)
                    (γ * (m * ι * ι)) (hu x) (fun a _ => hH x a)) as h.
      refine (transport (fun z => Rabs z ≤ _) _ h).
      unfold G, bandit_mean. rewrite <- list_sum_map_minus.
      apply list_sum_map_ext'. intros a. change (bandit_pi (acts x) (θ x) a) with (p x a).
      change (bandit_pi (acts x) (fun b => θ x b + u x b) a) with (p' x a). ring_paths. }
    rewrite e.
    pose proof (disc_expect_abs_bound K' γ hγ0 hγ1 pol_rule s G _ hG) as k.
    pose proof (Rabs_opp_le (D' s G)) as k1.
    assert (e2 : 2 * m * (γ * (m * ι * ι)) * ι = 2 * γ * (m * m) * (ι * ι * ι)) by ring_paths.
    rewrite e2 in k. linarith.
  Qed.

  (** Mei et al.'s lemma 7, the ascent half, with the constant [4 ι³]. *)
  Theorem softmax_ascent (s : X) : V s + Dθ s softmax_dir - 2 * B * (ι * ι * ι) ≤ V' s.
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ hg) as hi.
    assert (hB0 : 0 ≤ B) by (pose proof (Rle_0_sqr m); linarith).
    (* The value difference along the line [θ + v u], from [v = 0] to [v = 1]. *)
    assert (e0 : line θ u 0 = θ).
    { apply path_forall. intros x. apply path_forall. intros a. unfold line. ring_paths. }
    assert (e1 : line θ u 1 = θ').
    { apply path_forall. intros x. apply path_forall. intros a. unfold line. ring_paths. }
    pose proof (value_difference t reward acts γ hγ0 hγ1 (fun v => softmax acts ne (line θ u v)) 0 1 s)
      as hv.
    cbn beta in hv. rewrite e0, e1 in hv.
    set (Δ := fun x => list_sum (list_map (fun a => (p' x a - p x a) * Q x a) (acts x))).
    change (V' s - V s = D' s Δ) in hv.
    (* The first term. *)
    pose proof (disc_expect_le K' γ hγ0 hγ1 pol_rule s (fun _ => - (ι * B / 2))
                  (fun x => Δ x - softmax_dir x)
                  (fun x => ltac:(pose proof (state_ascent x); unfold Δ; linarith))) as h1.
    rewrite disc_expect_const, disc_expect_minus in h1.
    (* The second term. *)
    pose proof (dir_shift s) as h2.
    set (T := B * (ι * ι * ι)).
    assert (hT : 0 ≤ T).
    { apply Rmult_le_pos; [exact hB0 |].
      repeat apply Rmult_le_pos; exact (Rlt_le_incl _ _ hi). }
    assert (k1 : 2 * γ * (m * m) * (ι * ι * ι) ≤ 2 * (γ * T)).
    { unfold T.
      pose proof (Rmult_le_compat_l _ _ _ hγ0 hmB) as q.
      pose proof (Rmult_le_compat_r (ι * ι * ι) _ _
                    (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hi) (Rlt_le_incl _ _ hi))
                       (Rlt_le_incl _ _ hi)) q) as q'.
      assert (e : 2 * γ * (m * m) * (ι * ι * ι) = 2 * (γ * (m * m) * (ι * ι * ι))) by ring_paths.
      assert (e' : γ * B * (ι * ι * ι) = γ * (B * (ι * ι * ι))) by ring_paths.
      rewrite e. rewrite e' in q'. linarith. }
    assert (k2 : γ * T ≤ T).
    { pose proof (Rmult_le_compat_r _ _ _ hT (Rlt_le_incl _ _ hγ1)) as q.
      rewrite Rmult_1_l in q. exact q. }
    assert (k3 : - (ι * B / 2) * ι = (γ * T - T) / 2).
    { unfold T. field_paths.
      split; [exact (Rlt_Req_neq' _ Rlt_0_2) | exact (Rlt_Req_neq' _ hg)]. }
    rewrite k3 in h1.
    assert (eT : 2 * B * (ι * ι * ι) = 2 * T) by (unfold T; ring_paths). rewrite eT.
    assert (hv' : V' s = V s + D' s Δ) by (rewrite <- hv; ring_paths). rewrite hv'.
    set (M := 2 * γ * (m * m) * (ι * ι * ι)) in *.
    set (a1 := V s) in *. set (a2 := D' s Δ) in *.
    set (a3 := D' s softmax_dir) in *. set (a4 := Dθ s softmax_dir) in *.
    clearbody a1 a2 a3 a4 M T. clear hv hv' k3. linarith.
  Qed.

End Ascent.
