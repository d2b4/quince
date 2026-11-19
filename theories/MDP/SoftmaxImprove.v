(** One step of exact softmax policy gradient raises the value at every
    state. Take rewards in [[0, 1]], start weights [μ ≥ 0] summing to 1,
    and the update [θ' = θ + η g] of SoftmaxStep, where
    [g(x, a) = N(x) π_θ(a | x) A_θ(x, a)] and [N(x)] counts the
    discounted visits to [x] from [μ], so [0 ≤ N(x) ≤ 1/(1 - γ)]. At a
    state [x] the step moves the scores [θ(x, ·)] along the gradient of
    the bandit with the Q-values [Q_θ(x, ·)] as rewards, in
    [[0, 1/(1 - γ)]], scaled by [η N(x)]; so BanditLipschitz's ascent
    inequality gives
    [Σ_a π_θ'(a | x) Q_θ(x, a) ≥ V_θ(x) + η N(x) (1 - η N(x) / (2 (1 - γ))) S]
    with [S] a sum of squares, which is at least [V_θ(x)] when
    [η ≤ 2 (1 - γ)²]. The left side is the policy [π_θ']'s Bellman
    operator applied to [V_θ], so by contraction coinduction
    [V_θ ≤ V_θ'] at every state, and the Q-values, one backup of the
    values, rise with them. SoftmaxStep's step [(1 - γ)³ / 4] is
    admissible. Example: the step [(1 - γ)³ / 4] at [γ = 0].

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemma C.2 (page 60), whose
    step bound is [(1 - γ)² / 5] (proof, page 61) from lemma D.1's
    smoothness constant [5 ‖c‖_∞] (page 71) with [‖c‖_∞ ≤ 1/(1 - γ)],
    where BanditLipschitz's ascent inequality has [1/(1 - γ)] for
    Q-values in [[0, 1/(1 - γ)]]; nothing copied.

    Contents:
    1. The discounted visits bounded
    2. One step improves every state
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf BellmanPolicy BellmanResidual OptimalPolicy
  QValues StochasticPolicy SoftmaxPolicy BanditSoftmax BanditLipschitz
  SoftmaxDirection SoftmaxGradient SoftmaxStep.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The discounted visits bounded *)

Section Visits.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s) (θ : forall s, A s -> R).

  Local Notation Dθ := (disc_expect (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule).

  (** The visits to [x] lie in [[0, 1/(1 - γ)]]. *)
  Lemma visits_bounds `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) (x : X)
    : 0 ≤ softmax_visits t acts ne γ hγ0 hγ1 μ θ x
      /\ softmax_visits t acts ne γ hγ0 hγ1 μ θ x ≤ / (1 - γ).
  Proof.
    set (f := fun y => if dec_paths x y then 1 else 0).
    assert (hf : forall y, 0 ≤ f y /\ f y ≤ 1).
    { intros y. unfold f. destruct (dec_paths x y); split; linarith. }
    assert (hD : forall s, 0 ≤ Dθ s f /\ Dθ s f ≤ / (1 - γ)).
    { intros s. split.
      - refine (Rle_trans _ _ _ _ (disc_expect_le _ γ hγ0 hγ1 _ s (fun _ => 0) f
                                     (fun y => fst (hf y)))).
        rewrite disc_expect_const. refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
      - refine (Rle_rewrite_r _ (disc_expect_le _ γ hγ0 hγ1 _ s f (fun _ => 1)
                                   (fun y => snd (hf y)))).
        rewrite disc_expect_const. cring_paths. }
    unfold softmax_visits. split.
    - apply fsum_nonneg. intros s. exact (Rmult_le_pos _ _ (hμ0 s) (fst (hD s))).
    - refine (Rle_trans _ (fsum (fun s => μ s * / (1 - γ))) _ _ _).
      + apply fsum_le. intros s. exact (Rmult_le_compat_l _ _ _ (hμ0 s) (snd (hD s))).
      + rewrite <- fsum_mult_r, hμ1. refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths.
  Qed.

End Visits.

(** * 2. One step improves every state *)

Section Improve.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ0 : forall s, 0 ≤ μ s) (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ 2 * ((1 - γ) * (1 - γ)))
    (θ : forall s, A s -> R).

  Local Notation ι := (/ (1 - γ)).
  Local Notation θ' := (softmax_update t reward acts ne γ hγ0 hγ1 μ η θ).
  Local Notation pol := (softmax acts ne θ).
  Local Notation pol' := (softmax acts ne θ').
  Local Notation p := (softmax_weight acts θ).
  Local Notation p' := (softmax_weight acts θ').
  Local Notation V := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation V' := (pol_value t reward acts pol' γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation Q' := (pol_q t reward acts pol' γ hγ0 hγ1).
  Local Notation N := (softmax_visits t acts ne γ hγ0 hγ1 μ θ).
  Local Notation g := (softmax_grad t reward acts ne γ hγ0 hγ1 μ θ).

  (** At each state the new weights average the old Q-values to at
      least the old value. *)
  Lemma state_improve `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (x : X) : V x ≤ list_sum (list_map (fun a => p' x a * Q x a) (acts x)).
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ hg) as hι.
    set (k := η * N x).
    set (S := list_sum (list_map (fun a => p x a * (Q x a - V x) * (p x a * (Q x a - V x)))
                          (acts x))).
    pose proof (bandit_ascent_scaled (acts x) (ne x) (Q x) ι hι
                  (fun a _ => fst (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 pol x a))
                  (fun a _ => snd (pol_q_bounds t reward hr0 hr1 acts γ hγ0 hγ1 pol x a))
                  (θ x) (fun a => η * g x a)) as h.
    unfold bandit_value in h. rewrite softmax_value_mean in h.
    assert (e1 : list_sum (list_map (fun b => bandit_grad (acts x) (Q x) (θ x) b
                                              * (η * g x b))
                             (acts x))
                 = k * S).
    { unfold S. rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _.
      unfold bandit_grad, bandit_value. rewrite softmax_value_mean.
      change (bandit_pi (acts x) (θ x) a) with (p x a). unfold softmax_grad, k. cring_paths. }
    assert (e2 : list_sum (list_map (fun b => η * g x b
                                              * (η * g x b))
                             (acts x))
                 = (k * k) * S).
    { unfold S. rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _.
      unfold softmax_grad, k. cring_paths. }
    rewrite e1, e2 in h.
    assert (hS : 0 ≤ S).
    { apply list_sum_map_nonneg. intros a _. apply Rle_0_sqr. }
    destruct (visits_bounds t acts ne γ hγ0 hγ1 μ hμ0 θ hμ1 x) as [n0 n1].
    assert (hk0 : 0 ≤ k) by exact (Rmult_le_pos _ _ hη0 n0).
    assert (hk : k ≤ 2 * ((1 - γ) * (1 - γ)) * ι).
    { exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hη0 n1)
               (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hι) hη1)). }
    assert (hk1 : ι * k ≤ 2).
    { refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hι) hk)).
      cfield_paths. repeat split; positivity. }
    assert (hm : 0 ≤ k * S * (2 - ι * k)).
    { refine (Rmult_le_pos _ _ (Rmult_le_pos _ _ hk0 hS) _). linarith. }
    assert (e3 : ι * (k * k * S) / 2 = k * S - k * S * (2 - ι * k) / 2).
    { cfield_paths. repeat split; positivity. }
    rewrite e3 in h.
    assert (hm2 : 0 ≤ k * S * (2 - ι * k) / 2).
    { refine (Rmult_le_pos _ _ hm (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))). }
    refine (Rle_trans _ _ _ _ h). linarith.
  Qed.

  (** The values rise at every state. *)
  Theorem softmax_improve_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (x : X) : V x ≤ V' x.
  Proof.
    refine (contraction_coinduction_le
              (pol_bellman t reward acts pol' γ) γ
              (IsContraction0 := iscontraction_bellman_op _ _ γ hγ0 hγ1 _)
              (fun W W' h => bellman_op_mono _ _ γ hγ0 _ W W' h) V'
              (ltv_bellman_fixed _ _ γ hγ0 hγ1 _) V _ x).
    intros y. rewrite pol_bellman_expand. exact (state_improve hμ1 y).
  Qed.

  (** So do the Q-values. *)
  Theorem softmax_improve_q `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (x : X) (a : A x) : Q x a ≤ Q' x a.
  Proof. exact (act_value_mono t reward γ hγ0 V V' (softmax_improve_value hμ1) x a). Qed.

End Improve.

(** SoftmaxStep's step is admissible. *)
Lemma step_size_admissible `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  : 0 ≤ step_size γ /\ step_size γ ≤ 2 * ((1 - γ) * (1 - γ)).
Proof.
  assert (hg : 0 < 1 - γ) by linarith.
  pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hg) (Rlt_le_incl _ _ hg)) as h2.
  unfold step_size. split.
  - exact (Rlt_le_incl _ _ (step_size_pos γ hγ0 hγ1)).
  - assert (e : 2 * ((1 - γ) * (1 - γ)) - (1 - γ) * (1 - γ) * (1 - γ) / 4
                = (1 - γ) * (1 - γ) * (2 - (1 - γ) / 4)).
    { cfield_paths. repeat split; positivity. }
    assert (h3 : 0 ≤ (1 - γ) * (1 - γ) * (2 - (1 - γ) / 4)).
    { refine (Rmult_le_pos _ _ h2 _). linarith. }
    rewrite <- e in h3. linarith.
Qed.

(** So is every step [0 < η ≤ (1 - γ)³ / 4]. *)
Lemma step_admissible `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (η : R) (hη0 : 0 < η)
  (hη1 : η ≤ step_size γ)
  : 0 ≤ η /\ η ≤ 2 * ((1 - γ) * (1 - γ)).
Proof.
  pose proof (snd (step_size_admissible γ hγ0 hγ1)) as h.
  split; [exact (Rlt_le_incl _ _ hη0) | exact (Rle_trans _ _ _ hη1 h)].
Qed.

(** * 3. Examples *)

(** At [γ = 0] the step [1/4] is within the bound [2]. *)
Example step_size_admissible_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    : step_size 0 ≤ 2 * ((1 - 0) * (1 - 0)).
Proof. exact (snd (step_size_admissible 0 (Rle_refl 0) Rlt_0_1)). Qed.
