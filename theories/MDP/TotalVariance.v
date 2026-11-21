(** The total-variance lemma for a decision rule, in the form that needs
    no law of the return. For the rule [σ] with value [V], the one-step
    variance [step_var s] is the variance, over the next state [y], of
    the backup target [r(s, σ s, y) + γ V(y)]. Its long-term value at
    discount [γ²] is [total_var], which satisfies lemma 6's equation
    [Σ(s) = σ_V(s) + γ² E_y Σ(y)]. With rewards bounded by [ρ] and
    [B = ρ / (1 - γ)]: [Σ(s) ≤ B² - V(s)²], bound (16); the discounted
    sum of the one-step variances is at most [(1 + γ) B²]; and the
    discounted sum of their square roots is at most
    [√((1 + γ) / (1 - γ)) · B], bound (17), which is at most [√2 β^{3/2}]
    for [ρ = 1] where the paper has [2 log 2 · β^{3/2}].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1, section 4.1: the definitions of [Σ^π]
    and [σ_{Q^π}] (pp. 7–8), lemma 6 (p. 12) and lemma 7 (p. 13).
    Differences: the variances live on states, not state-action pairs,
    and include the variance of a reward that depends on the next
    state; [Σ] is defined as a discounted sum of one-step variances,
    the variance of the return being docs/hints/15-mdp.md's part (b);
    the proofs of (16) and (17) are not the paper's. (16) telescopes
    [γ² P V² - V²] away; (17) bounds the occupancy expectation of
    [√σ_V] by the square root of that of [σ_V], with no blocks of
    steps.

    Contents:
    1. The one-step variance and its discounted sum
    2. The bounds
    3. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)


From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.MDP Require Import Pmf PmfExpectation PmfVariance Mdp BellmanResidual
  DiscountedTelescope.

Local Open Scope hierarchy_scope.

(** * 1. The one-step variance and its discounted sum *)

Section TotalVariance.

  Context {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : DecRule (A := A)).

  Local Notation V := (ltv t reward σ γ hγ0 hγ1).
  Local Notation D := (disc_expect t γ hγ0 hγ1 σ).
  Local Notation D2 := (disc_expect t (γ * γ) (Rle_0_sqr γ)
                          (disc_sq_lt_1 γ hγ0 hγ1) σ).

  (** The variance of the backup target over the next state. *)
  Definition step_var `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) : R
    := pmf_variance (t s (σ s)) (fun y => reward s (σ s) y + γ * V y).

  Lemma step_var_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) : 0 ≤ step_var s.
  Proof. exact (pmf_variance_nonneg _ _). Qed.

  Lemma step_var_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : step_var s = pmf_expect (t s (σ s)) (fun y => (reward s (σ s) y + γ * V y)
                                                  * (reward s (σ s) y + γ * V y))
                   - V s * V s.
  Proof.
    unfold step_var. rewrite pmf_variance_eq.
    assert (e : pmf_expect (t s (σ s)) (fun y => reward s (σ s) y + γ * V y) = V s).
    { rewrite pmf_expect_plus, pmf_expect_scal, (ltv_corec t reward σ γ hγ0 hγ1 s).
      reflexivity. }
    rewrite e. cring_paths.
  Qed.

  (** The discounted sum, at discount [γ²], of the one-step variances. *)
  Definition total_var `{lem : ExcludedMiddle} `{ua : Univalence} : X -> R
    := ltv t (fun s _ _ => step_var s) σ (γ * γ) (Rle_0_sqr γ)
         (disc_sq_lt_1 γ hγ0 hγ1).

  Lemma step_reward_step_var `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : step_reward t (fun s _ _ => step_var s) σ s = step_var s.
  Proof. exact (pmf_expect_const _ _). Qed.

  (** Lemma 6 of Azar, Munos and Kappen. *)
  Theorem total_var_bellman `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : total_var s = step_var s + γ * γ * pmf_expect (t s (σ s)) total_var.
  Proof.
    unfold total_var. rewrite ltv_corec, step_reward_step_var. reflexivity.
  Qed.

  Lemma total_var_disc `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : X) : total_var s = D2 s step_var.
  Proof.
    unfold total_var. rewrite ltv_disc_expect. exact (disc_expect_ext _ _ _ _ _ s _ _
                                                      step_reward_step_var).
  Qed.

  Lemma total_var_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) : 0 ≤ total_var s.
  Proof.
    rewrite total_var_disc. exact (disc_expect_nonneg _ _ _ _ _ s _ step_var_nonneg).
  Qed.

  Lemma total_var_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : total_var s
      = D2 s (fun x => pmf_expect (t x (σ x))
                         (fun y => reward x (σ x) y * reward x (σ x) y
                                   + 2 * γ * (reward x (σ x) y * V y)))
        - V s * V s.
  Proof.
    rewrite total_var_disc.
    rewrite <- (disc_expect_telescope t (γ * γ) (Rle_0_sqr γ)
                  (disc_sq_lt_1 γ hγ0 hγ1) σ s (fun x => V x * V x)).
    rewrite <- disc_expect_minus. apply disc_expect_ext. intros x.
    rewrite step_var_eq.
    rewrite (pmf_expect_ext _ _ (fun y => (reward x (σ x) y * reward x (σ x) y
                                           + 2 * γ * (reward x (σ x) y * V y))
                                          + γ * γ * (V y * V y)))
      by (intros y; cring_paths).
    rewrite pmf_expect_plus, pmf_expect_scal. cring_paths.
  Qed.

  (** * 2. The bounds *)

  Context (ρ : R).

  Local Notation B := (ρ * / (1 - γ)).

  Lemma value_abs_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) : Rabs (V s) ≤ B.
  Proof.
    rewrite ltv_disc_expect. apply disc_expect_abs_bound. intros x.
    exact (pmf_expect_abs_bound _ _ _ (hρ x (σ x))).
  Qed.

  (** Bound (16) of Azar, Munos and Kappen, with [- V(s)²] kept. *)
  Theorem total_var_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) : total_var s ≤ B * B - V s * V s.
  Proof.
    assert (hp : 0 < 1 - γ) by linarith.
    assert (hρ0 : 0 ≤ ρ) by exact (Rle_trans _ _ _ (Rabs_pos _) (hρ s (σ s) s)).
    assert (hB0 : 0 ≤ B) by exact (Rmult_le_pos _ _ hρ0 (Rlt_le_incl _ _ (Rinv_pos _ hp))).
    rewrite total_var_eq.
    assert (hle : forall x, pmf_expect (t x (σ x))
                              (fun y => reward x (σ x) y * reward x (σ x) y
                                        + 2 * γ * (reward x (σ x) y * V y))
                            ≤ ρ * ρ + 2 * γ * (ρ * B)).
    { intros x. refine (Rle_trans _ _ _ (pmf_expect_le _ _ (fun _ => ρ * ρ + 2 * γ * (ρ * B)) _)
                          (Rle_of_eq _ _ (pmf_expect_const _ _))).
      intros y. pose proof (hρ x (σ x) y) as hr. pose proof (value_abs_bound hρ y) as hv.
      assert (h1 : reward x (σ x) y * reward x (σ x) y ≤ ρ * ρ).
      { refine (Rle_trans _ _ _ (Rle_abs _) _). rewrite Rabs_mult.
        exact (mult_le_both _ _ _ _ (Rabs_pos _) (Rabs_pos _) hr hr). }
      assert (h2 : reward x (σ x) y * V y ≤ ρ * B).
      { refine (Rle_trans _ _ _ (Rle_abs _) _). rewrite Rabs_mult.
        exact (mult_le_both _ _ _ _ (Rabs_pos _) (Rabs_pos _) hr hv). }
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ Rlt_0_2) hγ0) h2).
      linarith. }
    pose proof (disc_expect_le t (γ * γ) (Rle_0_sqr γ) (disc_sq_lt_1 γ hγ0 hγ1) σ s
                  _ _ hle) as h.
    rewrite disc_expect_const in h.
    assert (e : (ρ * ρ + 2 * γ * (ρ * B)) * / (1 - γ * γ) = B * B).
    { cfield_paths. split; [exact (Rlt_neq _ hp) |].
      assert (hs : 0 < 1 - γ * γ) by (pose proof (disc_sq_lt_1 γ hγ0 hγ1); linarith).
      exact (Rlt_neq _ hs). }
    linarith.
  Qed.

  Theorem disc_step_var_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X) : D s step_var ≤ (1 + γ) * (B * B).
  Proof.
    assert (hp : 0 < 1 - γ) by linarith.
    assert (hΣ : forall x, total_var x ≤ B * B).
    { intros x. pose proof (total_var_bound hρ x). pose proof (Rle_0_sqr (V x)).
      linarith. }
    rewrite (disc_expect_ext _ _ _ _ _ s step_var
               (fun x => (total_var x - γ * pmf_expect (t x (σ x)) total_var)
                         + γ * (1 - γ) * pmf_expect (t x (σ x)) total_var)).
    2:{ intros x. rewrite (total_var_bellman x). cring_paths. }
    rewrite disc_expect_plus, disc_expect_telescope, disc_expect_scal.
    assert (hP : D s (fun x => pmf_expect (t x (σ x)) total_var) ≤ B * B * / (1 - γ)).
    { rewrite <- (disc_expect_const t γ hγ0 hγ1 σ s (B * B)). apply disc_expect_le. intros x.
      refine (Rle_trans _ _ _ (pmf_expect_le _ _ (fun _ => B * B) hΣ)
                (Rle_of_eq _ _ (pmf_expect_const _ _))). }
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hγ0 (Rlt_le_incl _ _ hp)) hP) as h.
    assert (e : γ * (1 - γ) * (B * B * / (1 - γ)) = γ * (B * B)).
    { cfield_paths. repeat split; positivity. }
    pose proof (hΣ s). linarith.
  Qed.

  (** Bound (17) of Azar, Munos and Kappen, with the constant
      [√((1 + γ) / (1 - γ))] in place of the paper's. *)
  Theorem disc_sqrt_step_var `{lem : ExcludedMiddle} `{ua : Univalence}
      (hρ : forall s a y, Rabs (reward s a y) ≤ ρ) (s : X)
    : D s (fun x => sqrt (step_var x)) ≤ sqrt ((1 + γ) * / (1 - γ)) * B.
  Proof.
    assert (hp : 0 < 1 - γ) by linarith.
    assert (hρ0 : 0 ≤ ρ) by exact (Rle_trans _ _ _ (Rabs_pos _) (hρ s (σ s) s)).
    assert (hB0 : 0 ≤ B) by exact (Rmult_le_pos _ _ hρ0 (Rlt_le_incl _ _ (Rinv_pos _ hp))).
    assert (h1 : 0 ≤ 1 + γ) by linarith.
    assert (hq : 0 ≤ (1 + γ) * / (1 - γ))
      by exact (Rmult_le_pos _ _ h1 (Rlt_le_incl _ _ (Rinv_pos _ hp))).
    refine (Rle_trans _ _ _ (disc_expect_sqrt t γ hγ0 hγ1 σ s step_var step_var_nonneg) _).
    rewrite <- (sqrt_square B hB0), <- (sqrt_mult_nonneg _ _ hq (Rle_0_sqr B)).
    apply sqrt_le_mono.
    - exact (Rmult_le_pos _ _ (disc_expect_nonneg t γ hγ0 hγ1 σ s _ step_var_nonneg)
               (Rlt_le_incl _ _ (Rinv_pos _ hp))).
    - refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp))
                                 (disc_step_var_bound hρ s)) (Rle_of_eq _ _ _)).
      cring_paths.
  Qed.

End TotalVariance.

(** * 3. Examples *)

(** A deterministic transition has no one-step variance, so no total
    variance. *)
Example step_var_ret `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type} (next : X -> X)
  (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (σ : DecRule (A := A)) (s : X)
  : step_var (fun s _ => pmf_ret (next s)) reward γ hγ0 hγ1 σ s = 0.
Proof. exact (pmf_variance_ret _ _). Qed.

Example total_var_ret `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} {A : X -> Type} (next : X -> X)
  (reward : forall s, A s -> X -> R) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (σ : DecRule (A := A)) (s : X)
  : total_var (fun s _ => pmf_ret (next s)) reward γ hγ0 hγ1 σ s = 0.
Proof.
  rewrite total_var_disc, (disc_expect_ext _ _ _ _ _ s _ (fun _ => 0)
                              (step_var_ret next reward γ hγ0 hγ1 σ)).
  rewrite disc_expect_const. cring_paths.
Qed.
