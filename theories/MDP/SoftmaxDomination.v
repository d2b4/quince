(** Gradient domination for softmax policies. Take a softmax policy
    [π_θ] on listed actions, a start distribution [μ] with [μ(x) > 0]
    everywhere, and any deterministic policy [σ] choosing listed actions.
    Write [g_x] for the derivative of [V_θ(μ) = Σ_s μ(s) V_θ(s)] in the
    single score [θ(x, σ x)]. Then
    [V^σ(μ) - V_θ(μ) ≤ Σ_x |g_x| / ((1 - γ) μ(x) π_θ(σ x | x))], so a
    softmax policy whose partial derivatives are all small is nearly as
    good as [σ], in particular as an optimal policy; with [μ ≥ m] and
    [π_θ(σ x | x) ≥ c] everywhere the gap is at most
    [Σ_x |g_x| / ((1 - γ) m c)]. This is a form of the non-uniform
    Łojasiewicz inequality of Mei et al.'s lemma 8, in ℓ1 form, weighted
    by [1/μ(x)], and with their [ρ] equal to [μ]: with
    [Σ_x |g_x| ≤ √|X| ‖∇V‖₂] it gives their ℓ2 statement with
    [1/((1 - γ) m)] in place of their distribution mismatch coefficient
    [‖d^{π*}_μ / d^{π_θ}_μ‖_∞], which is at most [1/((1 - γ) m)]; it
    does not give theirs, which SoftmaxMismatch proves. The proof: [V^σ - V_θ] is the
    discounted expectation along [σ] of the advantage
    [A(x, σ x) = Q_θ(x, σ x) - V_θ(x)] (the Bellman residual of [V_θ]
    under [σ]), so at most [Σ_x |A(x, σ x)| / (1 - γ)]. By the softmax
    policy gradient, [g_x] is [π_θ(σ x | x) A(x, σ x)] (counted once per
    listing of [σ x]) times [Σ_s μ(s)] times the discounted visits to
    [x] from [s]. Those visits are at least [μ(x)], the first step from
    [x] itself. So [|A(x, σ x)| ≤ |g_x| / (μ(x) π_θ(σ x | x))].
    The partial derivatives and their factorisation are
    [SoftmaxPartial]'s; this file defines nothing new.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 8 (page 6; its first inequality proved on page
    28), and Agarwal, Kakade, Lee and Mahajan, "On the theory of policy
    gradient methods: optimality, approximation, and distribution
    shift", arXiv 1908.00261v5, lemma 4.1 (page 14), the gradient
    domination of the direct parameterization, for the form of the
    statement; nothing copied.

    Contents:
    1. The gap to a deterministic policy
    2. Gradient domination

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations Orders OrderedRing CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap
  FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import Pmf Mdp BellmanResidual StochasticPolicy
  SoftmaxPolicy SoftmaxPartial.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The gap to a deterministic policy *)

Section Domination.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, DecidablePaths (A s)}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ : forall s, A s -> R)
    (σ : DecRule (A := A)) (μ : X -> R).

  Local Notation pol := (softmax acts ne θ).
  Local Notation p := (softmax_weight acts θ).
  Local Notation Vθ := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation Dθ := (disc_expect (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule).
  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation g := (score_grad t reward acts ne γ hγ0 hγ1 θ σ μ).

  Local Notation visits x := (fsum (fun s => μ s * Dθ s (fun y => if dec_paths x y then 1 else 0))).

  (** How often [σ x] is listed, weighted by [π_θ]. *)
  Local Notation listed x
    := (list_sum (list_map (fun a => p x a * (if dec_paths (σ x) a then 1 else 0)) (acts x))).

  Lemma value_gap `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : Vσ s - Vθ s = disc_expect t γ hγ0 hγ1 σ s (fun x => Q x (σ x) - Vθ x).
  Proof.
    refine (bellman_residual t reward γ hγ0 hγ1 σ s _ @ _).
    apply disc_expect_ext. intros x. reflexivity.
  Qed.

  (** * 2. Gradient domination *)

  Lemma advantage_le_score_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      (hσ : forall s, InList (σ s) (acts s)) (hμ : forall x, 0 < μ x) (x : X)
    : Rabs (Q x (σ x) - Vθ x) ≤ Rabs (g x) * / (μ x * p x (σ x)).
  Proof.
    assert (hp : 0 < p x (σ x)).
    { unfold softmax_weight.
      exact (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos acts ne θ x))). }
    assert (hl : p x (σ x) ≤ listed x).
    { refine (transport (fun z => z ≤ _) _ (list_sum_map_inlist_le (fun a => p x a * (if dec_paths (σ x) a then 1 else 0))
                                               (acts x) _ (σ x) (hσ x))).
      - cbn beta. destruct (dec_paths (σ x) (σ x)) as [q | q]; [cring_paths | destruct (q idpath)].
      - intros a _. apply Rmult_le_pos; [exact (softmax_nonneg acts ne θ x a) |].
        destruct (dec_paths (σ x) a); linarith. }
    assert (hv : μ x ≤ visits x).
    { assert (nn : forall s, 0 ≤ μ s * Dθ s (fun y => if dec_paths x y then 1 else 0)).
      { intros s. apply Rmult_le_pos; [pose proof (hμ s); linarith |].
        refine (Rle_trans _ _ _ _ (disc_expect_ge_start _ γ hγ0 hγ1 _ s _ _)).
        - destruct (dec_paths x s); linarith.
        - intros y. destruct (dec_paths x y); linarith. }
      refine (Rle_trans _ _ _ _ (fsum_term_le _ nn x)).
      pose proof (disc_expect_ge_start (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule x
                    (fun y => if dec_paths x y then 1 else 0)) as d.
      cbn beta in d. destruct (dec_paths x x) as [q | q]; [| destruct (q idpath)].
      pose proof (hμ x). pose proof (d (fun y => ltac:(destruct (dec_paths x y); linarith))) as d1.
      refine (transport (fun z => z ≤ _) (Rmult_1_r (μ x)) (Rmult_le_compat_l _ _ _ _ d1)).
      linarith. }
    rewrite score_grad_factor.
    generalize dependent (listed x). generalize dependent (visits x). intros Vis hv L hl.
    rewrite !Rabs_mult, (Rabs_pos_eq L) by linarith.
    rewrite (Rabs_pos_eq Vis) by (pose proof (hμ x); linarith).
    set (a := Rabs (Q x (σ x) - Vθ x)). assert (ha : 0 ≤ a) by apply Rabs_pos.
    assert (hmp : 0 < μ x * p x (σ x)) by exact (Rmult_lt_0_compat _ _ (hμ x) hp).
    assert (k : μ x * p x (σ x) * a ≤ L * a * Vis).
    { pose proof (Rmult_le_compat_r (p x (σ x)) _ _ (Rlt_le_incl _ _ hp) hv) as h1.
      pose proof (Rmult_le_compat_l Vis _ _ ltac:(pose proof (hμ x); linarith) hl) as h2.
      assert (h3 : μ x * p x (σ x) ≤ Vis * L) by linarith.
      refine (transport (fun z => _ ≤ z) _ (Rmult_le_compat_r a _ _ ha h3)). cring_paths. }
    refine (transport (fun z => z ≤ _) _
              (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hmp)) k)).
    transitivity (a * ((μ x * p x (σ x)) * / (μ x * p x (σ x)))); [cring_paths |].
    rewrite (Rinv_l _ (Rlt_neq _ hmp)). cring_paths.
  Qed.

  Theorem softmax_gradient_domination `{lem : ExcludedMiddle} `{ua : Univalence}
      (hσ : forall s, InList (σ s) (acts s)) (hμ : forall x, 0 < μ x) (hμ1 : fsum μ = 1)
    : fsum (fun s => μ s * (Vσ s - Vθ s))
      ≤ / (1 - γ) * fsum (fun x => Rabs (g x) * / (μ x * p x (σ x))).
  Proof.
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ hg) as hi.
    set (B := fsum (fun x => Rabs (Q x (σ x) - Vθ x))).
    assert (step : forall s, μ s * (Vσ s - Vθ s) ≤ μ s * (B * / (1 - γ))).
    { intros s. apply Rmult_le_compat_l; [pose proof (hμ s); linarith |].
      rewrite value_gap. refine (Rle_trans _ _ _ (Rle_abs _) _).
      apply disc_expect_abs_bound. intros x.
      exact (fsum_term_le (fun y => Rabs (Q y (σ y) - Vθ y)) (fun y => Rabs_pos _) x). }
    refine (Rle_trans _ _ _ (fsum_le _ _ step) _).
    rewrite <- fsum_mult_r, hμ1.
    assert (hB : B ≤ fsum (fun x => Rabs (g x) / (μ x * p x (σ x))))
      by exact (fsum_le _ _ (advantage_le_score_grad hσ hμ)).
    refine (transport (fun z => z ≤ _) _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) hB)).
    cring_paths.
  Qed.

  Corollary softmax_gradient_domination_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      (hσ : forall s, InList (σ s) (acts s)) (hμ : forall x, 0 < μ x) (hμ1 : fsum μ = 1)
      (m c : R) (hm : 0 < m) (hc : 0 < c)
    (hμm : forall x, m ≤ μ x) (hpc : forall x, c ≤ p x (σ x))
    : fsum (fun s => μ s * (Vσ s - Vθ s))
      ≤ / (1 - γ) * / (m * c) * fsum (fun x => Rabs (g x)).
  Proof.
    refine (Rle_trans _ _ _ (softmax_gradient_domination hσ hμ hμ1) _).
    assert (hg : 0 < 1 - γ) by linarith.
    pose proof (Rinv_pos _ hg) as hi.
    assert (hmc : 0 < m * c) by exact (Rmult_lt_0_compat _ _ hm hc).
    transitivity (/ (1 - γ) * fsum (fun x => Rabs (g x) * / (m * c))).
    - apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hi) |].
      apply fsum_le. intros x. apply Rmult_le_compat_l; [apply Rabs_pos |].
      apply Rinv_le_contravar; [exact hmc |].
      pose proof (Rmult_le_compat_r c _ _ (Rlt_le_incl _ _ hc) (hμm x)) as h1.
      pose proof (Rmult_le_compat_l (μ x) _ _ ltac:(pose proof (hμ x); linarith) (hpc x)) as h2.
      linarith.
    - rewrite <- fsum_mult_r. set (G := fsum (fun x : X => Rabs (g x))).
      refine (transport (fun z => _ ≤ z) _ (Rle_refl _)). cring_paths.
  Qed.

End Domination.
