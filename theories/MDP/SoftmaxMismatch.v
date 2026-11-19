(** The non-uniform Łojasiewicz inequality for softmax policies of an
    MDP with the distribution mismatch coefficient, as Mei et al. state
    it. Take a softmax policy [π_θ] on listed actions, start weights [μ]
    for the objective [V_θ(μ)], whose gradient has the norm [√G] of
    SoftmaxGradient, a deterministic rule [σ] on listed actions, and
    weights [ρ ≥ 0]; write [d^σ_ρ] and [d^{π_θ}_μ] for the occupancies of
    Occupancy. Then for any [0 ≤ c ≤ π_θ(σ x | x)] and any [C ≥ 0] with
    [d^σ_ρ ≤ C d^{π_θ}_μ], [c (V^σ(ρ) - V_θ(ρ)) ≤ √S C √G] over the [S]
    states ([softmax_lojasiewicz_occupancy]). For [μ > 0] the mismatch
    coefficient [‖d^σ_ρ / d^{π_θ}_μ‖_∞] is such a [C], the least one
    ([softmax_lojasiewicz_mismatch]), and for distributions [μ] and [ρ]
    it is at least 1 ([mismatch_ge_one]), which gives lemma 8 in the
    paper's form
    [‖∇V_θ(μ)‖₂ ≥ c (V^σ(ρ) - V_θ(ρ)) / (√S ‖d^σ_ρ / d^{π_θ}_μ‖_∞)]
    ([softmax_lojasiewicz_mei]). The proof is the paper's: by the
    performance difference lemma (SoftmaxDomination's [value_gap]) the
    gap is the sum of the advantages [A_θ(x, σ x)] against [d^σ_ρ] over
    [1 - γ]; through [d^σ_ρ ≤ C d^{π_θ}_μ] each is bounded by the
    gradient's coordinate [(x, σ x)], which is
    [d^{π_θ}_μ(x) π_θ(σ x | x) A_θ(x, σ x) / (1 - γ)]; and
    [Σ_x |a_x| ≤ √S (Σ_x a_x²)^{1/2}].

    Differences from the paper's lemma 8. The paper takes [π*] optimal
    and [c = min_s π_θ(a*(s) | s)]; here [σ] is any deterministic rule on
    listed actions and [c] any lower bound of its weights, of which the
    minimum is the largest. The gradient's norm is SoftmaxGradient's
    [√G], whose coordinates are the listed actions, counted once per
    listing. The first theorem needs neither [μ > 0], nor distributions,
    nor the coefficient itself; the second needs [μ > 0] (the paper's
    assumption 2) but not distributions. No [ExcludedMiddle]. No new
    definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 8 (page 6; restated on page 27 as (258), proved
    on page 28, (263) to (272)); nothing copied.

    Contents:
    1. Lemma 8 with any start weights

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Notations Orders OrderedRing CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt FiniteMax.
From Quince.MDP Require Import Pmf Mdp BellmanResidual StochasticPolicy
  SoftmaxPolicy SoftmaxDomination SoftmaxGradient SoftmaxLojasiewicz Occupancy.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Lemma 8 with any start weights *)

Section Mismatch.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ ρ : X -> R)
    (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)) (θ : forall s, A s -> R).

  Local Notation Vσ := (ltv t reward σ γ hγ0 hγ1).
  Local Notation V := (pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts (softmax acts ne θ) γ hγ0 hγ1).
  Local Notation g := (softmax_grad t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation G := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation n := (fsum (fun _ : X => 1)).
  Local Notation p := (softmax_weight acts θ).
  Local Notation N := (softmax_visits t acts ne γ hγ0 hγ1 μ θ).
  Local Notation dσ := (occupancy t γ hγ0 hγ1 σ ρ).
  Local Notation dθ := (occupancy (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule μ).
  Local Notation gap := (fsum (fun s => ρ s * (Vσ s - V s))).

  (** The occupancy of [π_θ] is [1 - γ] times SoftmaxGradient's visits. *)
  Lemma occupancy_softmax `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : dθ x = (1 - γ) * N x.
  Proof.
    unfold occupancy, occ_expect, softmax_visits. rewrite fsum_mult_l.
    apply fsum_ext. intros s. cring_paths.
  Qed.

  (** [Σ_x |g(x, σ x)| ≤ √S √G]. *)
  Lemma grad_sigma_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      : fsum (fun x => Rabs (g x (σ x))) ≤ sqrt n * sqrt G.
  Proof.
    pose proof (fsum_abs_sq (fun x => g x (σ x))) as h. cbv beta in h.
    pose proof (grad_sigma_sq t reward acts ne γ hγ0 hγ1 μ σ hσ θ) as k.
    assert (hn : 0 ≤ n) by (apply fsum_nonneg; intros; exact (Rlt_le_incl _ _ Rlt_0_1)).
    pose proof (grad_sq_nonneg t reward acts ne γ hγ0 hγ1 μ θ) as hG.
    set (S1 := fsum (fun x => Rabs (g x (σ x)))) in *.
    assert (hS1 : 0 ≤ S1) by (apply fsum_nonneg; intros; apply Rabs_pos).
    rewrite <- (sqrt_mult_nonneg _ _ hn hG), <- (Rabs_pos_eq S1 hS1).
    apply abs_le_sqrt. refine (Rle_trans _ _ _ h _).
    exact (Rmult_le_compat_l _ _ _ hn k).
  Qed.

  Theorem softmax_lojasiewicz_occupancy `{lem : ExcludedMiddle} `{ua : Univalence}
      (c C : R) (hρ : forall s, 0 ≤ ρ s)
    (hc0 : 0 ≤ c) (hc : forall x, c ≤ p x (σ x)) (hC0 : 0 ≤ C) (hC : forall x, dσ x ≤ C * dθ x)
    : c * gap ≤ sqrt n * C * sqrt G.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg. pose proof (Rinv_pos _ hg) as hi.
    set (a := fun x => Q x (σ x) - V x).
    assert (e1 : gap = fsum (fun s => ρ s * disc_expect t γ hγ0 hγ1 σ s a)).
    { apply fsum_ext. intros s. rewrite (value_gap t reward acts ne γ hγ0 hγ1 θ σ s). reflexivity. }
    assert (h2 : gap ≤ / (1 - γ) * fsum (fun x => Rabs (a x) * dσ x)).
    { rewrite e1, <- occupancy_expect. apply fsum_le. intros s.
      apply Rmult_le_compat_l; [exact (hρ s) |].
      apply disc_expect_le. intros x. apply Rle_abs. }
    assert (h3 : forall x, c * (Rabs (a x) * dσ x) ≤ C * ((1 - γ) * Rabs (g x (σ x)))).
    { intros x.
      pose proof (occupancy_nonneg t γ hγ0 hγ1 σ ρ hρ x) as hd.
      assert (hp : 0 ≤ p x (σ x)) by exact (softmax_nonneg acts ne θ x (σ x)).
      assert (ha : 0 ≤ Rabs (a x)) by apply Rabs_pos.
      assert (hgx : N x * (p x (σ x) * Rabs (a x)) ≤ Rabs (g x (σ x))).
      { unfold softmax_grad.
        rewrite Rabs_mult, (Rabs_mult (p x (σ x))), (Rabs_pos_eq (p x (σ x)) hp).
        apply Rmult_le_compat_r; [exact (Rmult_le_pos _ _ hp ha) | apply Rle_abs]. }
      transitivity (p x (σ x) * (Rabs (a x) * dσ x)).
      { apply Rmult_le_compat_r; [exact (Rmult_le_pos _ _ ha hd) | exact (hc x)]. }
      transitivity (p x (σ x) * (Rabs (a x) * (C * dθ x))).
      { apply Rmult_le_compat_l; [exact hp |]. apply Rmult_le_compat_l; [exact ha | exact (hC x)]. }
      rewrite occupancy_softmax.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hC0 (Rlt_le_incl _ _ hg)) hgx) as k.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ k)); cring_paths. }
    assert (h4 : c * fsum (fun x => Rabs (a x) * dσ x)
                 ≤ C * (1 - γ) * fsum (fun x => Rabs (g x (σ x)))).
    { rewrite !fsum_mult_l. apply fsum_le. intros x.
      refine (Rle_rewrite_r _ (h3 x)). cring_paths. }
    pose proof grad_sigma_abs as h5.
    set (S1 := fsum (fun x => Rabs (a x) * dσ x)) in *.
    set (S2 := fsum (fun x => Rabs (g x (σ x)))) in *.
    transitivity (/ (1 - γ) * (c * S1)).
    { pose proof (Rmult_le_compat_l _ _ _ hc0 h2) as k.
      refine (Rle_rewrite_r _ k). cring_paths. }
    transitivity (/ (1 - γ) * (C * (1 - γ) * S2)).
    { exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) h4). }
    transitivity (C * S2).
    { refine (Rle_rewrite_l _ (Rle_refl _)). cfield_paths. repeat split; positivity. }
    pose proof (Rmult_le_compat_l _ _ _ hC0 h5) as k.
    refine (Rle_rewrite_r _ k). cring_paths.
  Qed.

  Context (hμ : forall x, 0 < μ x).

  Lemma occupancy_softmax_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : 0 < dθ x.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg.
    rewrite occupancy_softmax.
    pose proof (visits_ge_start t acts ne γ hγ0 hγ1 μ θ (fun s => Rlt_le_incl _ _ (hμ s)) x) as h.
    exact (Rmult_lt_0_compat _ _ hg (Rlt_le_trans _ _ _ (hμ x) h)).
  Qed.

  Lemma occupancy_le_mismatch `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) : dσ x ≤ mismatch_coeff dσ dθ * dθ x.
  Proof.
    pose proof (occupancy_softmax_pos x) as hd.
    refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hd)
                               (fmax_ge (fun y => dσ y / dθ y) x))).
    cfield_paths. repeat split; positivity.
  Qed.

  Theorem softmax_lojasiewicz_mismatch `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (hρ : forall s, 0 ≤ ρ s)
    (hc0 : 0 ≤ c) (hc : forall x, c ≤ p x (σ x))
    : c * gap ≤ sqrt n * mismatch_coeff dσ dθ * sqrt G.
  Proof.
    exact (softmax_lojasiewicz_occupancy c _ hρ hc0 hc (fmax_nonneg _) occupancy_le_mismatch).
  Qed.

  (** For distributions [μ] and [ρ] the mismatch coefficient is at least 1. *)
  Lemma mismatch_ge_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hρ1 : fsum ρ = 1) : 1 ≤ mismatch_coeff dσ dθ.
  Proof.
    pose proof (occupancy_sum t γ hγ0 hγ1 σ ρ) as e. rewrite hρ1 in e.
    pose proof (occupancy_sum (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule μ) as e'.
    rewrite hμ1 in e'.
    pose proof (fsum_le _ _ occupancy_le_mismatch) as k.
    rewrite e, <- fsum_mult_l, e' in k. refine (Rle_rewrite_r _ k). cring_paths.
  Qed.

  Lemma state_count_ge_one `{lem : ExcludedMiddle} `{ua : Univalence} (hμ1 : fsum μ = 1) : 1 ≤ n.
  Proof.
    pose proof (occupancy_sum (pol_kernel t acts (softmax acts ne θ)) γ hγ0 hγ1 pol_rule μ) as e.
    rewrite hμ1 in e. refine (transport (fun z => z ≤ n) e (fsum_le _ _ (fun x => _))).
    exact (transport (fun z => dθ x ≤ z) e
             (fsum_term_le _ (fun y => Rlt_le_incl _ _ (occupancy_softmax_pos y)) x)).
  Qed.

  (** Lemma 8 in the paper's form,
      [‖∇V_θ(μ)‖₂ ≥ c (V^σ(ρ) - V_θ(ρ)) / (√S ‖d^σ_ρ / d^{π_θ}_μ‖_∞)]. *)
  Theorem softmax_lojasiewicz_mei `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (hρ0 : forall s, 0 ≤ ρ s) (hρ1 : fsum ρ = 1)
      (c : R) (hc0 : 0 ≤ c) (hc : forall x, c ≤ p x (σ x))
    : c * / (sqrt n * mismatch_coeff dσ dθ) * gap ≤ sqrt G.
  Proof.
    pose proof (softmax_lojasiewicz_mismatch c hρ0 hc0 hc) as h.
    assert (hK : 0 < sqrt n * mismatch_coeff dσ dθ).
    { apply Rmult_lt_0_compat.
      - apply sqrt_lt_pos. pose proof (state_count_ge_one hμ1). linarith.
      - pose proof (mismatch_ge_one hμ1 hρ1). linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hK)) h) as k.
    set (K := sqrt n * mismatch_coeff dσ dθ) in *. clearbody K.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ k)).
    - cring_paths.
    - cfield_paths. repeat split; positivity.
  Qed.

End Mismatch.
