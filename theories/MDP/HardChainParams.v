(** The parameters of lemma 16 of Azar, Munos and Kappen. For a
    discount [1/2 ≤ γ < 1], write [u = 1 - γ] (so [β = 1/u]) and take
    [p₀ = (4γ - 1)/(3γ)], so that [1 - γp₀ = 4u/3], and
    [α = 2(1 - γp₀)²ε/γ²]. For [0 < ε] with [256 εu ≤ 1] the two
    probabilities [p₀ ≤ p₁ = p₀ + α] lie in [(0, 1)], with [2/3 ≤ p₀],
    [u/3 ≤ 1 - p₀], [α ≤ 18u²ε] and [u/4 ≤ 1 - p₁], and the values
    [γ/(1 - γp)] of the two chains of MDP/HardChain are more than [2ε]
    apart. MDP/HardChainRate bounds the two-point rate at these
    parameters and gives lemma 16.
    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, the choice
    of [α] (pp. 21-22) and [p = (4γ - 1)/(3γ)] (p. 23), with constants
    of this file's own: the paper's are [c₁ = 8100], [c'₂ = 6] and
    [γ ≥ 0.4]. Split from MDP/HardChainRate on 2026-10-29 (fix of
    S15-12), statements unchanged.
    Contents:
    1. The parameters
    2. The gap between the two values
    3. Examples
    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.


(** The side conditions of [cfield_paths] here: each denominator is a
    small numeral or positive by a hypothesis in context. *)
Local Ltac nonzero := repeat split; apply Rlt_neq;
  first [ assumption | change (0 < (1 : R)); linarith | change (0 < (2 : R)); linarith
        | change (0 < (3 : R)); linarith
        | change (0 < (4 : R)); linarith | change (0 < (2 : R) * 2); linarith ].

(** * 1. The parameters *)

(** The staying probability of the first chain, [(4γ - 1)/(3γ)]. *)
Definition hard_p `{lem : ExcludedMiddle} `{ua : Univalence} (γ : R) : R := (4 * γ - 1) / (3 * γ).

(** The gap [α = 2(1 - γp₀)²ε/γ²] between the two chains' probabilities. *)
Definition hard_alpha `{lem : ExcludedMiddle} `{ua : Univalence} (γ ε : R) : R
  := 2 * ((1 - γ * hard_p γ) * (1 - γ * hard_p γ)) * ε / (γ * γ).

Section HardParams.

  Context (γ ε : R) (hγ1 : γ < 1) (hε : 0 < ε) (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  Lemma hard_gamma_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : 0 < γ.
  Proof. pose proof (Rinv_pos 2 ltac:(linarith)). linarith. Qed.

  Lemma hard_u_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : 0 < u.
  Proof. linarith. Qed.

  Lemma hard_u_le `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : u ≤ / 2.
  Proof.
    assert (e : / 2 = 1 - / 2) by (cfield_paths; nonzero).
    linarith.
  Qed.

  Lemma hard_denom `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) : 1 - γ * p0 = 4 * u / 3.
  Proof.
    pose proof (hard_gamma_pos hγ) as g. unfold hard_p. cfield_paths. nonzero.
  Qed.

  Lemma hard_p_ge `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : 2 / 3 ≤ p0.
  Proof.
    pose proof (hard_gamma_pos hγ) as g.
    assert (e : p0 - 2 / 3 = (2 * γ - 1) * / (3 * γ)).
    { unfold hard_p. cfield_paths. nonzero. }
    assert (h2 : 0 ≤ 2 * γ - 1).
    { assert (e2 : 2 * / 2 = 1) by (cfield_paths; nonzero).
      linarith. }
    pose proof (Rmult_le_pos _ _ h2 (Rlt_le_incl _ _ (Rinv_pos (3 * γ) ltac:(linarith)))).
    linarith.
  Qed.

  Lemma hard_one_minus_p `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : u / 3 ≤ 1 - p0.
  Proof.
    pose proof (hard_gamma_pos hγ) as g.
    assert (e : 1 - p0 = u * / (3 * γ)).
    { unfold hard_p. cfield_paths. nonzero. }
    rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (hard_u_pos hγ)) |].
    apply Rinv_le_contravar; linarith.
  Qed.

  Lemma hard_alpha_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : 0 < α.
  Proof.
    pose proof (hard_gamma_pos hγ) as g. pose proof (hard_u_pos hγ) as hu.
    unfold hard_alpha. rewrite (hard_denom hγ).
    assert (0 < 2 * (4 * u / 3 * (4 * u / 3)) * ε) by
      (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [linarith | apply Rmult_lt_0_compat; linarith] | exact hε]).
    apply Rmult_lt_0_compat; [assumption | exact (Rinv_pos _ (Rmult_lt_0_compat _ _ g g))].
  Qed.

  (** [α ≤ 18u²ε], as [1/γ² ≤ 4] and [1 - γp₀ = 4u/3 ≤ 3u/2]. *)
  Lemma hard_alpha_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) : α ≤ (4 * 4 + 2) * (u * u * ε).
  Proof.
    pose proof (hard_gamma_pos hγ) as g. pose proof (hard_u_pos hγ) as hu.
    assert (hg : / (γ * γ) ≤ 4).
    { assert (e : 4 = / (/ 2 * / 2)) by (cfield_paths; nonzero).
      rewrite e. pose proof (Rinv_pos 2 ltac:(linarith)) as h2. apply Rinv_le_contravar.
      - exact (Rmult_lt_0_compat _ _ h2 h2).
      - exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2) hγ)
                 (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ g) hγ)). }
    unfold hard_alpha. rewrite (hard_denom hγ).
    set (d := 4 * u / 3).
    assert (hd0 : 0 ≤ d) by (unfold d; linarith).
    assert (hd : d ≤ 3 * u / 2) by (unfold d; linarith).
    assert (hdd : d * d ≤ 3 * u / 2 * (3 * u / 2))
      by exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hd0 hd)
                  (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ hd0 hd) hd)).
    assert (hn : 0 ≤ 2 * (d * d) * ε).
    { pose proof (Rle_0_sqr d). pose proof (Rlt_le_incl _ _ hε).
      apply Rmult_le_pos; [linarith | assumption]. }
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hn hg) _).
    assert (k : 2 * (d * d) * ε * 4 ≤ 2 * (3 * u / 2 * (3 * u / 2)) * ε * 4).
    { apply Rmult_le_compat_r; [linarith |].
      apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ hε) |].
      apply Rmult_le_compat_l; [linarith | exact hdd]. }
    assert (e : 2 * (3 * u / 2 * (3 * u / 2)) * ε * 4 = (4 * 4 + 2) * (u * u * ε))
      by (cfield_paths; nonzero).
    rewrite e in k. exact k.
  Qed.

  Lemma hard_alpha_small `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : α ≤ u / 12.
  Proof.
    pose proof (hard_u_pos hγ) as hu. pose proof (hard_alpha_le hγ) as l.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hu) hεu) as k.
    assert (e : u * (4 * 4 * 4 * 4 * (ε * u)) = 4 * 4 * 4 * 4 * (u * u * ε)) by cring_paths.
    rewrite e in k. revert l k. generalize (u * u * ε). intros m l k.
    assert (e1 : u * 1 = u) by cring_paths. rewrite e1 in k.
    linarith.
  Qed.

  Lemma hard_p1_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) : u / 4 ≤ 1 - (p0 + α).
  Proof. pose proof (hard_one_minus_p hγ). pose proof (hard_alpha_small hγ). linarith. Qed.

  (** The two probabilities lie in [(0, 1)]. *)
  Lemma hard_p0_pos `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : 0 < p0.
  Proof. pose proof (hard_p_ge hγ). linarith. Qed.

  Lemma hard_p0_le `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : p0 ≤ p0 + α.
  Proof. pose proof (hard_alpha_pos hγ). linarith. Qed.

  Lemma hard_p1_lt `{lem : ExcludedMiddle} `{ua : Univalence} (hγ : / 2 ≤ γ) : p0 + α < 1.
  Proof. pose proof (hard_p1_gap hγ). pose proof (hard_u_pos hγ). linarith. Qed.

  (** * 2. The gap between the two values *)

  Theorem hard_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) : γ / (1 - γ * p0) + 2 * ε < γ / (1 - γ * (p0 + α)).
  Proof.
    pose proof (hard_gamma_pos hγ) as g. pose proof (hard_alpha_pos hγ) as a.
    set (d := 1 - γ * p0).
    assert (hd : 0 < d) by (unfold d; rewrite (hard_denom hγ); pose proof (hard_u_pos hγ); linarith).
    set (v := 1 - γ * (p0 + α)).
    assert (ev : v = d - γ * α) by (unfold v, d; cring_paths).
    assert (hv : 0 < v).
    { unfold v. pose proof (hard_p1_lt hγ). pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ g)
        (Rlt_le_incl _ _ (hard_p1_lt hγ))). linarith. }
    assert (ea : γ * γ * α = 2 * (d * d) * ε).
    { unfold hard_alpha. fold d. cfield_paths. nonzero. }
    (** [γd - (γ + 2εd)v = 2εd·γα > 0], with [v = d - γα] and [γ²α = 2d²ε]. *)
    assert (key : 0 < γ * d - (γ + 2 * ε * d) * v).
    { rewrite ev.
      assert (e : γ * d - (γ + 2 * ε * d) * (d - γ * α)
                  = (γ * γ * α - 2 * (d * d) * ε) + 2 * ε * d * (γ * α)) by cring_paths.
      rewrite e, ea.
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat 2 ε
                    ltac:(linarith) hε) hd) (Rmult_lt_0_compat _ _ g a)).
      linarith. }
    assert (e : γ / v - (γ / d + 2 * ε) = (γ * d - (γ + 2 * ε * d) * v) * / (d * v))
      by (cfield_paths; nonzero).
    pose proof (Rmult_lt_0_compat _ _ key (Rinv_pos _ (Rmult_lt_0_compat _ _ hd hv))).
    linarith.
  Qed.

End HardParams.

(** * 3. Examples *)

Example hard_p_value `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ : R) : hard_p γ = (4 * γ - 1) / (3 * γ) := idpath.

Example hard_alpha_value `{lem : ExcludedMiddle} `{ua : Univalence} (γ ε : R)
  : hard_alpha γ ε = 2 * ((1 - γ * hard_p γ) * (1 - γ * hard_p γ)) * ε / (γ * γ) := idpath.
