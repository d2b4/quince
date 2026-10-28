(** Lemma 16 of Azar, Munos and Kappen at its parameters. For a
    discount [1/2 ≤ γ < 1], write [u = 1 - γ] (so [β = 1/u]) and take
    [p₀ = (4γ - 1)/(3γ)], so that [1 - γp₀ = 4u/3], and
    [α = 2(1 - γp₀)²ε/γ²]. For [0 < ε] with [256 εu ≤ 1] the two
    probabilities [p₀ ≤ p₁ = p₀ + α] lie in [(0, 1)], the values
    [γ/(1 - γp)] of the two chains of MDP/HardChain are more than [2ε]
    apart, and the rate of Probability/TwoPointBound is at most
    [256 ε² u³ ≤ 1/2]. So for any estimator of the [t] draws from a
    rewarding state, under one of the two chains it misses the optimal
    Q-value of the pair by more than [ε] with probability at least
    [exp (-1024 t ε² u³)/4], [u³ = 1/β³].

    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, lemma 16 and
    the choice of [α] (pp. 21-22), and [p = (4γ - 1)/(3γ)] (p. 23), with
    constants of this file's own: the paper's are [c₁ = 8100], [c'₂ = 6]
    and [γ ≥ 0.4].

    Contents:
    1. The parameters
    2. The gap between the two values
    3. The rate
    4. Lemma 16 for the class
    5. Examples

    Layer: MDP.
    Dependencies: HardChain, QValues; Probability FiniteSpace,
    BernoulliHistory, TwoPointBound; Analysis Exp; Combinatorics
    FiniteTypes; Reals Axioms, Derived, Ring, Order, Inequalities,
    Archimedean; Numbers Linarith; Hierarchy Operations, Notations; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Probability Require Import FiniteSpace BernoulliHistory TwoPointBound.
From Quince.MDP Require Import QValues HardChain.
Local Open Scope hierarchy_scope.

(** The side conditions of [field_paths] here: each denominator is a
    small numeral or positive by a hypothesis in context. *)
Local Ltac nonzero := repeat split; apply Rlt_Req_neq';
  first [ assumption | change (0 < (1 : R)); linarith | change (0 < (2 : R)); linarith
        | change (0 < (3 : R)); linarith
        | change (0 < (4 : R)); linarith | change (0 < (2 : R) * 2); linarith ].

(** * 1. The parameters *)

(** The staying probability of the first chain, [(4γ - 1)/(3γ)]. *)
Definition hard_p (γ : R) : R := (4 * γ - 1) / (3 * γ).

(** The gap [α = 2(1 - γp₀)²ε/γ²] between the two chains' probabilities. *)
Definition hard_alpha (γ ε : R) : R
  := 2 * ((1 - γ * hard_p γ) * (1 - γ * hard_p γ)) * ε / (γ * γ).

Section HardRate.

  Context (γ ε : R) (hγ : / 2 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  Lemma hard_gamma_pos : 0 < γ.
  Proof. pose proof (Rinv_pos 2 ltac:(linarith)). linarith. Qed.

  Lemma hard_u_pos : 0 < u.
  Proof. linarith. Qed.

  Lemma hard_u_le : u ≤ / 2.
  Proof.
    assert (e : / 2 = 1 - / 2) by (field_paths; nonzero).
    linarith.
  Qed.

  Lemma hard_denom : 1 - γ * p0 = 4 * u / 3.
  Proof.
    pose proof hard_gamma_pos as g. unfold hard_p. field_paths. nonzero.
  Qed.

  Lemma hard_p_ge : 2 / 3 ≤ p0.
  Proof.
    pose proof hard_gamma_pos as g.
    assert (e : p0 - 2 / 3 = (2 * γ - 1) * / (3 * γ)).
    { unfold hard_p. field_paths. nonzero. }
    assert (h2 : 0 ≤ 2 * γ - 1).
    { assert (e2 : 2 * / 2 = 1) by (field_paths; nonzero).
      linarith. }
    pose proof (Rmult_le_pos _ _ h2 (Rlt_le_incl _ _ (Rinv_pos (3 * γ) ltac:(linarith)))).
    linarith.
  Qed.

  Lemma hard_one_minus_p : u / 3 ≤ 1 - p0.
  Proof.
    pose proof hard_gamma_pos as g.
    assert (e : 1 - p0 = u * / (3 * γ)).
    { unfold hard_p. field_paths. nonzero. }
    rewrite e. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hard_u_pos) |].
    apply Rinv_le_contravar; linarith.
  Qed.

  Lemma hard_alpha_pos : 0 < α.
  Proof.
    pose proof hard_gamma_pos as g. pose proof hard_u_pos as hu.
    unfold hard_alpha. rewrite hard_denom.
    assert (0 < 2 * (4 * u / 3 * (4 * u / 3)) * ε) by
      (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [linarith | apply Rmult_lt_0_compat; linarith] | exact hε]).
    apply Rmult_lt_0_compat; [assumption | exact (Rinv_pos _ (Rmult_lt_0_compat _ _ g g))].
  Qed.

  (** [α ≤ 18u²ε], as [1/γ² ≤ 4] and [1 - γp₀ = 4u/3 ≤ 3u/2]. *)
  Lemma hard_alpha_le : α ≤ (4 * 4 + 2) * (u * u * ε).
  Proof.
    pose proof hard_gamma_pos as g. pose proof hard_u_pos as hu.
    assert (hg : / (γ * γ) ≤ 4).
    { assert (e : 4 = / (/ 2 * / 2)) by (field_paths; nonzero).
      rewrite e. pose proof (Rinv_pos 2 ltac:(linarith)) as h2. apply Rinv_le_contravar.
      - exact (Rmult_lt_0_compat _ _ h2 h2).
      - exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h2) hγ)
                 (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ g) hγ)). }
    unfold hard_alpha. rewrite hard_denom.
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
      by (field_paths; nonzero).
    rewrite e in k. exact k.
  Qed.

  Lemma hard_alpha_small : α ≤ u / 12.
  Proof.
    pose proof hard_u_pos as hu. pose proof hard_alpha_le as l.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hu) hεu) as k.
    assert (e : u * (4 * 4 * 4 * 4 * (ε * u)) = 4 * 4 * 4 * 4 * (u * u * ε)) by ring_paths.
    rewrite e in k. revert l k. generalize (u * u * ε). intros m l k.
    assert (e1 : u * 1 = u) by ring_paths. rewrite e1 in k.
    linarith.
  Qed.

  Lemma hard_p1_gap : u / 4 ≤ 1 - (p0 + α).
  Proof. pose proof hard_one_minus_p. pose proof hard_alpha_small. linarith. Qed.

  (** The two probabilities lie in [(0, 1)]. *)
  Lemma hard_p0_pos : 0 < p0.
  Proof. pose proof hard_p_ge. linarith. Qed.

  Lemma hard_p0_le : p0 ≤ p0 + α.
  Proof. pose proof hard_alpha_pos. linarith. Qed.

  Lemma hard_p1_lt : p0 + α < 1.
  Proof. pose proof hard_p1_gap. pose proof hard_u_pos. linarith. Qed.

  (** * 2. The gap between the two values *)

  Theorem hard_gap : γ / (1 - γ * p0) + 2 * ε < γ / (1 - γ * (p0 + α)).
  Proof.
    pose proof hard_gamma_pos as g. pose proof hard_alpha_pos as a.
    set (d := 1 - γ * p0).
    assert (hd : 0 < d) by (unfold d; rewrite hard_denom; pose proof hard_u_pos; linarith).
    set (v := 1 - γ * (p0 + α)).
    assert (ev : v = d - γ * α) by (unfold v, d; ring_paths).
    assert (hv : 0 < v).
    { unfold v. pose proof hard_p1_lt. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ g)
        (Rlt_le_incl _ _ hard_p1_lt)). linarith. }
    assert (ea : γ * γ * α = 2 * (d * d) * ε).
    { unfold hard_alpha. fold d. field_paths. nonzero. }
    (** [γd - (γ + 2εd)v = 2εd·γα > 0], with [v = d - γα] and [γ²α = 2d²ε]. *)
    assert (key : 0 < γ * d - (γ + 2 * ε * d) * v).
    { rewrite ev.
      assert (e : γ * d - (γ + 2 * ε * d) * (d - γ * α)
                  = (γ * γ * α - 2 * (d * d) * ε) + 2 * ε * d * (γ * α)) by ring_paths.
      rewrite e, ea.
      pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat 2 ε
                    ltac:(linarith) hε) hd) (Rmult_lt_0_compat _ _ g a)).
      linarith. }
    assert (e : γ / v - (γ / d + 2 * ε) = (γ * d - (γ + 2 * ε * d) * v) * / (d * v))
      by (field_paths; nonzero).
    pose proof (Rmult_lt_0_compat _ _ key (Rinv_pos _ (Rmult_lt_0_compat _ _ hd hv))).
    linarith.
  Qed.

  (** * 3. The rate *)

  Theorem hard_rate_le : two_point_rate p0 (p0 + α) ≤ 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)).
  Proof.
    pose proof hard_u_pos as hu. pose proof hard_alpha_pos as a.
    pose proof hard_p0_pos as hp0.
    assert (hiu : 2 ≤ / u).
    { assert (e : 2 = / / 2) by (field_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [exact hu | exact hard_u_le]. }
    assert (i0 : / p0 ≤ 3 / 2).
    { assert (e : 3 / 2 = / (2 / 3)) by
        (field_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [| exact hard_p_ge].
      apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; linarith]. }
    assert (i1 : / (1 - (p0 + α)) ≤ 4 * / u).
    { assert (e : 4 * / u = / (u / 4)) by
        (field_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [| exact hard_p1_gap].
      apply Rmult_lt_0_compat; [exact hu | apply Rinv_pos; linarith]. }
    set (S := / p0 + / (1 - (p0 + α))).
    assert (hS : S ≤ (4 + 1) * / u) by (unfold S; linarith).
    assert (hS0 : 0 ≤ S).
    { unfold S. pose proof (Rinv_pos _ hp0). pose proof (Rinv_pos _ (ltac:(pose proof hard_p1_lt; linarith) : 0 < 1 - (p0 + α))).
      linarith. }
    set (X := (4 * 4 + 2) * (u * u * ε)).
    assert (hX : α * α ≤ X * X).
    { pose proof hard_alpha_le as l.
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ a) l)
               (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ a) l) l)). }
    assert (k : α * α * S ≤ X * X * ((4 + 1) * / u)).
    { exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hS0 hX)
               (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rle_0_sqr α) hX) hS)). }
    assert (e : two_point_rate p0 (p0 + α) = α * α * S / 8) by (unfold two_point_rate, S; ring_paths).
    assert (eX : X * X * ((4 + 1) * / u)
                 = (4 * 4 + 2) * (4 * 4 + 2) * (4 + 1) * (ε * ε * (u * u * u))).
    { unfold X. field_paths. nonzero. }
    rewrite eX in k. rewrite e.
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr ε)
                  (Rmult_le_pos _ _ (Rle_0_sqr u) (Rlt_le_incl _ _ hu))) as hm.
    revert k hm. generalize (α * α * S). generalize (ε * ε * (u * u * u)). intros m y k hm.
    linarith.
  Qed.

  Lemma hard_rate_half : 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)) ≤ / 2.
  Proof.
    pose proof hard_u_pos as hu. pose proof hard_u_le.
    assert (y0 : 0 ≤ ε * u) by (pose proof (Rmult_lt_0_compat _ _ hε hu); linarith).
    assert (y1 : ε * u ≤ 1) by linarith.
    assert (k1 : 4 * 4 * 4 * 4 * (ε * u) * (ε * u * u) ≤ 1 * (ε * u * u)).
    { apply Rmult_le_compat_r; [exact (Rmult_le_pos _ _ y0 (Rlt_le_incl _ _ hu)) | exact hεu]. }
    assert (k2 : ε * u * u ≤ 1 * u) by (apply Rmult_le_compat_r; [linarith | exact y1]).
    assert (e : 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)) = 4 * 4 * 4 * 4 * (ε * u) * (ε * u * u))
      by ring_paths.
    rewrite e. linarith.
  Qed.

  (** * 4. Lemma 16 for the class *)

  Context {S Ac : Type} `{Finite S} `{Finite Ac} (inhA : merely Ac) `{Funext}.

  (** For any estimator [f] of the [t] draws from [stay (s, a)], under
      the chain with [p ≡ p₀] or the one with [p ≡ p₀ + α] it misses the
      optimal Q-value at [(s, a)] by more than [ε] with probability at
      least [exp (-1024 t ε² u³)/4]. The proofs of the bounds on the two
      probabilities are any. *)
  Theorem hard_lemma16 (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
    (hγ0 : 0 ≤ γ) (t : nat) (f : hist t -> R) (s : S) (a : Ac)
    : (exp (- (4 * 4 * 4 * 4 * 4 * INR t * (ε * ε * (u * u * u)))) / 4
         ≤ prob (hist_space p0 hq0 hq1 t)
             (miss f (opt_q (hc_inh inhA) (hc_trans (fun _ => p0) (fun _ => hq0) (fun _ => hq1))
                        hc_reward γ hγ0 hγ1 (hc_start s; a)) ε))
      + (exp (- (4 * 4 * 4 * 4 * 4 * INR t * (ε * ε * (u * u * u)))) / 4
         ≤ prob (hist_space (p0 + α) hr0 hr1 t)
             (miss f (opt_q (hc_inh inhA) (hc_trans (fun _ => p0 + α) (fun _ => hr0) (fun _ => hr1))
                        hc_reward γ hγ0 hγ1 (hc_start s; a)) ε)).
  Proof.
    rewrite !hc_opt_q.
    pose proof (Rle_trans _ _ _ hard_rate_le hard_rate_half) as hh.
    assert (hexp : exp (- (4 * 4 * 4 * 4 * 4 * INR t * (ε * ε * (u * u * u)))) / 4
                   ≤ exp (- (4 * INR t * two_point_rate p0 (p0 + α))) / 4).
    { apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos; linarith |].
      apply exp_le.
      pose proof (Rmult_le_compat_l _ _ _
                    (Rmult_le_pos 4 _ ltac:(linarith) (INR_nonneg t)) hard_rate_le) as k.
      assert (e : 4 * INR t * (4 * 4 * 4 * 4 * (ε * ε * (u * u * u)))
                  = 4 * 4 * 4 * 4 * 4 * INR t * (ε * ε * (u * u * u))) by ring_paths.
      rewrite e in k. linarith. }
    destruct (two_point_one_misses p0 (p0 + α) hq0 hq1 hr0 hr1 t hard_p0_pos hard_p0_le
                hard_p1_lt hh f _ _ ε hard_gap) as [l | l].
    - exact (inl (Rle_trans _ _ _ hexp l)).
    - exact (inr (Rle_trans _ _ _ hexp l)).
  Qed.

End HardRate.

(** * 5. Examples *)

Example hard_p_value (γ : R) : hard_p γ = (4 * γ - 1) / (3 * γ) := idpath.

Example hard_alpha_value (γ ε : R)
  : hard_alpha γ ε = 2 * ((1 - γ * hard_p γ) * (1 - γ * hard_p γ)) * ε / (γ * γ) := idpath.
