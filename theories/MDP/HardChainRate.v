(** Lemma 16 of Azar, Munos and Kappen at its parameters. At
    MDP/HardChainParams' [p₀ = (4γ - 1)/(3γ)] and
    [α = 2(1 - γp₀)²ε/γ²], for [1/2 ≤ γ < 1], [u = 1 - γ] and [0 < ε]
    with [256 εu ≤ 1], the rate of Probability/TwoPointBound is at most
    [256 ε² u³ ≤ 1/2]. So for any estimator of the [t] draws from a
    rewarding state, under one of the two chains of MDP/HardChain it
    misses the optimal Q-value of the pair by more than [ε] with
    probability at least [exp (-1024 t ε² u³)/4], [u³ = 1/β³].
    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, lemma 16
    and its consequence at [p = (4γ - 1)/(3γ)] (pp. 21-23), with
    constants of this file's own: the paper's are
    [c₁ = 8100], [c'₂ = 6] and [γ ≥ 0.4]. The parameters and the gap
    between the two values moved to MDP/HardChainParams on 2026-10-29
    (fix of S15-12), statements unchanged.
    Contents:
    1. The rate
    2. Lemma 16 for the class
    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)


From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Probability Require Import FiniteSpace BernoulliHistory TwoPointBound.
From Quince.MDP Require Import QValues HardChain HardChainParams.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** The side conditions of [cfield_paths] here: each denominator is a
    small numeral or positive by a hypothesis in context. *)
Local Ltac nonzero := repeat split; apply Rlt_neq;
  first [ assumption | change (0 < (1 : R)); linarith | change (0 < (2 : R)); linarith
        | change (0 < (3 : R)); linarith
        | change (0 < (4 : R)); linarith | change (0 < (2 : R) * 2); linarith ].


Section HardRate.

  Context (γ ε : R) (hγ : / 2 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  (** * 1. The rate *)

  Theorem hard_rate_le : two_point_rate p0 (p0 + α) ≤ 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)).
  Proof.
    pose proof (hard_u_pos γ ε hγ hγ1 hε hεu) as hu.
    pose proof (hard_alpha_pos γ ε hγ hγ1 hε hεu) as a.
    pose proof (hard_p0_pos γ ε hγ hγ1 hε hεu) as hp0.
    assert (hiu : 2 ≤ / u).
    { assert (e : 2 = / / 2) by (cfield_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [exact hu | exact (hard_u_le γ ε hγ hγ1 hε hεu)]. }
    assert (i0 : / p0 ≤ 3 / 2).
    { assert (e : 3 / 2 = / (2 / 3)) by
        (cfield_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [| exact (hard_p_ge γ ε hγ hγ1 hε hεu)].
      apply Rmult_lt_0_compat; [linarith | apply Rinv_pos; linarith]. }
    assert (i1 : / (1 - (p0 + α)) ≤ 4 * / u).
    { assert (e : 4 * / u = / (u / 4)) by
        (cfield_paths; nonzero).
      rewrite e. apply Rinv_le_contravar; [| exact (hard_p1_gap γ ε hγ hγ1 hε hεu)].
      apply Rmult_lt_0_compat; [exact hu | apply Rinv_pos; linarith]. }
    set (S := / p0 + / (1 - (p0 + α))).
    assert (hS : S ≤ (4 + 1) * / u) by (unfold S; linarith).
    assert (hS0 : 0 ≤ S).
    { unfold S. pose proof (Rinv_pos _ hp0). pose proof (hard_p1_lt γ ε hγ hγ1 hε hεu).
      pose proof (Rinv_pos _ (ltac:(linarith) : 0 < 1 - (p0 + α))).
      linarith. }
    set (X := (4 * 4 + 2) * (u * u * ε)).
    assert (hX : α * α ≤ X * X).
    { pose proof (hard_alpha_le γ ε hγ hγ1 hε hεu) as l.
      exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ a) l)
               (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ a) l) l)). }
    assert (k : α * α * S ≤ X * X * ((4 + 1) * / u)).
    { exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hS0 hX)
               (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rle_0_sqr α) hX) hS)). }
    assert (e : two_point_rate p0 (p0 + α) = α * α * S / 8) by (unfold two_point_rate, S; cring_paths).
    assert (eX : X * X * ((4 + 1) * / u)
                 = (4 * 4 + 2) * (4 * 4 + 2) * (4 + 1) * (ε * ε * (u * u * u))).
    { unfold X. cfield_paths. nonzero. }
    rewrite eX in k. rewrite e.
    pose proof (Rmult_le_pos _ _ (Rle_0_sqr ε)
                  (Rmult_le_pos _ _ (Rle_0_sqr u) (Rlt_le_incl _ _ hu))) as hm.
    revert k hm. generalize (α * α * S). generalize (ε * ε * (u * u * u)). intros m y k hm.
    linarith.
  Qed.

  Lemma hard_rate_half : 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)) ≤ / 2.
  Proof.
    pose proof (hard_u_pos γ ε hγ hγ1 hε hεu) as hu. pose proof (hard_u_le γ ε hγ hγ1 hε hεu).
    assert (y0 : 0 ≤ ε * u) by (pose proof (Rmult_lt_0_compat _ _ hε hu); linarith).
    assert (y1 : ε * u ≤ 1) by linarith.
    assert (k1 : 4 * 4 * 4 * 4 * (ε * u) * (ε * u * u) ≤ 1 * (ε * u * u)).
    { apply Rmult_le_compat_r; [exact (Rmult_le_pos _ _ y0 (Rlt_le_incl _ _ hu)) | exact hεu]. }
    assert (k2 : ε * u * u ≤ 1 * u) by (apply Rmult_le_compat_r; [linarith | exact y1]).
    assert (e : 4 * 4 * 4 * 4 * (ε * ε * (u * u * u)) = 4 * 4 * 4 * 4 * (ε * u) * (ε * u * u))
      by cring_paths.
    rewrite e. linarith.
  Qed.

  (** * 2. Lemma 16 for the class *)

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
                  = 4 * 4 * 4 * 4 * 4 * INR t * (ε * ε * (u * u * u))) by cring_paths.
      rewrite e in k. linarith. }
    destruct (two_point_one_misses p0 (p0 + α) hq0 hq1 hr0 hr1 t
                (hard_p0_pos γ ε hγ hγ1 hε hεu) (hard_p0_le γ ε hγ hγ1 hε hεu)
                (hard_p1_lt γ ε hγ hγ1 hε hεu) hh f _ _ ε (hard_gap γ ε hγ hγ1 hε hεu)) as [l | l].
    - exact (inl (Rle_trans _ _ _ hexp l)).
    - exact (inr (Rle_trans _ _ _ hexp l)).
  Qed.

End HardRate.

End Classical.
