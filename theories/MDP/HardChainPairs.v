(** The probability bound in the proof of lemma 17 of Azar, Munos and
    Kappen, for draws counted in advance. The class of MDP/HardChain
    with each pair [z = (s, a)] at [p₀] or at [p₀ + α] (the parameters
    of MDP/HardChainParams) is indexed by the models
    [m : S * A -> Bool]. An algorithm draws [t z] transitions from
    each pair's rewarding state, the counts fixed in advance, and
    returns an estimate [f w z] of every pair's optimal Q-value from the
    whole history [w]. If under every model it is within [ε] of
    [Q*(s, a)] at every pair with probability at least [1 - δ], then
    [1 - δ ≤ exp (-Σ_z exp (-1024 t_z ε² u³)/4)], [u = 1 - γ]: each pair
    drawn few times is missed with probability bounded below, and the
    misses are averaged over the models (Probability/PairAverage).

    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, lemma 17 and
    its proof (pp. 23-24), for counts fixed in advance; the paper's
    algorithm may choose its counts as it samples (its footnote 8), and
    its two models are here the [2^|S × A|] models choosing per pair.
    The lemma's statement, a bound on the total count [T] below which
    some model is missed with probability more than [δ'], is not proved
    here; MDP/HardChainBound draws the count from this bound, with
    theorem 3.

    Contents:
    1. Lemma 17 for counts fixed in advance
    2. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Probability Require Import FiniteSpace PairHistory PairAverage.
From Quince.MDP Require Import Pmf QValues HardChain HardChainParams HardChainRate.
Local Open Scope hierarchy_scope.

(** * 1. Lemma 17 for counts fixed in advance *)

Section HardPairs.

  Context (γ ε : R) (hγ1 : γ < 1) (hε : 0 < ε) (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  Context {S Ac : Type} `{Finite S} `{Finite Ac} (inhA : merely Ac) (hγ0 : 0 ≤ γ).

  (** The chain of model [m]: pair [z] stays with [p₀ + α] when [m z],
      else with [p₀]. *)
  Definition hard_model `{lem : ExcludedMiddle} `{ua : Univalence}
      (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
      (m : S * Ac -> Bool) : forall x : hc_state, hc_action x -> Pmf hc_state
    := hc_trans (model_law p0 (p0 + α) m) (model_law_nonneg p0 (p0 + α) hq0 hr0 m)
         (model_law_le p0 (p0 + α) hq1 hr1 m).

  (** Its optimal Q-value at the start of each pair. *)
  Definition hard_target `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H1 : Funext} (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
      (m : S * Ac -> Bool) (z : S * Ac) : R
    := opt_q (hc_inh inhA) (hard_model hq0 hq1 hr0 hr1 m) hc_reward γ hγ0 hγ1 (hc_start (fst z); snd z).

  (** If under every model an estimator of all the draws is within [ε]
      of every pair's optimal Q-value with probability at least [1 - δ],
      then [1 - δ ≤ exp (-Σ_z exp (-1024 t_z ε² u³)/4)]. *)
  Theorem hard_lemma17 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) `{H1 : Funext} (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α)
      (hr1 : p0 + α ≤ 1) (t : S * Ac -> nat) (f : pair_hist t -> S * Ac -> R) (δ : R)
    (hδ : forall m : S * Ac -> Bool,
        1 - δ ≤ prob (pair_space t p0 (p0 + α) hq0 hq1 hr0 hr1 m) (all_hit t f (hard_target hq0 hq1 hr0 hr1 m) ε))
    : 1 - δ ≤ exp (- fsum (fun z => exp (- (4 * 4 * 4 * 4 * 4 * INR (t z) * (ε * ε * (u * u * u))))
                                    / 4)).
  Proof.
    set (c := fun b : Bool => γ / (1 - γ * (if b then p0 + α else p0))).
    assert (ht : forall m, (hard_target hq0 hq1 hr0 hr1) m = fun z => c (m z)).
    { intro m. apply path_forall. intros [s a]. unfold hard_target, hard_model.
      refine (hc_opt_q inhA _ _ _ γ hγ0 hγ1 s a @ _).
      unfold c, model_law. destruct (m (s, a)); reflexivity. }
    pose proof (Rle_trans _ _ _ (hard_rate_le γ ε hγ1 hε hεu hγ) (hard_rate_half γ ε hγ1 hε hεu hγ))
      as hh.
    assert (hδ' : forall m : S * Ac -> Bool,
               1 - δ ≤ prob (pair_space t p0 (p0 + α) hq0 hq1 hr0 hr1 m)
                         (all_hit t f (fun z => c (m z)) ε)).
    { intro m. rewrite <- (ht m). exact (hδ m). }
    refine (Rle_trans _ _ _
              (pair_hit_bound t p0 (p0 + α) hq0 hq1 hr0 hr1
                 (hard_p0_pos γ ε hγ1 hε hεu hγ) (hard_p0_le γ ε hγ1 hε hεu hγ)
                 (hard_p1_lt γ ε hγ1 hε hεu hγ) hh f c ε
                 (hard_gap γ ε hγ1 hε hεu hγ) δ hδ')
              _).
    apply exp_le. apply Ropp_le_contravar. apply fsum_le; intro z.
    apply Rmult_le_compat_r; [apply Rlt_le_incl, Rinv_pos; linarith |].
    apply exp_le.
    pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos 4 _ ltac:(linarith) (INR_nonneg (t z)))
                  (hard_rate_le γ ε hγ1 hε hεu hγ)) as k.
    assert (e : 4 * INR (t z) * (4 * 4 * 4 * 4 * (ε * ε * (u * u * u)))
                = 4 * 4 * 4 * 4 * 4 * INR (t z) * (ε * ε * (u * u * u))) by cring_paths.
    rewrite e in k. linarith.
  Qed.

End HardPairs.

(** * 2. Examples *)

Example hard_target_value `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ε : R) (hγ1 : γ < 1) {S Ac : Type} `{Finite S} `{Finite Ac}
  (inhA : merely Ac) `{Funext} (hq0 : 0 ≤ hard_p γ) (hq1 : hard_p γ ≤ 1)
  (hr0 : 0 ≤ hard_p γ + hard_alpha γ ε) (hr1 : hard_p γ + hard_alpha γ ε ≤ 1) (hγ0 : 0 ≤ γ)
  (m : S * Ac -> Bool) (z : S * Ac)
  : hard_target γ ε hγ1 inhA hγ0 hq0 hq1 hr0 hr1 m z
    = opt_q (hc_inh inhA) (hard_model γ ε hq0 hq1 hr0 hr1 m) hc_reward γ hγ0 hγ1
        (hc_start (fst z); snd z) := idpath.

Example hard_model_value `{lem : ExcludedMiddle} `{ua : Univalence}
    (γ ε : R) {S Ac : Type} (hq0 : 0 ≤ hard_p γ) (hq1 : hard_p γ ≤ 1)
  (hr0 : 0 ≤ hard_p γ + hard_alpha γ ε) (hr1 : hard_p γ + hard_alpha γ ε ≤ 1)
  (m : S * Ac -> Bool)
  : hard_model γ ε hq0 hq1 hr0 hr1 m
    = hc_trans (model_law (hard_p γ) (hard_p γ + hard_alpha γ ε) m)
        (model_law_nonneg _ _ hq0 hr0 m) (model_law_le _ _ hq1 hr1 m) := idpath.
