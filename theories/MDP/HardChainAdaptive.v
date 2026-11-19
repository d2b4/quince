(** Lemma 16 and a theorem 3 of Azar, Munos and Kappen for algorithms
    that choose the pair they sample from the samples so far. On the
    class of MDP/HardChain at the parameters of MDP/HardChainParams, an
    algorithm [sel] (Probability/AdaptiveHistory) draws [T] transitions
    in all, each from the rewarding state of the pair it names after
    the draws before, and returns an estimate [f w z] of every pair's
    optimal Q-value from its record [w]. Against the model [m₀] with
    every pair at [p₀] and the model [m_z] that moves pair [z] alone to
    [p₀ + α], the record's chi-square cost counts only the draws from
    [z], at [χ = χ²(p₀, p₀ + α) ≤ 2048 ε² u³], [u = 1 - γ]; so
    (Probability/AdaptiveTwoPoint) the estimate at [z] misses by more
    than [ε] under [m₀] or [m_z] with probabilities summing to at least
    [exp (-2048 ε² u³ E₀[T_z]) / 2], [E₀[T_z]] the expected number of
    draws from [z] under [m₀]. These expectations add up to [T], so by
    Jensen's inequality an algorithm that misses each pair with
    probability at most [δ] under every model has
    [T ≥ N ln (1/(4δ)) / (2048 ε² u³)], [N] the number of pairs.

    This is theorem 3's bound with [ln (1/(4δ))] in place of
    [ln (N/(16δ))]: the algorithm here may adapt. The paper's proof
    (p. 23) reduces to algorithms whose estimate at each pair reads
    that pair's draws only, the count [T_z] random (its footnote 8, an
    informal remark), and its [ln N] factor rests on the events at
    different pairs being independent given the counts, which an
    adaptive algorithm's draws do not give. The
    hypothesis asks less than the paper's: a bound on each pair's miss,
    which correctness at every pair at once implies.

    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, theorem 3
    and footnote 6 (p. 7), lemma 16 and footnote 8 (pp. 21-23).

    Contents:
    1. The two models and their cost
    2. Lemma 16 with expected counts
    3. Theorem 3 without the [ln N] factor
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln.
From Quince.Probability Require Import FiniteSpace BernoulliHistory TwoPointBound PairHistory
  AdaptiveHistory MassTwoPoint AdaptiveTwoPoint.
From Quince.MDP Require Import HardChain HardChainParams HardChainRate
  HardChainPairs.
Local Open Scope hierarchy_scope.

(** The side conditions of [cfield_paths] here: positive by the context,
    or a product of [2]s. *)
Local Ltac nonzero := repeat split; apply Rlt_neq;
  first [ assumption | linarith | repeat apply Rmult_lt_0_compat; exact Rlt_0_2 ].

(** * 1. The two models and their cost *)

(** The model with every pair at [p₀], and the one moving [z] alone. *)
Definition all_low {Z : Type} : Z -> Bool := fun _ => false.

Definition only_high {Z : Type} `{DecidablePaths Z} (z : Z) : Z -> Bool
  := fun z' => if dec (z' = z) then true else false.

(** The chi-square cost of [m₀] against [m_z] counts the draws from [z]. *)
Lemma chi_cost_only_high `{lem : ExcludedMiddle} `{ua : Univalence}
    {Z : Type} `{DecidablePaths Z} (p0 p1 : R) (sel : sampler Z) (z : Z)
  (t : nat) (w : hist t)
  : chi_cost (model_law p0 p1 all_low) (model_law p0 p1 (only_high z)) sel t w
    = chi2 p0 p1 * visits sel z t w.
Proof.
  induction t as [| t IH]; cbn.
  - cring_paths.
  - rewrite IH. unfold model_law, all_low, only_high.
    destruct (dec (sel t (fst w) = z)); [cring_paths |]. rewrite chi2_same. cring_paths.
Qed.

Section HardAdaptive.

  Context (γ ε : R) (hγ1 : γ < 1) (hε : 0 < ε) (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  Context {S Ac : Type} `{Finite S} `{Finite Ac} (inhA : merely Ac) (hγ0 : 0 ≤ γ).

  Local Notation law m := (model_law p0 (p0 + α) m).
  Local Notation space hq0 hq1 hr0 hr1 sel T m
    := (adapt_space (law m) (model_law_nonneg p0 (p0 + α) hq0 hr0 m)
          (model_law_le p0 (p0 + α) hq1 hr1 m) sel T).
  Local Notation target hq0 hq1 hr0 hr1 := (hard_target γ ε hγ1 inhA hγ0 hq0 hq1 hr0 hr1).

  Lemma hard_law_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
      (m : S * Ac -> Bool) (z : S * Ac) : 0 < law m z.
  Proof.
    pose proof (hard_p0_pos γ ε hγ1 hε hεu hγ). pose proof (hard_p0_le γ ε hγ1 hε hεu hγ).
    unfold model_law. destruct (m z); linarith.
  Qed.

  Lemma hard_law_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
      (m : S * Ac -> Bool) (z : S * Ac) : law m z < 1.
  Proof.
    pose proof (hard_p1_lt γ ε hγ1 hε hεu hγ). pose proof (hard_p0_le γ ε hγ1 hε hεu hγ).
    unfold model_law. destruct (m z); linarith.
  Qed.

  (** [χ²(p₀, p₀ + α) ≤ 8 h ≤ 2048 ε² u³], [h] the two-point rate. *)
  Lemma hard_chi2_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
    : chi2 p0 (p0 + α) ≤ 2 * (4 * 4 * 4 * 4 * 4 * (ε * ε * (u * u * u))).
  Proof.
    pose proof (hard_p0_pos γ ε hγ1 hε hεu hγ) as a0.
    pose proof (hard_p0_le γ ε hγ1 hε hεu hγ) as a1.
    pose proof (hard_p1_lt γ ε hγ1 hε hεu hγ) as a2.
    pose proof (hard_rate_le γ ε hγ1 hε hεu hγ) as r.
    assert (hd : 0 < 1 - (p0 + α)) by linarith.
    assert (e : chi2 p0 (p0 + α) = (p0 + α - p0) * (p0 + α - p0) * (/ (p0 + α) + / (1 - (p0 + α)))).
    { unfold chi2. cfield_paths; nonzero. }
    assert (k : (p0 + α - p0) * (p0 + α - p0) * (/ (p0 + α) + / (1 - (p0 + α)))
                ≤ 8 * two_point_rate p0 (p0 + α)).
    { unfold two_point_rate.
      assert (e8 : 8 * ((p0 + α - p0) * (p0 + α - p0) * (/ p0 + / (1 - (p0 + α))) / 8)
                   = (p0 + α - p0) * (p0 + α - p0) * (/ p0 + / (1 - (p0 + α)))).
      { cfield_paths; nonzero. }
      rewrite e8. apply Rmult_le_compat_l; [exact (Rle_0_sqr _) |].
      pose proof (Rinv_le_contravar _ _ a0 a1). linarith. }
    rewrite e. linarith.
  Qed.

  (** The optimal Q-value of [m] at the start of [z], by [m z]. *)
  Lemma hard_target_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H1 : Funext} (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1)
      (m : S * Ac -> Bool) (z : S * Ac)
    : (target hq0 hq1 hr0 hr1) m z = γ / (1 - γ * (if m z then p0 + α else p0)).
  Proof.
    destruct z as [s a]. unfold hard_target, hard_model.
    refine (hc_opt_q inhA _ _ _ γ hγ0 hγ1 s a @ _).
    unfold model_law. destruct (m (s, a)); reflexivity.
  Qed.

  (** * 2. Lemma 16 with expected counts *)

  (** The estimate at [z] misses under [m₀] or [m_z], with the two
      probabilities summing to at least
      [exp (-2048 ε² u³ E₀[T_z]) / 2]. *)
  Theorem hard_adaptive_lemma16 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) `{H1 : Funext} (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α)
      (hr1 : p0 + α ≤ 1) (sel : sampler (S * Ac)) (T : nat)
    (f : hist T -> S * Ac -> R) (z : S * Ac)
    : exp (- (2 * (4 * 4 * 4 * 4 * 4 * (ε * ε * (u * u * u))) * mean_visits (law all_low) sel z T))
      ≤ 2 * (prob (space hq0 hq1 hr0 hr1 sel T all_low) (miss (fun w => f w z) ((target hq0 hq1 hr0 hr1) all_low z) ε)
             + prob (space hq0 hq1 hr0 hr1 sel T (only_high z)) (miss (fun w => f w z) ((target hq0 hq1 hr0 hr1) (only_high z) z) ε)).
  Proof.
    pose proof (adapt_two_point_estimate (law all_low) (law (only_high z))
                  (hard_law_pos hγ hq0 hq1 hr0 hr1 all_low) (hard_law_lt hγ hq0 hq1 hr0 hr1 all_low)
                  (hard_law_pos hγ hq0 hq1 hr0 hr1 (only_high z)) (hard_law_lt hγ hq0 hq1 hr0 hr1 (only_high z)) sel T
                  (fun w => f w z) _ _ ε (hard_gap γ ε hγ1 hε hεu hγ)) as k.
    rewrite (hard_target_eq hq0 hq1 hr0 hr1 all_low z), (hard_target_eq hq0 hq1 hr0 hr1 (only_high z) z).
    assert (eh : only_high z z = true).
    { unfold only_high. destruct (dec (z = z)) as [_ | n]; [reflexivity | destruct (n idpath)]. }
    rewrite eh. unfold all_low.
    assert (ec : fsum (fun w => adapt_mass (law all_low) sel T w
                                * chi_cost (law all_low) (law (only_high z)) sel T w)
                 = chi2 p0 (p0 + α) * mean_visits (law all_low) sel z T).
    { unfold mean_visits. rewrite fsum_mult_l. apply fsum_ext; intro w.
      rewrite chi_cost_only_high. cring_paths. }
    rewrite ec in k.
    refine (Rle_trans _ _ _ _ k). apply exp_le, Ropp_le_contravar.
    apply Rmult_le_compat_r; [| exact (hard_chi2_le hγ hq0 hq1 hr0 hr1)].
    exact (mean_visits_nonneg sel _ (model_law_nonneg _ _ hq0 hr0 all_low)
             (model_law_le _ _ hq1 hr1 all_low) z T).
  Qed.

  (** * 3. Theorem 3 without the [ln N] factor *)

  (** An algorithm that misses each pair by more than [ε] with
      probability at most [δ] under every model draws
      [T ≥ N ln (1/(4δ)) / (2048 ε² u³)] times in all. *)
  Theorem hard_adaptive_theorem3 `{lem : ExcludedMiddle} `{ua : Univalence}
      (hγ : / 2 ≤ γ) `{H1 : Funext} (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α)
      (hr1 : p0 + α ≤ 1) (sel : sampler (S * Ac)) (T : nat)
    (f : hist T -> S * Ac -> R) (δ : R) (hδ0 : 0 < δ) (hN : 0 < INR (fcard (S * Ac)))
    (hδ : forall (m : S * Ac -> Bool) (z : S * Ac),
        prob (space hq0 hq1 hr0 hr1 sel T m) (miss (fun w => f w z) ((target hq0 hq1 hr0 hr1) m z) ε) ≤ δ)
    : INR (fcard (S * Ac)) * ln (/ (4 * δ))
        / (2 * (4 * 4 * 4 * 4 * 4 * (ε * ε * (u * u * u))))
      ≤ INR T.
  Proof.
    set (N := INR (fcard (S * Ac))).
    set (K := ε * ε * (u * u * u)). set (c := 2 * (4 * 4 * 4 * 4 * 4 * K)).
    assert (hN' : 0 < N) by exact hN.
    assert (hK : 0 < K).
    { assert (hu : 0 < u) by linarith. unfold K.
      exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hε hε)
               (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hu hu) hu)). }
    assert (hc : 0 < c) by (unfold c; linarith).
    set (E := fun z => mean_visits (law all_low) sel z T).
    (* Each pair: [exp (-c E₀[T_z]) ≤ 4δ]. *)
    assert (each : forall z, exp (- (c * E z)) ≤ 4 * δ).
    { intro z. pose proof (hard_adaptive_lemma16 hγ hq0 hq1 hr0 hr1 sel T f z) as l.
      pose proof (hδ all_low z). pose proof (hδ (only_high z) z).
      unfold E, c, K. linarith. }
    (* Jensen's inequality at the uniform weights. *)
    assert (hw : fsum (fun _ : S * Ac => / N) = 1).
    { rewrite fsum_const, <- INR_of_nat. change (N / N = 1). cfield_paths. nonzero. }
    pose proof (exp_mean_le (fun _ : S * Ac => / N) (fun z => - (c * E z))
                  (fun _ => Rlt_le_incl _ _ (Rinv_pos _ hN')) hw) as j.
    assert (e1 : fsum (fun z => / N * - (c * E z)) = - (c * INR T / N)).
    { assert (e : fsum (fun z => / N * - (c * E z)) = fsum (fun z => - (c * / N) * E z))
        by (apply fsum_ext; intro z; cring_paths).
      rewrite e, <- fsum_mult_l.
      assert (eT : fsum E = INR T)
        by exact (mean_visits_sum sel (law all_low) T).
      rewrite eT. cring_paths. }
    assert (e2 : fsum (fun z => / N * exp (- (c * E z))) ≤ 4 * δ).
    { refine (Rle_trans _ _ _
                (fsum_le _ (fun _ => / N * (4 * δ))
                   (fun z => Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hN')) (each z)))
                _).
      rewrite <- fsum_mult_r, hw. apply Rle_of_eq. cring_paths. }
    rewrite e1 in j.
    assert (L : ln (/ (4 * δ)) ≤ c * INR T / N).
    { rewrite ln_Rinv by linarith.
      assert (k : - (c * INR T / N) ≤ ln (4 * δ)).
      { apply exp_le_inv. rewrite exp_ln by linarith. linarith. }
      linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN') L) as k.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos c hc)) k) as k'.
    assert (w : N * (c * INR T / N) * / c = INR T) by (cfield_paths; nonzero).
    rewrite w in k'. exact k'.
  Qed.

End HardAdaptive.

(** * 4. Examples *)

Example all_low_value {Z : Type} (z : Z) : all_low z = false := idpath.

Example only_high_value {Z : Type} `{DecidablePaths Z} (z z' : Z)
  : only_high z z' = (if dec (z' = z) then true else false) := idpath.

(** On the pairs of [Bool], the model moving [true] leaves [false] low. *)
Example only_high_other : only_high true false = false := idpath.
