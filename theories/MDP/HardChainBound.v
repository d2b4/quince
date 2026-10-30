(** Theorem 3 of Azar, Munos and Kappen for draws counted in advance:
    the lower bound on the sample count. On the class of MDP/HardChain
    at the parameters of MDP/HardChainParams, with [N] pairs and [t z]
    draws from pair [z], [T = Σ_z t z] in all, an algorithm whose
    estimates are within [ε] of every pair's optimal Q-value with
    probability at least [1 - δ] under every model, for
    [0 < δ ≤ 1/2], has [T ≥ N ln (N/(16δ)) / (2048 ε² u³)], [u = 1 - γ].
    By MDP/HardChainPairs, [Σ_z exp (-c t_z) ≤ 8δ] for
    [c = 1024 ε² u³], since [exp (-2δ) ≤ 1 - δ]. For any [ξ > 0],
    [exp (-cξ) (1 - t/ξ) ≤ exp (-ct)], so the sum is at least
    [exp (-cξ) (N - T/ξ)]; at [ξ = 2T/N] that is [N exp (-2cT/N)/2].

    Original; nothing copied. Azar, Munos and Kappen (2013), "Minimax
    PAC bounds on the sample complexity of reinforcement learning with a
    generative model", authors' manuscript hal-00831875v1, theorem 3
    and definition 1 (p. 7) and the end of the proof of lemma 17
    (pp. 23-24), for counts fixed in advance. The paper's bound is
    [T = ⌈β³N/(c₁ε²) log (N/(c₂δ))⌉] with [c₁ = 8100], [c₂ = 72] and its
    [N] counting every state-action pair; here [N] counts the pairs at
    the start states, with [c₁ = 2048] and [c₂ = 16], and the paper's
    counting of the pairs drawn at most [ξ] times is replaced by the
    bound [exp (-cξ) (1 - t/ξ) ≤ exp (-ct)].

    Contents:
    1. Few draws on average
    2. Theorem 3 for counts fixed in advance
    3. Examples

    Layer: MDP.
    Dependencies: HardChainPairs, HardChainParams, HardChain; Probability
    FiniteSpace, PairHistory; Analysis Exp, Ln, ProductBounds;
    Combinatorics FiniteTypes, FiniteSum, FiniteSumRing; Reals Axioms,
    Derived, Ring, Order, Inequalities; Numbers Linarith; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln ProductBounds.
From Quince.Probability Require Import FiniteSpace PairHistory.
From Quince.MDP Require Import HardChain HardChainParams HardChainPairs.
Local Open Scope hierarchy_scope.

(** The side conditions of [field_paths] here: a small numeral, where
    [4] may read as [2 * 2] and [16] as a product of [2]s, or positive
    by the context. *)
Local Ltac nonzero := repeat split; apply Rlt_Req_neq';
  first [ assumption | linarith | change (0 < (2 : R)); linarith
        | change (0 < (4 : R)); linarith | change (0 < (2 : R) * 2); linarith
        | repeat apply Rmult_lt_0_compat; change (0 < (2 : R)); linarith ].

(** * 1. Few draws on average *)

(** A count [x ≥ 0] against a threshold [ξ > 0]:
    [exp (-cξ) (1 - x/ξ) ≤ exp (-cx)], for [x ≤ ξ] by monotonicity and
    otherwise because the left side is negative. *)
Lemma exp_count_lower (c ξ x : R) (hc : 0 ≤ c) (hξ : 0 < ξ) (hx : 0 ≤ x)
  : exp (- (c * ξ)) * (1 - x / ξ) ≤ exp (- (c * x)).
Proof.
  pose proof (exp_pos (- (c * ξ))) as e0. pose proof (exp_pos (- (c * x))) as e1.
  assert (q : 1 - x / ξ = (ξ - x) * / ξ) by (field_paths; exact (Rlt_Req_neq' _ hξ)).
  pose proof (Rinv_pos _ hξ) as iξ.
  destruct (Rle_lt_dec x ξ) as [l | l].
  - assert (hq0 : 0 ≤ 1 - x / ξ).
    { rewrite q. apply Rmult_le_pos; linarith. }
    assert (hq1 : 1 - x / ξ ≤ 1).
    { assert (0 ≤ x / ξ) by (exact (Rmult_le_pos _ _ hx (Rlt_le_incl _ _ iξ))). linarith. }
    assert (m : exp (- (c * ξ)) ≤ exp (- (c * x))).
    { apply exp_le. pose proof (Rmult_le_compat_l _ _ _ hc l). linarith. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ e0) hq1). linarith.
  - assert (hq : 1 - x / ξ ≤ 0).
    { rewrite q. pose proof (Rmult_le_compat_r _ (ξ - x) 0 (Rlt_le_incl _ _ iξ)
                               ltac:(linarith)) as k.
      assert (z : 0 * / ξ = 0) by ring_paths. rewrite z in k. exact k. }
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ e0) hq) as k.
    assert (z : exp (- (c * ξ)) * 0 = 0) by ring_paths. rewrite z in k. linarith.
Qed.

(** Summed over the pairs: [Σ_z exp (-c t_z) ≥ exp (-cξ) (N - T/ξ)]. *)
Lemma fsum_exp_count_lower {Z : Type} `{Finite Z} (x : Z -> R) (c ξ : R) (hc : 0 ≤ c)
  (hξ : 0 < ξ) (hx : forall z, 0 ≤ x z)
  : exp (- (c * ξ)) * (INR (fcard Z) - fsum x / ξ) ≤ fsum (fun z => exp (- (c * x z))).
Proof.
  refine (Rle_trans _ (fsum (fun z => exp (- (c * ξ)) * (1 - x z / ξ))) _ _
            (fsum_le _ _ (fun z => exp_count_lower c ξ (x z) hc hξ (hx z)))).
  apply Rle_of_eq.
  assert (e : forall z, exp (- (c * ξ)) * (1 - x z / ξ)
                        = exp (- (c * ξ)) + (- (exp (- (c * ξ)) / ξ)) * x z).
  { intro z. field_paths. exact (Rlt_Req_neq' _ hξ). }
  rewrite (fsum_ext _ _ e), fsum_plus, fsum_const, <- fsum_mult_l, <- INR_of_nat.
  set (s := fsum x). set (a := exp (- (c * ξ))). set (n := INR (fcard Z)). ring_paths.
Qed.

(** * 2. Theorem 3 for counts fixed in advance *)

Section HardBound.

  Context (γ ε : R) (hγ : / 2 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hεu : 4 * 4 * 4 * 4 * (ε * (1 - γ)) ≤ 1).

  Local Notation u := (1 - γ).
  Local Notation p0 := (hard_p γ).
  Local Notation α := (hard_alpha γ ε).

  Context {S Ac : Type} `{Finite S} `{Finite Ac} (inhA : merely Ac) `{Funext}
    (hq0 : 0 ≤ p0) (hq1 : p0 ≤ 1) (hr0 : 0 ≤ p0 + α) (hr1 : p0 + α ≤ 1) (hγ0 : 0 ≤ γ).

  (** An algorithm drawing [t z] times from each of the [N] pairs that is
      within [ε] of every pair's optimal Q-value with probability at
      least [1 - δ] under every model, [0 < δ ≤ 1/2], draws
      [T ≥ N ln (N/(16δ)) / (2048 ε² u³)] times in all. *)
  Theorem hard_theorem3 (t : S * Ac -> nat) (f : pair_hist t -> S * Ac -> R) (δ : R)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ / 2) (hN : 0 < INR (fcard (S * Ac)))
    (hδ : forall m : S * Ac -> Bool,
        1 - δ ≤ prob (pair_space t p0 (p0 + α) hq0 hq1 hr0 hr1 m)
                  (all_hit t f (hard_target γ ε hγ1 inhA hq0 hq1 hr0 hr1 hγ0 m) ε))
    : INR (fcard (S * Ac)) * ln (INR (fcard (S * Ac)) / (4 * 4 * δ))
        / (2 * (4 * 4 * 4 * 4 * 4 * (ε * ε * (u * u * u))))
      ≤ fsum (fun z => INR (t z)).
  Proof.
    set (N := INR (fcard (S * Ac))). set (T := fsum (fun z => INR (t z))).
    set (K := ε * ε * (u * u * u)). set (c := 4 * 4 * 4 * 4 * 4 * K).
    assert (hN' : 0 < N) by exact hN.
    assert (hK : 0 < K).
    { assert (hu : 0 < u) by linarith. unfold K.
      exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hε hε)
               (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hu hu) hu)). }
    assert (hc : 0 < c) by (unfold c; linarith).
    (* The sum of the exponentials is at most [8δ]. *)
    assert (s8 : fsum (fun z => exp (- (c * INR (t z)))) ≤ 4 * 2 * δ).
    { pose proof (hard_lemma17 γ ε hγ hγ1 hε hεu inhA hq0 hq1 hr0 hr1 hγ0 t f δ hδ) as l.
      pose proof (exp_neg_two_le δ (Rlt_le_incl _ _ hδ0) hδ1) as b.
      assert (l' : exp (- (2 * δ))
                   ≤ exp (- fsum (fun z => exp (- (4 * 4 * 4 * 4 * 4 * INR (t z) * K)) / 4))).
      { unfold K. linarith. }
      pose proof (exp_le_inv _ _ l') as k.
      rewrite <- fsum_mult_r in k.
      assert (e : fsum (fun z => exp (- (4 * 4 * 4 * 4 * 4 * INR (t z) * K)))
                  = fsum (fun z => exp (- (c * INR (t z))))).
      { apply fsum_ext; intro z. apply ap. unfold c. ring_paths. }
      rewrite e in k. linarith. }
    assert (hT : 0 ≤ T) by (apply fsum_nonneg; intro z; exact (INR_nonneg (t z))).
    destruct (Rle_lt_dec T 0) as [l | l].
    - (* No draws: every exponential is [1], so [N ≤ 8δ] and the logarithm is negative. *)
      assert (T0 : T = 0) by linarith.
      assert (tz : forall z, INR (t z) = 0).
      { intro z. exact (fsum_nonneg_zero (fun z => INR (t z)) (fun z => INR_nonneg (t z)) T0 z). }
      assert (e : fsum (fun z => exp (- (c * INR (t z)))) = N).
      { refine (fsum_ext _ (fun _ : S * Ac => (1 : R)) _ @ _).
        - intro z. rewrite (tz z). refine (_ @ exp_0). apply ap. ring_paths.
        - rewrite fsum_const, <- INR_of_nat. unfold N. ring_paths. }
      rewrite e in s8.
      assert (ln0 : ln (N / (4 * 4 * δ)) ≤ 0).
      { apply exp_le_inv. rewrite exp_0, exp_ln.
        - apply (Rmult_le_reg_r _ _ (4 * 4 * δ)); [linarith |].
          assert (w : N / (4 * 4 * δ) * (4 * 4 * δ) = N).
          { field_paths; nonzero. }
          rewrite w. linarith.
        - apply Rdiv_pos; linarith. }
      rewrite T0.
      assert (k : N * ln (N / (4 * 4 * δ)) ≤ 0).
      { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN) ln0) as k.
        assert (z : N * 0 = 0) by ring_paths. rewrite z in k. exact k. }
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos (2 * c) ltac:(linarith))) k)
        as k'.
      assert (z : 0 * / (2 * c) = 0) by ring_paths. rewrite z in k'. exact k'.
    - (* At [ξ = 2T/N]: [N exp (-cξ)/2 ≤ 8δ], so [ln (N/(16δ)) ≤ cξ]. *)
      set (ξ := 2 * T / N).
      assert (hξ : 0 < ξ) by (apply Rdiv_pos; linarith).
      pose proof (fsum_exp_count_lower (fun z => INR (t z)) c ξ (Rlt_le_incl _ _ hc) hξ
                    (fun z => INR_nonneg (t z))) as lo.
      change (fsum (fun z => INR (t z))) with T in lo.
      assert (eT : T / ξ = N / 2).
      { unfold ξ. field_paths; nonzero. }
      rewrite eT in lo.
      set (a := exp (- (c * ξ))) in *. set (E := exp (c * ξ)).
      assert (aE : a * E = 1).
      { unfold a, E. rewrite <- exp_plus. refine (_ @ exp_0). apply ap. ring_paths. }
      assert (hE : 0 < E) by exact (exp_pos _).
      assert (h : a * (N / 2) ≤ 4 * 2 * δ).
      { assert (w : N - N / 2 = N / 2) by (field_paths; nonzero). rewrite w in lo. linarith. }
      assert (L : ln (N / (4 * 4 * δ)) ≤ c * ξ).
      { apply exp_le_inv. rewrite exp_ln; [| apply Rdiv_pos; linarith].
        assert (w1 : N / (4 * 4 * δ) = (a * (N / 2)) * (E * / (4 * 2 * δ))).
        { transitivity ((a * E) * (N / (4 * 4 * δ))).
          - rewrite aE. ring_paths.
          - field_paths; nonzero. }
        assert (w2 : (4 * 2 * δ) * (E * / (4 * 2 * δ)) = E).
        { field_paths; nonzero. }
        change (N / (4 * 4 * δ) ≤ E). rewrite w1.
        refine (Rle_trans _ _ _ _ (Rle_of_eq _ _ w2)).
        apply Rmult_le_compat_r; [| exact h].
        apply Rmult_le_pos; [linarith |]. apply Rlt_le_incl, Rinv_pos. linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hN) L) as k.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos (2 * c) ltac:(linarith))) k)
        as k'.
      assert (w : N * (c * ξ) * / (2 * c) = T).
      { unfold ξ. field_paths; nonzero. }
      rewrite w in k'. exact k'.
  Qed.

End HardBound.

(** * 3. Examples *)

(** With no draws the bound reads [exp (-cξ) ≤ exp 0]. *)
Example exp_count_lower_none (c ξ : R) (hc : 0 ≤ c) (hξ : 0 < ξ)
  : exp (- (c * ξ)) * (1 - 0 / ξ) ≤ exp (- (c * 0)).
Proof. apply exp_count_lower; [exact hc | exact hξ | linarith]. Qed.
