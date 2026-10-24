(** The arithmetic of theorem 1's bound for the optimal value. With
    [β = 1/(1 - γ)], [B = ρβ], [q = √(L/N)] and the radii
    [τ₁ = B²√(L/(2N))], [τ = B√(2L/N)] and [η = B²√(L/N)], the bound of
    [MDP/OptimalSampleComplexity] is at most [10 ρ β^{3/2} q] once
    [β³L ≤ N]: with [k = β^{3/2} q ≤ 1], its four terms are at most
    [2ρβ^{3/2}q], [4ρβ^{3/2}q], [2ρk²] and [(4/3)ρk²].

    Original, following Azar, Munos and Kappen, "Minimax PAC bounds on
    the sample complexity of reinforcement learning with a generative
    model", Machine Learning 91(3), 2013, read in the authors'
    manuscript hal-00831875v1: lemma 8 (p. 14, rendered), whose [ε']
    has the leading term [√(4β³ log(4N/δ)/n)]. Differences: the paper
    keeps two lower-order terms for every [n]; here the condition
    [β³L ≤ N] absorbs them, with the constant [10] for the paper's [2].

    Contents:
    1. The arithmetic of the bound

    Layer: MDP.
    Dependencies: Analysis Sqrt; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Archimedean; Hierarchy
    Operations, Notations, Orders; HoTT Basics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
Local Open Scope hierarchy_scope.

(** * 1. The arithmetic of the bound *)

(** A comparison of nonnegative numbers through their squares. *)
Lemma le_of_sqr_le (x y : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y.
Proof.
  rewrite <- (sqrt_square x hx), <- (sqrt_square y hy).
  exact (sqrt_le_mono _ _ (Rle_0_sqr x) h).
Qed.

Section Arithmetic.

  Context (γ ρ L N : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : 0 < ρ) (hL : 0 ≤ L) (hN : 0 < N).

  Local Notation β := (/ (1 - γ)).
  Local Notation B := (ρ * / (1 - γ)).

  (** [MDP/OptimalSampleComplexity]'s bound with [τ₁ = B²√(L/(2N))],
      [τ = B√(2L/N)] and [η = B²√(L/N)]. With [q = √(L/N)] and
      [k = β^{3/2} q ≤ 1], its four terms are at most [2ρβ^{3/2}q],
      [4ρβ^{3/2}q], [2ρk²] and [(4/3)ρk²]. *)
  Theorem budget_bound_le (hβ : β * β * β * L ≤ N)
    : sqrt (2 * L / N) * (sqrt ((1 + γ) * / (1 - γ)) * B
                          + (sqrt (B * B * sqrt (L / (2 * N)) + 2 * B * (B * sqrt (2 * L / N))
                                   + B * B * sqrt (L / N))
                             + γ * (B * sqrt (2 * L / N) * / (1 - γ))) * / (1 - γ))
      + 4 * B * L / (3 * N) * / (1 - γ)
      ≤ 10 * ρ * (β * sqrt β) * sqrt (L / N).
  Proof.
    assert (h1γ : 0 < 1 - γ) by (change (0 < 1 - γ); linarith).
    assert (eβ : β * (1 - γ) = 1) by (field_paths; exact (Rlt_Req_neq' _ h1γ)).
    assert (hβ1 : 1 ≤ β).
    { pose proof (Rmult_le_compat_l β (1 - γ) 1 (Rlt_le_incl _ _ (Rinv_pos _ h1γ))
                    ltac:(linarith)). rewrite eβ in X. linarith. }
    set (sb := sqrt β).
    assert (esb : sb * sb = β) by (apply sqrt_sqrt; linarith).
    assert (hsb1 : 1 ≤ sb).
    { rewrite <- sqrt_1. exact (sqrt_le_mono _ _ (Rlt_le_incl _ _ Rlt_0_1) hβ1). }
    assert (eLN : L / N * N = L) by (field_paths; exact (Rlt_Req_neq' _ hN)).
    assert (hLN : 0 ≤ L / N) by exact (Rmult_le_pos _ _ hL (Rlt_le_incl _ _ (Rinv_pos _ hN))).
    set (q := sqrt (L / N)).
    assert (eq : q * q = L / N) by exact (sqrt_sqrt _ hLN).
    assert (hq : 0 ≤ q) by exact (sqrt_pos _).
    set (s2 := sqrt 2).
    assert (es2 : s2 * s2 = 2) by exact (sqrt_sqrt _ (Rlt_le_incl _ _ Rlt_0_2)).
    assert (hs2 : 0 ≤ s2) by exact (sqrt_pos _).
    assert (hs22 : s2 ≤ 2).
    { apply le_of_sqr_le; [exact hs2 | linarith |]. rewrite es2. linarith. }
    (** [k = β^{3/2} q] is at most [1]. *)
    set (k := β * sb * q).
    assert (hk0 : 0 ≤ k) by (unfold k; repeat apply Rmult_le_pos; linarith).
    assert (ek : k * k = β * β * β * (L / N)).
    { unfold k. rewrite <- eq, <- esb. ring_paths. }
    assert (hk : k ≤ 1).
    { apply le_of_sqr_le; [exact hk0 | linarith |]. rewrite ek.
      pose proof (Rmult_le_compat_r (/ N) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hN)) hβ) as h.
      rewrite (ltac:(field_paths; exact (Rlt_Req_neq' _ hN)) : N * / N = 1) in h.
      rewrite (ltac:(ring_paths) : β * β * β * (L / N) = β * β * β * L * / N). linarith. }
    assert (hbq : β * q ≤ 1).
    { pose proof (Rmult_le_compat_l (β * q) 1 sb ltac:(apply Rmult_le_pos; linarith) hsb1).
      rewrite (ltac:(unfold k; ring_paths) : β * q * sb = k) in X. linarith. }
    (** The radii. *)
    assert (e2 : sqrt (2 * L / N) = s2 * q).
    { rewrite (ltac:(ring_paths) : 2 * L / N = 2 * (L / N)).
      exact (sqrt_mult_nonneg _ _ (Rlt_le_incl _ _ Rlt_0_2) hLN). }
    assert (h12 : sqrt (L / (2 * N)) ≤ q).
    { apply sqrt_le_mono.
      - apply Rmult_le_pos; [linarith |]. apply Rlt_le_incl, Rinv_pos.
        exact (Rmult_lt_0_compat _ _ Rlt_0_2 hN).
      - rewrite (ltac:(field_paths; split; apply Rlt_Req_neq'; [exact hN | exact Rlt_0_2])
                  : L / (2 * N) = / 2 * (L / N)).
        assert (hh : / 2 ≤ 1).
        { pose proof (Rhalf_lt_self 1 Rlt_0_1) as hh.
          rewrite (ltac:(ring_paths) : 1 / 2 = / 2) in hh. linarith. }
        pose proof (Rmult_le_compat_r (L / N) (/ 2) 1 hLN hh). linarith. }
    rewrite e2.
    assert (hB : 0 ≤ B) by (apply Rmult_le_pos; linarith).
    (** The first term. *)
    assert (t1 : s2 * q * (sqrt ((1 + γ) * / (1 - γ)) * B) ≤ 2 * ρ * (β * sb) * q).
    { assert (hs : sqrt ((1 + γ) * / (1 - γ)) ≤ s2 * sb).
      { unfold s2, sb.
        rewrite <- (sqrt_mult_nonneg 2 β (Rlt_le_incl _ _ Rlt_0_2) ltac:(linarith)).
        apply sqrt_le_mono.
        - apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ h1γ))].
        - apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ h1γ)) | linarith]. }
      pose proof (Rmult_le_compat_l (s2 * q * B) _ _
                    ltac:(repeat apply Rmult_le_pos; linarith) hs) as h.
      rewrite (ltac:(ring_paths) : s2 * q * B * (s2 * sb) = (s2 * s2) * ρ * (β * sb) * q),
        es2 in h.
      rewrite (ltac:(ring_paths) : s2 * q * (sqrt ((1 + γ) * / (1 - γ)) * B)
                                   = s2 * q * B * sqrt ((1 + γ) * / (1 - γ))).
      exact h. }
    (** The second term. *)
    set (e1 := B * B * sqrt (L / (2 * N)) + 2 * B * (B * (s2 * q)) + B * B * q).
    assert (he1 : e1 ≤ B * B * (6 * q)).
    { unfold e1.
      pose proof (Rmult_le_compat_l (B * B) _ _ (Rle_0_sqr B) h12).
      pose proof (Rmult_le_compat_l (2 * B * B * q) _ _
                    ltac:(repeat apply Rmult_le_pos; linarith) hs22).
      rewrite (ltac:(ring_paths) : 2 * B * (B * (s2 * q)) = 2 * B * B * q * s2).
      rewrite (ltac:(ring_paths) : B * B * (6 * q) = B * B * q + 2 * B * B * q * 2 + B * B * q).
      linarith. }
    assert (hse1 : sqrt e1 ≤ B * sqrt (6 * q)).
    { assert (eB : sqrt (B * B * (6 * q)) = B * sqrt (6 * q)).
      { rewrite (sqrt_mult_nonneg (B * B) (6 * q) (Rle_0_sqr B) ltac:(linarith)).
        rewrite (sqrt_square B hB). reflexivity. }
      rewrite <- eB. apply sqrt_le_mono; [| exact he1].
      unfold e1. pose proof (Rmult_le_pos _ _ (Rle_0_sqr B) (sqrt_pos (L / (2 * N)))).
      pose proof (Rmult_le_pos _ _ (Rle_0_sqr B) hq).
      pose proof (Rmult_le_pos (2 * B * B) _ ltac:(repeat apply Rmult_le_pos; linarith)
                    (Rmult_le_pos _ _ hs2 hq)).
      rewrite (ltac:(ring_paths) : 2 * B * (B * (s2 * q)) = 2 * B * B * (s2 * q)). linarith. }
    assert (hw : s2 * sqrt (6 * q) * β ≤ 4 * sb).
    { assert (h6 : 0 ≤ sqrt (6 * q)) by exact (sqrt_pos _).
      apply le_of_sqr_le; [repeat apply Rmult_le_pos; linarith | linarith |].
      rewrite (ltac:(ring_paths) : s2 * sqrt (6 * q) * β * (s2 * sqrt (6 * q) * β)
                                   = (s2 * s2) * (sqrt (6 * q) * sqrt (6 * q)) * β * β).
      rewrite es2, (sqrt_sqrt (6 * q) ltac:(linarith)).
      rewrite (ltac:(ring_paths) : 4 * sb * (4 * sb) = 16 * (sb * sb)), esb.
      pose proof (Rmult_le_compat_l (12 * β) _ _ ltac:(linarith) hbq).
      rewrite (ltac:(ring_paths) : 2 * (6 * q) * β * β = 12 * β * (β * q)). linarith. }
    assert (t2 : s2 * q * (sqrt e1 * / (1 - γ)) ≤ 4 * ρ * (β * sb) * q).
    { pose proof (Rmult_le_compat_l (s2 * q * β) _ _
                    ltac:(repeat apply Rmult_le_pos; linarith) hse1) as h.
      pose proof (Rmult_le_compat_l (ρ * β * q) _ _
                    ltac:(repeat apply Rmult_le_pos; linarith) hw) as h'.
      rewrite (ltac:(ring_paths) : s2 * q * (sqrt e1 * β) = s2 * q * β * sqrt e1).
      rewrite (ltac:(ring_paths) : s2 * q * β * (ρ * β * sqrt (6 * q))
                                   = ρ * β * q * (s2 * sqrt (6 * q) * β)) in h.
      rewrite (ltac:(ring_paths) : ρ * β * q * (4 * sb) = 4 * ρ * (β * sb) * q) in h'.
      linarith. }
    (** The third and fourth terms. *)
    assert (hkk : k * k ≤ k).
    { pose proof (Rmult_le_compat_l k _ _ hk0 hk). linarith. }
    assert (t3 : s2 * q * (γ * (B * (s2 * q) * / (1 - γ)) * / (1 - γ)) ≤ 2 * ρ * (β * sb) * q).
    { rewrite (ltac:(ring_paths) : s2 * q * (γ * (ρ * β * (s2 * q) * β) * β)
                                   = (s2 * s2) * γ * ρ * (β * β * β * (q * q))).
      rewrite es2, eq, <- ek.
      rewrite (ltac:(unfold k; ring_paths) : 2 * ρ * (β * sb) * q = 2 * ρ * k).
      pose proof (Rmult_le_compat_l (2 * ρ * (k * k)) γ 1
                    (Rmult_le_pos (2 * ρ) (k * k) ltac:(linarith) (Rle_0_sqr k))
                    ltac:(linarith)) as h.
      rewrite (ltac:(ring_paths) : 2 * ρ * (k * k) * γ = 2 * γ * ρ * (k * k)),
        (ltac:(ring_paths) : 2 * ρ * (k * k) * 1 = 2 * ρ * (k * k)) in h.
      pose proof (Rmult_le_compat_l (2 * ρ) _ _ ltac:(linarith) hkk). linarith. }
    assert (t4 : 4 * B * L / (3 * N) * / (1 - γ) ≤ 2 * ρ * (β * sb) * q).
    { assert (e4 : 4 * (ρ * β) * L / (3 * N) * β = 4 / 3 * ρ * (β * β * (L / N)))
        by (field_paths; repeat split; apply Rlt_Req_neq';
            first [exact hN | exact h1γ | change (0 < 3); linarith]).
      rewrite e4.
      assert (hbb : β * β * (L / N) ≤ k * k).
      { rewrite ek. pose proof (Rmult_le_compat_l (β * β * (L / N)) 1 β
                                  ltac:(rewrite <- eq; repeat apply Rmult_le_pos; linarith) hβ1).
        rewrite (ltac:(ring_paths) : β * β * (L / N) * 1 = β * β * (L / N)) in X.
        rewrite (ltac:(ring_paths) : β * β * β * (L / N) = β * β * (L / N) * β). linarith. }
      pose proof (Rdiv_pos 4 3 ltac:(linarith) ltac:(linarith)) as h43p.
      assert (h43 : 4 / 3 ≤ 2).
      { pose proof (Rdiv_pos 2 3 Rlt_0_2 ltac:(linarith)).
        rewrite (ltac:(field_paths; apply Rlt_Req_neq'; change (0 < 3); linarith)
                  : 4 / 3 = 2 - 2 / 3).
        linarith. }
      pose proof (Rmult_le_compat_l (4 / 3 * ρ) _ _
                    (Rmult_le_pos _ _ (Rlt_le_incl _ _ h43p) (Rlt_le_incl _ _ hρ))
                    (Rle_trans _ _ _ hbb hkk)) as h1.
      pose proof (Rmult_le_compat_r (ρ * k) _ _
                    (Rmult_le_pos _ _ (Rlt_le_incl _ _ hρ) hk0) h43) as h2.
      rewrite (ltac:(ring_paths) : 4 / 3 * ρ * k = 4 / 3 * (ρ * k)) in h1.
      rewrite (ltac:(unfold k; ring_paths) : 2 * ρ * (β * sb) * q = 2 * (ρ * k)).
      linarith. }
    rewrite (ltac:(ring_paths)
              : s2 * q * (sqrt ((1 + γ) * / (1 - γ)) * B
                          + (sqrt e1 + γ * (B * (s2 * q) * / (1 - γ))) * / (1 - γ))
                + 4 * B * L / (3 * N) * / (1 - γ)
                = s2 * q * (sqrt ((1 + γ) * / (1 - γ)) * B) + s2 * q * (sqrt e1 * / (1 - γ))
                  + s2 * q * (γ * (B * (s2 * q) * / (1 - γ)) * / (1 - γ))
                  + 4 * B * L / (3 * N) * / (1 - γ)).
    rewrite (ltac:(ring_paths) : 10 * ρ * (β * sb) * q
                                 = 2 * ρ * (β * sb) * q + 4 * ρ * (β * sb) * q
                                   + 2 * ρ * (β * sb) * q + 2 * ρ * (β * sb) * q).
    linarith.
  Qed.

End Arithmetic.
