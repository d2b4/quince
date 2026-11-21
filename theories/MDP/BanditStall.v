(** A value that stalls below an optimal reward, III: the stall is
    absurd. In the setting of BanditPotential, after [t₀] an arm with
    reward [ρ] has weight at most [e^M π_t(a⋆)] (BanditTrail), and
    [π_t(a⋆)] is at most [|g_t(a⋆)|/(r(a⋆) - ρ)]; an arm with reward
    above [ρ] by at least [δ] has weight at most [|g_t(a)|/δ]. So
    [π_t(a)² ≤ π_t(a) [r(a) < ρ] + C G_t] for every arm, and
    [1 = (Σ_a π_t(a))² ≤ |l| Σ_a π_t(a)² ≤ |l| π_t(L) + |l|² C G_t].
    Summed over [N] steps the left side is [N] and the right side is
    bounded, as the [π_t(L)] (BanditTrail) and the [G_t]
    (BanditMonotone) are summable: absurd for [N] large. No new
    definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the proof of lemma 5 (stated on page 4, proved on
    pages 15 to 18): a step of an argument in place of its claim c)
    (page 18), which takes [π_t(a⋆) → 1] from the asymptotic convergence
    of Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, theorem 5.1
    (page 18); lemma 5 itself is BanditShare's; nothing copied.

    Contents:
    1. Every weight is controlled by [π_t(L)] and [G_t]
    2. The stall is absurd

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations RangeSum CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs
  AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditLists
  BanditMonotone BanditPotential BanditTrail.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Set Default Proof Using "All".

(** * 1. Every weight is controlled by [π_t(L)] and [G_t] *)

Section Absurd.

  Context {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 < η) (hη2 : η < 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
    (θ1 : B -> R).

  Local Notation th t := (bandit_iter l r η θ1 t).
  Local Notation V t := (bandit_value l r (th t)).
  Local Notation p t := (bandit_pi l (th t)).
  Local Notation g t := (bandit_grad l r (th t)).
  Local Notation G t := (list_sum (list_map (fun b => g t b * g t b) l)).
  Local Notation K := (INR (length l)).

  Local Notation value_mono_le := (BanditMonotone.value_mono_le l ne r hr0 hr1 η hη0 hη2 θ1).
  Local Notation G_nonneg := (BanditMonotone.G_nonneg l r η θ1).
  Local Notation coef_pos := (BanditMonotone.coef_pos η hη0 hη2).
  Local Notation grad_sum := (BanditMonotone.grad_sum l ne r hr0 hr1 η hη0 hη2 θ1).

  Section Stall.

    Context (ρ : R) (hρ : ρ < r astar) (t0 : nat) (ε : R) (hε : 0 < ε) (hε1 : ε ≤ 1).

    Local Notation lo a := (match Rle_lt_dec ρ (r a) with inl _ => 0 | inr _ => 1 end).
    Local Notation pL t := (list_sum (list_map (fun a => lo a * p t a) l)).
    Local Notation Ψ t := (list_sum (list_map (fun a => lo a * exp (th t a - th t astar)) l)).
    Local Notation Δ := (r astar - ρ).
    Local Notation κ := (η * ε * Δ / 3).
    Local Notation M := (list_sum (list_map (fun b => Rabs (th t0 b - th t0 astar)) l)
                         + η * (K * Ψ t0 / κ)).
    Local Notation lo_cases hV hlo
      := (BanditPotential.lo_cases l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation κ_pos hV hlo
      := (BanditTrail.κ_pos l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation pL_sum hV hlo
      := (BanditTrail.pL_sum l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation diff_bound hV hlo
      := (BanditTrail.diff_bound l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation margin_hi hV hlo
      := (BanditTrail.margin_hi l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).

    Section Margin.

    Context (δ : R) (hδ : 0 < δ).

    Local Notation C := (/ (δ * δ) + exp M * exp M * / (Δ * Δ)).

    Lemma sq_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (hδb : forall a, InList a l -> ρ < r a -> δ ≤ r a - ρ)
        (k : nat) (a : B) (i : InList a l)
      : p (k + t0) a * p (k + t0) a ≤ lo a * p (k + t0) a + C * G (k + t0).
    Proof.
      assert (hG : 0 ≤ G (k + t0)) by exact (G_nonneg _).
      pose proof (bandit_pi_nonneg l ne (th (k + t0)) a) as pa0.
      pose proof (bandit_pi_le_one l ne (th (k + t0)) a i) as pa1.
      pose proof (hV (k + t0)%nat) as hv.
      assert (hΔ : 0 < Δ) by (pose proof hρ; linarith).
      assert (hδ2 : 0 ≤ / (δ * δ))
        by exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hδ hδ))).
      assert (hΔ2 : 0 ≤ exp M * exp M * / (Δ * Δ)).
      { apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (exp_pos _) (exp_pos _))) |].
        exact (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hΔ hΔ))). }
      assert (eC : C * G (k + t0)
                   = / (δ * δ) * G (k + t0) + exp M * exp M * / (Δ * Δ) * G (k + t0))
        by cring_paths.
      rewrite eC.
      pose proof (Rmult_le_pos _ _ hδ2 hG) as c1. pose proof (Rmult_le_pos _ _ hΔ2 hG) as c2.
      assert (gsq : forall b, InList b l -> g (k + t0) b * g (k + t0) b ≤ G (k + t0)).
      { intros b j. exact (list_sum_map_inlist_le (fun b => g (k + t0) b * g (k + t0) b) l (fun b _ => Rle_0_sqr _) b j). }
      destruct (lo_cases hV hlo a) as [[e q] | [e q]]; rewrite e.
      2: { pose proof (Rmult_le_compat_r _ _ _ pa0 pa1) as h. clear eC.
           set (P := p (k + t0) a) in *. set (G1 := / (δ * δ) * G (k + t0)) in *.
           set (G2 := (exp M * exp M) / (Δ * Δ) * G (k + t0)) in *.
           clearbody P G1 G2. clear - lem ua h c1 c2. linarith. }
      destruct (Rle_lt_dec (r a) ρ) as [q' | q'].
      - (* reward [ρ]: within a factor [e^M] of [a⋆] *)
        pose proof (diff_bound hV hlo k a i q') as db.
        pose proof (bandit_pi_ratio l (th (k + t0)) a astar) as ra.
        pose proof (bandit_pi_nonneg l ne (th (k + t0)) astar) as ps0.
        assert (h1 : p (k + t0) a ≤ exp M * p (k + t0) astar).
        { rewrite ra. exact (Rmult_le_compat_r _ _ _ ps0 (exp_le _ _ db)). }
        assert (h2 : p (k + t0) astar * Δ * (p (k + t0) astar * Δ) ≤ G (k + t0)).
        { refine (Rle_trans _ _ _ _ (gsq astar ia)). apply sqr_le_of_abs.
          - exact (Rmult_le_pos _ _ ps0 (Rlt_le_incl _ _ hΔ)).
          - refine (Rle_trans _ _ _ _ (Rle_abs _)). unfold bandit_grad.
            apply (Rmult_le_compat_l _ _ _ ps0). linarith. }
        assert (h3 : p (k + t0) a * p (k + t0) a
                     ≤ exp M * p (k + t0) astar * (exp M * p (k + t0) astar))
          by exact (sqr_le_of_abs _ _ pa0 (Rle_trans _ _ _ h1 (Rle_abs _))).
        assert (e4 : exp M * p (k + t0) astar * (exp M * p (k + t0) astar)
                     = (exp M * exp M) / (Δ * Δ)
                       * (p (k + t0) astar * Δ * (p (k + t0) astar * Δ))).
        { cfield_paths. repeat split; positivity. }
        rewrite e4 in h3.
        pose proof (Rmult_le_compat_l _ _ _ hΔ2 h2) as h5.
        clear eC e4 ra h1 db. set (P := p (k + t0) a) in *.
        set (G1 := / (δ * δ) * G (k + t0)) in *.
        set (G2 := (exp M * exp M) / (Δ * Δ) * G (k + t0)) in *.
        set (G3 := (exp M * exp M) / (Δ * Δ)
                   * (p (k + t0) astar * Δ * (p (k + t0) astar * Δ))) in *.
        clearbody P G1 G2 G3. clear - lem ua h3 h5 c1 c2. linarith.
      - (* reward above [ρ]: the weight is at most the gradient over [δ] *)
        pose proof (hδb a i q') as hd.
        assert (h2 : p (k + t0) a * δ * (p (k + t0) a * δ) ≤ G (k + t0)).
        { refine (Rle_trans _ _ _ _ (gsq a i)). apply sqr_le_of_abs.
          - exact (Rmult_le_pos _ _ pa0 (Rlt_le_incl _ _ hδ)).
          - refine (Rle_trans _ _ _ _ (Rle_abs _)). unfold bandit_grad.
            apply (Rmult_le_compat_l _ _ _ pa0). linarith. }
        assert (e4 : p (k + t0) a * p (k + t0) a
                     = / (δ * δ) * (p (k + t0) a * δ * (p (k + t0) a * δ))).
        { cfield_paths. repeat split; positivity. }
        pose proof (Rmult_le_compat_l _ _ _ hδ2 h2) as h5. rewrite <- e4 in h5.
        clear eC e4. set (P := p (k + t0) a) in *. set (G1 := / (δ * δ) * G (k + t0)) in *.
        set (G2 := (exp M * exp M) / (Δ * Δ) * G (k + t0)) in *.
        clearbody P G1 G2. clear - lem ua h5 c1 c2. linarith.
    Qed.

    (** * 2. The stall is absurd *)

    (** So [1 = (Σ_a π_t(a))² ≤ |l| Σ_a π_t(a)² ≤ |l| π_t(L) + |l|² C G_t]. *)
    Lemma one_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (hδb : forall a, InList a l -> ρ < r a -> δ ≤ r a - ρ)
        (k : nat) : 1 ≤ K * pL (k + t0) + K * K * C * G (k + t0).
    Proof.
      pose proof (list_sum_sq_le l (p (k + t0))) as cs.
      rewrite (bandit_pi_sum l ne) in cs. rewrite Rmult_1_l in cs.
      pose proof (list_sum_map_le _ _ l (sq_bound hV hlo hδb k)) as sb.
      rewrite list_sum_map_plus, list_sum_map_const, <- INR_of_nat in sb.
      pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg (length l)) sb) as k1.
      assert (e : K * (pL (k + t0) + K * (C * G (k + t0)))
                  = K * pL (k + t0) + K * K * C * G (k + t0)) by cring_paths.
      rewrite e in k1. exact (Rle_trans _ _ _ cs k1).
    Qed.

    Lemma stall_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (hδb : forall a, InList a l -> ρ < r a -> δ ≤ r a - ρ)
        (N : nat)
      : INR N ≤ K * sum_range (fun k => pL (k + t0)%nat) N
                + K * K * C * sum_range (fun k => G (k + t0)%nat) N.
    Proof.
      induction N as [| N IH].
      - change (0 ≤ K * 0 + K * K * C * 0). refine (Rle_rewrite_r _ (Rle_refl 0)). cring_paths.
      - change (1 + INR N ≤ K * (sum_range (fun k => pL (k + t0)%nat) N + pL (N + t0)%nat)
                            + K * K * C * (sum_range (fun k => G (k + t0)%nat) N + G (N + t0)%nat)).
        pose proof (one_le hV hlo hδb N) as h.
        set (S1 := sum_range (fun k => pL (k + t0)%nat) N) in *.
        set (S2 := sum_range (fun k => G (k + t0)%nat) N) in *.
        set (P1 := pL (N + t0)%nat) in *. set (G1 := G (N + t0)%nat) in *.
        assert (e : K * (S1 + P1) + K * K * C * (S2 + G1)
                    = (K * S1 + K * K * C * S2) + (K * P1 + K * K * C * G1)) by cring_paths.
        rewrite e. clear e.
        set (y1 := K * S1 + K * K * C * S2) in *. set (y2 := K * P1 + K * K * C * G1) in *.
        clearbody y1 y2. clear - lem ua IH h. linarith.
    Qed.

    End Margin.

    (** The stall is absurd: the left side of [stall_sum] is unbounded,
        the right side bounded. *)
    Theorem stall_absurd `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
      : Empty.
    Proof.
      destruct (margin_hi hV hlo) as [δ [hδ hδb]].
      assert (hΔ : 0 < Δ) by (pose proof hρ; linarith).
      assert (hC : 0 ≤ / (δ * δ) + exp M * exp M * / (Δ * Δ)).
      { pose proof (Rinv_pos _ (Rmult_lt_0_compat _ _ hδ hδ)) as k1.
        pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (exp_pos M) (exp_pos M)))
                      (Rlt_le_incl _ _ (Rinv_pos _ (Rmult_lt_0_compat _ _ hΔ hΔ)))) as k2.
        set (z := exp M * exp M * / (Δ * Δ)) in *. clearbody z. clear - lem ua k1 k2. linarith. }
      pose proof (κ_pos hV hlo) as hk. pose proof coef_pos as hc.
      pose proof (INR_nonneg (length l)) as hK.
      pose proof (archimedes (K * (K * Ψ t0 / κ)
                              + K * K * (/ (δ * δ) + exp M * exp M * / (Δ * Δ)) * / ascent_coef η))
        as m.
      strip_truncations. destruct m as [N hN].
      pose proof (stall_sum δ hδ hV hlo hδb N) as h1.
      set (C0 := / (δ * δ) + exp M * exp M * / (Δ * Δ)) in *.
      pose proof (pL_sum hV hlo N) as h2. pose proof (grad_sum t0 N) as h3.
      set (S1 := sum_range (fun k => pL (k + t0)%nat) N) in *.
      set (S2 := sum_range (fun k => G (k + t0)%nat) N) in *.
      assert (h2' : S1 ≤ K * Ψ t0 / κ).
      { apply (Rmult_le_reg_l κ _ _ hk). refine (Rle_rewrite_r _ h2).
        cfield_paths.
        assert (h3' : (0 : R) < 3) by (pose proof Rlt_0_2; pose proof Rlt_0_1; linarith).
        repeat split; first [positivity | apply Rlt_neq; assumption | apply Rlt_neq; linarith]. }
      assert (h3' : S2 ≤ / ascent_coef η).
      { apply (Rmult_le_reg_l (ascent_coef η) _ _ hc). refine (Rle_rewrite_r _ h3).
        cfield_paths. repeat split; positivity. }
      pose proof (Rmult_le_compat_l _ _ _ hK h2') as k1.
      pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ (Rmult_le_pos _ _ hK hK) hC) h3') as k2.
      set (x1 := K * (K * Ψ t0 / κ)) in *. set (x2 := K * K * C0 * / ascent_coef η) in *.
      set (y1 := K * S1) in *. set (y2 := K * K * C0 * S2) in *.
      clearbody x1 x2 y1 y2. clear - lem ua hN h1 k1 k2.
      destruct (Rlt_not_le _ _ hN ltac:(linarith)).
    Qed.

  End Stall.

End Absurd.
