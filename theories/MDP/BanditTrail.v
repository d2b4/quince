(** A value that stalls below an optimal reward, II: the arms below
    [ρ] fade and the arms at [ρ] trail. In the setting of
    BanditPotential, the ratio [Ψ_t] falls by [κ π_t(L)/|l|] after
    [t₀] and stays non-negative, so [κ Σ_{t ≥ t₀} π_t(L) ≤ |l| Ψ_{t₀}].
    An arm with reward [ρ] gains at most [η π_t(L)] per step on [a⋆],
    so after [t₀] it trails [a⋆] by at most a constant [M]. The arms
    with reward above [ρ] are above it by a positive margin. BanditStall
    concludes. No new definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the proof of lemma 5 (stated on page 4, proved on
    pages 15 to 18): a step of an argument in place of its claim c)
    (page 18), which takes [π_t(a⋆) → 1] from the asymptotic convergence
    of Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, theorem 5.1
    (page 18); lemma 5 itself is BanditShare's; nothing copied.

    Contents:
    1. The arms below [ρ] fade
    2. Arms at [ρ] trail [a⋆] by a bounded amount

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations RangeSum CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditLists
  BanditMonotone BanditPotential.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Set Default Proof Using "All".

(** * 1. The arms below [ρ] fade *)

Section Trail.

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
    Local Notation X t := (list_sum (list_map (fun a => lo a * exp (th t a - th t astar) * p t a) l)).
    Local Notation κ := (η * ε * Δ / 3).
    Local Notation lo_cases hV hlo
      := (BanditPotential.lo_cases l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation gap_le_pL hV hlo
      := (BanditPotential.gap_le_pL l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation Ψ_nonneg hV hlo
      := (BanditPotential.Ψ_nonneg l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation Ψ_step hV hlo
      := (BanditPotential.Ψ_step l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).
    Local Notation X_lower hV hlo
      := (BanditPotential.X_lower l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 ρ hρ t0 ε hε hε1 hV hlo).

    Lemma κ_pos `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
      : 0 < κ.
    Proof.
      apply Rmult_lt_0_compat; [| apply Rinv_pos; pose proof Rlt_0_2; pose proof Rlt_0_1; linarith].
      apply Rmult_lt_0_compat; [exact (Rmult_lt_0_compat _ _ hη0 hε) | linarith].
    Qed.

    Lemma Ψ_step_K `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (k : nat) : K * Ψ (S (k + t0)) + κ * pL (k + t0) ≤ K * Ψ (k + t0).
    Proof.
      pose proof (Ψ_step hV hlo k) as h1. pose proof (X_lower hV hlo (k + t0)) as h2.
      pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg (length l)) h1) as h3.
      assert (c0 : 0 ≤ η * ε / 3).
      { apply Rmult_le_pos; [exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0) (Rlt_le_incl _ _ hε)) |].
        apply Rlt_le_incl, Rinv_pos. pose proof Rlt_0_2; pose proof Rlt_0_1; linarith. }
      pose proof (Rmult_le_compat_l _ _ _ c0 h2) as h4.
      assert (e1 : K * (Ψ (k + t0) - η * ε / 3 * X (k + t0))
                   = K * Ψ (k + t0) - η * ε / 3 * (K * X (k + t0))) by cring_paths.
      assert (e2 : η * ε / 3 * (Δ * pL (k + t0)) = κ * pL (k + t0)) by cring_paths.
      rewrite e1 in h3. rewrite e2 in h4.
      set (a1 := K * Ψ (S (k + t0))) in *. set (a2 := K * Ψ (k + t0)) in *.
      set (a3 := η * ε / 3 * (K * X (k + t0))) in *. set (a4 := κ * pL (k + t0)) in *.
      clearbody a1 a2 a3 a4. linarith.
    Qed.

    (** The [π_t(L)] after [t₀] are summable. *)
    Lemma pL_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (N : nat) : κ * sum_range (fun k => pL (k + t0)%nat) N ≤ K * Ψ t0.
    Proof.
      assert (h : K * Ψ (N + t0)%nat + κ * sum_range (fun k => pL (k + t0)%nat) N ≤ K * Ψ t0).
      { induction N as [| N IH].
        - change (K * Ψ t0 + κ * 0 ≤ K * Ψ t0). refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths.
        - change (K * Ψ (S (N + t0)) + κ * (sum_range (fun k => pL (k + t0)%nat) N + pL (N + t0)%nat)
                  ≤ K * Ψ t0).
          pose proof (Ψ_step_K hV hlo N) as k.
          assert (e : K * Ψ (S (N + t0)) + κ * (sum_range (fun k => pL (k + t0)%nat) N + pL (N + t0)%nat)
                      = (K * Ψ (S (N + t0)) + κ * pL (N + t0)%nat)
                        + κ * sum_range (fun k => pL (k + t0)%nat) N) by cring_paths.
          rewrite e. clear e.
          set (a1 := K * Ψ (S (N + t0)) + κ * pL (N + t0)%nat) in *.
          set (a2 := K * Ψ (N + t0)%nat) in *. set (a3 := κ * sum_range (fun k => pL (k + t0)%nat) N) in *.
          clearbody a1 a2 a3. linarith. }
      pose proof (Rmult_le_pos _ _ (INR_nonneg (length l)) (Ψ_nonneg hV hlo (N + t0)%nat)). linarith.
    Qed.

    (** * 2. Arms at [ρ] trail [a⋆] by a bounded amount *)

    Lemma diff_step `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) (a : B) (i : InList a l) (ha : r a ≤ ρ)
      : th (S t) a - th (S t) astar ≤ th t a - th t astar + η * pL t.
    Proof.
      rewrite !iter_succ.
      pose proof (bandit_pi_nonneg l ne (th t) a) as pa0.
      pose proof (bandit_pi_le_one l ne (th t) a i) as pa1.
      pose proof (bandit_pi_nonneg l ne (th t) astar) as ps0.
      pose proof (hV t) as h2. pose proof (gap_le_pL hV hlo t) as h3.
      assert (d1 : p t a * (r a - V t) ≤ ρ - V t).
      { pose proof (Rmult_le_compat_l _ _ _ pa0 (ltac:(linarith) : r a - V t ≤ ρ - V t)) as k1.
        pose proof (Rmult_le_compat_r _ _ _ (ltac:(linarith) : 0 ≤ ρ - V t) pa1) as k2.
        rewrite Rmult_1_l in k2. exact (Rle_trans _ _ _ k1 k2). }
      assert (d2 : 0 ≤ p t astar * (r astar - V t)).
      { apply (Rmult_le_pos _ _ ps0). pose proof hρ. linarith. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) d1) as k1.
      pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0) d2) as k2.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) h3) as k3.
      set (A1 := η * (p t a * (r a - V t))) in *.
      set (A2 := η * (p t astar * (r astar - V t))) in *.
      set (A3 := η * (ρ - V t)) in *. set (A4 := η * pL t) in *. clearbody A1 A2 A3 A4.
      clear - lem ua k1 k2 k3. linarith.
    Qed.

    Local Notation M := (list_sum (list_map (fun b => Rabs (th t0 b - th t0 astar)) l)
                         + η * (K * Ψ t0 / κ)).

    Lemma diff_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (k : nat) (a : B) (i : InList a l) (ha : r a ≤ ρ)
      : th (k + t0) a - th (k + t0) astar ≤ M.
    Proof.
      assert (h : th (k + t0) a - th (k + t0) astar
                  ≤ th t0 a - th t0 astar + η * sum_range (fun j => pL (j + t0)%nat) k).
      { induction k as [| k IH].
        - change (th t0 a - th t0 astar ≤ th t0 a - th t0 astar + η * 0).
          refine (Rle_rewrite_r _ (Rle_refl _)). cring_paths.
        - change (th (S (k + t0)) a - th (S (k + t0)) astar
                  ≤ th t0 a - th t0 astar
                    + η * (sum_range (fun j => pL (j + t0)%nat) k + pL (k + t0)%nat)).
          pose proof (diff_step hV hlo (k + t0) a i ha) as d.
          assert (e : η * (sum_range (fun j => pL (j + t0)%nat) k + pL (k + t0)%nat)
                      = η * sum_range (fun j => pL (j + t0)%nat) k + η * pL (k + t0)%nat)
            by cring_paths.
          rewrite e. linarith. }
      pose proof (pL_sum hV hlo k) as s. pose proof (κ_pos hV hlo) as hk.
      assert (s' : sum_range (fun j => pL (j + t0)%nat) k ≤ K * Ψ t0 / κ).
      { apply (Rmult_le_reg_l κ _ _ hk). refine (Rle_rewrite_r _ s).
        cfield_paths.
        assert (h3 : (0 : R) < 3) by (pose proof Rlt_0_2; pose proof Rlt_0_1; linarith).
        split; [exact (Rlt_neq _ h3) |]. split; [exact (Rlt_neq _ hη0) |].
        split; [exact (Rlt_neq _ hε) | apply Rlt_neq; linarith]. }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) s') as s2.
      pose proof (Rle_trans _ _ _ (Rle_abs (th t0 a - th t0 astar))
                    (list_sum_map_inlist_le (fun b => Rabs (th t0 b - th t0 astar)) l (fun b _ => Rabs_pos _) a i)) as m.
      linarith.
    Qed.

    Lemma margin_hi `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
      : {δ : R & ((0 < δ) * (forall a, InList a l -> ρ < r a -> δ ≤ r a - ρ))%type}.
    Proof.
      destruct (list_pos_lower l (fun a => match Rle_lt_dec (r a) ρ with
                                           | inl _ => 1 | inr _ => r a - ρ end)) as [δ [hδ hb]].
      - intros a i. destruct (Rle_lt_dec (r a) ρ) as [k | k]; [exact Rlt_0_1 | linarith].
      - exists δ. split; [exact hδ |]. intros a i q. pose proof (hb a i) as k.
        destruct (Rle_lt_dec (r a) ρ) as [k' | k']; [destruct (Rlt_not_le _ _ q k') | exact k].
    Qed.

  End Stall.

End Trail.
