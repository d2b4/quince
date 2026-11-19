(** A value that stalls below an optimal reward, I: the potential.
    Suppose the value [V_t] of exact softmax policy gradient on a bandit
    stays at or below some [ρ < r(a⋆)] for ever, and has passed every
    reward below [ρ] by a margin [ε ≤ 1] at a time [t₀]. Write [L] for
    the arms with reward below [ρ]. As [ρ - V_t ≥ 0],
    [ρ - V_t + (r(a⋆) - ρ) π_t(a⋆) ≤ π_t(L)]; after [t₀] the scores in
    [L] fall by [η ε π_t(a)] while [θ_t(a⋆)] rises, so, by
    Cauchy-Schwarz, the ratio [Ψ_t = π_t(L)/π_t(a⋆)] falls by
    [κ π_t(L)/|l|], [κ = η ε (r(a⋆) - ρ)/3]. BanditTrail and BanditStall
    finish the argument. No new definitions, so no examples.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, the proof of lemma 5 (stated on page 4, proved on
    pages 15 to 18): a step of an argument in place of its claim c)
    (page 18), which takes [π_t(a⋆) → 1] from the asymptotic convergence
    of Agarwal, Kakade, Lee and Mahajan, arXiv 1908.00261v5, theorem 5.1
    (page 18); lemma 5 itself is BanditShare's; nothing copied.

    Contents:
    1. The arms below [ρ]
    2. The potential falls after [t₀]

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import BanditSoftmax BanditAscent BanditLists
  BanditMonotone.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Set Default Proof Using "All".

(** * 1. The arms below [ρ] *)

Section Potential.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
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

    Lemma lo_cases `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (a : B) : ((lo a = 0) * (ρ ≤ r a)) + ((lo a = 1) * (r a < ρ)).
    Proof. destruct (Rle_lt_dec ρ (r a)) as [h | h]; [left | right]; exact (idpath, h). Qed.

    Lemma lo_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (a : B) : 0 ≤ lo a.
    Proof.
      destruct (lo_cases hV hlo a) as [[e _] | [e _]]; rewrite e; [exact (Rle_refl _) |].
      exact (Rlt_le_incl _ _ Rlt_0_1).
    Qed.

    Lemma lo_sq `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (a : B) : lo a * lo a = lo a.
    Proof. destruct (lo_cases hV hlo a) as [[e _] | [e _]]; rewrite e; cring_paths. Qed.

    Lemma lo_astar `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        : lo astar = 0.
    Proof.
      destruct (lo_cases hV hlo astar) as [[e _] | [_ k]]; [exact e |].
      destruct (Rlt_not_le _ _ (Rlt_le_trans _ _ _ k (Rlt_le_incl _ _ hρ)) (Rle_refl _)).
    Qed.

    Lemma rho_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0) : ρ ≤ 1.
    Proof. pose proof (hr1 astar ia). linarith. Qed.

    (** [ρ - V_t + (r(a⋆) - ρ) π_t(a⋆) ≤ π_t(L)]. *)
    Lemma gap_lo `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) : ρ - V t + Δ * p t astar ≤ pL t.
    Proof.
      set (h := fun a => lo a * p t a - p t a * (ρ - r a)).
      assert (hn : forall a, InList a l -> 0 ≤ h a).
      { intros a i. unfold h. pose proof (bandit_pi_nonneg l ne (th t) a) as q.
        pose proof (hr0 a i). pose proof (rho_le_one hV hlo).
        destruct (lo_cases hV hlo a) as [[e k] | [e k]]; rewrite e.
        - refine (Rle_rewrite_r _ (Rmult_le_pos _ _ q (_ : 0 ≤ r a - ρ))); [cring_paths |].
          linarith.
        - refine (Rle_rewrite_r _ (Rmult_le_pos _ _ q (_ : 0 ≤ 1 - ρ + r a))); [cring_paths |].
          linarith. }
      pose proof (list_sum_map_inlist_le h l hn astar ia) as k.
      assert (ea : h astar = p t astar * Δ).
      { unfold h. rewrite (lo_astar hV hlo). cring_paths. }
      assert (es : list_sum (list_map h l) = pL t - (ρ - V t)).
      { unfold h. rewrite list_sum_map_minus.
        assert (e1 : list_sum (list_map (fun a => p t a * (ρ - r a)) l) = ρ - V t).
        { transitivity (list_sum (list_map (fun a => ρ * bandit_pi l (th t) a
                                                    - bandit_pi l (th t) a * r a) l)).
          { apply list_sum_map_ext. intros a _. cring_paths. }
          rewrite list_sum_map_minus, list_sum_map_mult_l, (bandit_pi_sum l ne).
          unfold bandit_value, bandit_mean. cring_paths. }
        rewrite e1. reflexivity. }
      rewrite ea, es in k.
      refine (Rle_rewrite_l _ (_ : p t astar * Δ + (ρ - V t) ≤ pL t)); [cring_paths |].
      linarith.
    Qed.

    Lemma pL_lower `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) : Δ * p t astar ≤ pL t.
    Proof. pose proof (gap_lo hV hlo t). pose proof (hV t). linarith. Qed.

    Lemma gap_le_pL `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) : ρ - V t ≤ pL t.
    Proof.
      pose proof (gap_lo hV hlo t).
      pose proof (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ Δ) (bandit_pi_nonneg l ne (th t) astar)).
      linarith.
    Qed.

    Lemma Ψ_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) : 0 ≤ Ψ t.
    Proof.
      apply list_sum_map_nonneg. intros a _.
      exact (Rmult_le_pos _ _ (lo_nonneg hV hlo a) (Rlt_le_incl _ _ (exp_pos _))).
    Qed.

    (** * 2. The potential falls after [t₀] *)

    Local Notation X t := (list_sum (list_map (fun a => lo a * exp (th t a - th t astar) * p t a) l)).

    Lemma step_lo `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (k : nat) (a : B) (i : InList a l)
      : lo a * exp (th (S (k + t0)) a - th (S (k + t0)) astar)
        ≤ lo a * exp (th (k + t0) a - th (k + t0) astar)
          - η * ε / 3 * (lo a * exp (th (k + t0) a - th (k + t0) astar) * p (k + t0) a).
    Proof.
      set (t := (k + t0)%nat).
      destruct (lo_cases hV hlo a) as [[e _] | [e q]]; rewrite e;
        [refine (Rle_rewrite_r _ (Rle_rewrite_l _ (Rle_refl 0))); cring_paths |].
      pose proof (hlo a i q) as h0.
      pose proof (value_mono_le t0 t (leq_add_l t0 k)) as h1. clearbody t.
      pose proof (hV t) as h2.
      pose proof (bandit_pi_nonneg l ne (th t) a) as pa0.
      pose proof (bandit_pi_le_one l ne (th t) a i) as pa1.
      pose proof (bandit_pi_nonneg l ne (th t) astar) as ps0.
      assert (d1 : η * (p t a * (r a - V t)) ≤ η * (p t a * (0 - ε))).
      { apply (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0)).
        apply (Rmult_le_compat_l _ _ _ pa0). linarith. }
      assert (d2 : 0 ≤ η * (p t astar * (r astar - V t))).
      { apply (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0)). apply (Rmult_le_pos _ _ ps0). linarith. }
      assert (hx0 : 0 ≤ η * ε * p t a)
        by exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rlt_le_incl _ _ hη0) (Rlt_le_incl _ _ hε)) pa0).
      assert (hx2 : η * ε * p t a ≤ 2).
      { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hε) pa1) as k1.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) k1) as k2.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hη0) hε1) as k3.
        assert (e1 : η * (ε * p t a) = η * ε * p t a) by cring_paths.
        assert (e2 : η * (ε * 1) = η * ε) by cring_paths.
        rewrite e1, e2 in k2. rewrite Rmult_1_r in k3.
        set (y := η * ε * p t a) in *. set (z := η * ε) in *. clearbody y z. linarith. }
      assert (hd : th (S t) a - th (S t) astar ≤ (th t a - th t astar) + (0 - η * ε * p t a)).
      { rewrite !iter_succ.
        refine (Rle_trans _ _ _ (_ : _ ≤ th t a - th t astar + η * (p t a * (0 - ε))) _).
        - set (A1 := η * (p t a * (r a - V t))) in *.
          set (A2 := η * (p t astar * (r astar - V t))) in *. clearbody A1 A2.
          clear - lem ua d1 d2. linarith.
        - refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths. }
      pose proof (exp_le _ _ hd) as k1. rewrite (exp_plus (th t a - th t astar)) in k1.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos (th t a - th t astar)))
                    (exp_neg_le _ hx0 hx2)) as k2.
      refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rle_trans _ _ _ k1 k2))); cring_paths.
    Qed.

    Lemma Ψ_step `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (k : nat) : Ψ (S (k + t0)) ≤ Ψ (k + t0) - η * ε / 3 * X (k + t0).
    Proof.
      refine (Rle_trans _ _ _ (list_sum_map_le _ _ l (step_lo hV hlo k)) (Rle_rewrite_l _ (Rle_refl _))).
      rewrite list_sum_map_minus, list_sum_map_mult_l. reflexivity.
    Qed.

    Lemma X_lower `{lem : ExcludedMiddle} `{ua : Univalence}
        (hV : forall t, V t ≤ ρ) (hlo : forall a, InList a l -> r a < ρ -> r a + ε ≤ V t0)
        (t : nat) : Δ * pL t ≤ K * X t.
    Proof.
      pose proof (bandit_pi_pos l ne (th t) astar) as ps.
      apply (Rmult_le_reg_l (p t astar)); [exact ps |].
      assert (e : p t astar * X t = list_sum (list_map (fun a => (lo a * p t a) * (lo a * p t a)) l)).
      { rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros a _.
        rewrite (bandit_pi_ratio l (th t) a astar).
        transitivity ((lo a * lo a) * (exp (th t a - th t astar) * p t astar)
                      * (exp (th t a - th t astar) * p t astar)); [| cring_paths].
        rewrite (lo_sq hV hlo). cring_paths. }
      pose proof (list_sum_sq_le l (fun a => lo a * p t a)) as cs.
      rewrite <- e in cs.
      pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ Δ)
                    (Rlt_le_incl _ _ ps)) (pL_lower hV hlo t)) (pL_lower hV hlo t)) as k.
      refine (Rle_trans _ _ _ (Rle_rewrite_r _ (Rle_rewrite_l _ (Rle_trans _ _ _ k cs))) (Rle_refl _));
        cring_paths.
    Qed.

  End Stall.

End Potential.
