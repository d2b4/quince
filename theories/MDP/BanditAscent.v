(** Exact softmax policy gradient on a bandit: one step, and the
    pseudo-rate. Mei et al.'s update 1 moves the scores by
    [θ_{t+1}(a) = θ_t(a) + η π_t(a) (r(a) - V(θ_t))], a step [η] along
    the softmax gradient [g_t] of [BanditSoftmax]. With rewards in
    [[0, 1]] and [0 ≤ η ≤ 2], [BanditSmooth]'s ascent inequality gives
    [V(θ_{t+1}) ≥ V(θ_t) + c Σ_a g_t(a)²] with [c = η (1 - η/2) ≤ 1/2].
    For an optimal arm [a⋆], the sum of squares is at least
    [g_t(a⋆)² = (π_t(a⋆) δ_t)²], where [δ_t = r(a⋆) - V(θ_t)] in
    [[0, 1]] is the gap (the non-uniform Łojasiewicz inequality, Mei et
    al.'s lemma 3, squared, with no uniqueness of [a⋆]). So
    [δ_{t+1} ≤ δ_t - c π_t(a⋆)² δ_t²]; and a sequence in [[0, 1]] with
    [δ_{s+1} ≤ δ_s - a δ_s²] and [2a ≤ 1] has [δ_T (1 + a T) ≤ 1], by
    [1 - (b - a b²)(p + a) = (1 - b p)(1 - a b) + (a b)²] for
    [p = 1 + a T]. Hence the pseudo-rate, the first bound of Mei et
    al.'s lemma 4 for any step, with [m] for their [c_t]: if
    [π_s(a⋆) ≥ m] for [s < T], then [δ_T (1 + c m² T) ≤ 1].
    [BanditRanked] supplies [m = 1/K]. Examples: on a one-arm support
    the update leaves the scores unchanged and the gap is 0; [c = 8/25]
    at [η = 2/5].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, update 1, lemma 3 and the first
    bound of lemma 4 (page 4), for the statements; lemma 4's second
    bound is BanditRegret's, for [m = 1/K] only; nothing copied.

    Contents:
    1. A rate for a quadratic recurrence
    2. One step of the update
    3. The pseudo-rate
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import BanditSoftmax BanditSmooth.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. A rate for a quadratic recurrence *)

Lemma quadratic_recurrence_rate `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (ha0 : 0 ≤ a) (ha1 : 2 * a ≤ 1) (δ : nat -> R)
  (hδ : forall s, 0 ≤ δ s) (h0 : δ O ≤ 1) (T : nat)
  (hs : forall s, (s < T)%nat -> δ (S s) ≤ δ s - a * (δ s * δ s))
  : δ T * (1 + a * INR T) ≤ 1.
Proof.
  induction T as [| T IH].
  - refine (Rle_rewrite_l _ h0). change (δ O = δ O * (1 + a * 0)). cring_paths.
  - pose proof (IH (fun s p => hs s (leq_succ_r p))) as hT.
    pose proof (hs T (leq_refl _)) as step.
    change (δ (S T) * (1 + a * (1 + INR T)) ≤ 1).
    set (b := δ T) in *. set (t := INR T) in *. set (e := δ (S T)) in *.
    assert (ht : 0 ≤ a * t) by exact (Rmult_le_pos _ _ ha0 (INR_nonneg T)).
    assert (hb : 0 ≤ b) by exact (hδ T).
    assert (hbt : 0 ≤ b * (a * t)) by exact (Rmult_le_pos _ _ hb ht).
    assert (e1 : b * (1 + a * t) = b + b * (a * t)) by cring_paths.
    rewrite e1 in hT. clear IH e1. clearbody b t e.
    assert (hb1 : b ≤ 1) by linarith.
    assert (hab : a * b ≤ a * 1) by exact (Rmult_le_compat_l _ _ _ ha0 hb1).
    assert (hq : 0 ≤ 1 + a * (1 + t)).
    { assert (e2 : a * (1 + t) = a + a * t) by cring_paths. rewrite e2. linarith. }
    pose proof (Rmult_le_compat_r _ _ _ hq step) as h1.
    assert (hp : 0 ≤ (1 - (b + b * (a * t))) * (1 - a * b)).
    { refine (Rmult_le_pos _ _ _ _); linarith. }
    pose proof (Rle_0_sqr (a * b)) as hsq.
    assert (e3 : (b - a * (b * b)) * (1 + a * (1 + t))
                 = 1 - ((1 - (b + b * (a * t))) * (1 - a * b) + a * b * (a * b))) by cring_paths.
    rewrite e3 in h1. linarith.
Qed.

(** * 2. One step of the update *)

Section Update.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 ≤ η) (hη2 : η ≤ 2).

  (** Mei et al.'s update 1. *)
  Definition bandit_update `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : B -> R := fun a => θ a + η * bandit_grad l r θ a.

  Fixpoint bandit_iter `{lem : ExcludedMiddle} `{ua : Univalence} (θ1 : B -> R) (t : nat) : B -> R
    := match t with O => θ1 | S t => bandit_update (bandit_iter θ1 t) end.

  (** The guaranteed ascent per unit of squared gradient. *)
  Definition ascent_coef `{lem : ExcludedMiddle} `{ua : Univalence} : R := η * (1 - η / 2).

  Lemma ascent_coef_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      : 0 ≤ ascent_coef /\ 2 * ascent_coef ≤ 1.
  Proof.
    unfold ascent_coef. split.
    - refine (Rmult_le_pos _ _ hη0 _). linarith.
    - assert (e : 2 * (η * (1 - η / 2)) = 1 - (η - 1) * (η - 1)).
      { cfield_paths. repeat split; positivity. }
      rewrite e. pose proof (Rle_0_sqr (η - 1)). linarith.
  Qed.

  Let G `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R) : R := list_sum (list_map (fun b => bandit_grad l r θ b * bandit_grad l r θ b) l).

  Theorem bandit_update_improves `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R)
    : bandit_value l r θ + ascent_coef * G θ ≤ bandit_value l r (bandit_update θ).
  Proof.
    refine (Rle_rewrite_l _ (bandit_ascent l ne r hr0 hr1 θ (fun a => η * bandit_grad l r θ a))).
    cbv beta.
    assert (e1 : list_sum (list_map (fun b => bandit_grad l r θ b * (η * bandit_grad l r θ b)) l)
                 = η * G θ).
    { refine (_ @ (list_sum_map_mult_l η _ l)). apply list_sum_map_ext. intros b _. cring_paths. }
    assert (e2 : list_sum (list_map (fun b => η * bandit_grad l r θ b * (η * bandit_grad l r θ b))
                             l)
                 = (η * η) * G θ).
    { refine (_ @ (list_sum_map_mult_l (η * η) _ l)). apply list_sum_map_ext. intros b _.
      cring_paths. }
    rewrite e1, e2. unfold ascent_coef. generalize (G θ). intros S.
    generalize (bandit_value l r θ). intros v. clearbody G.
    cfield_paths. repeat split; positivity.
  Qed.

  Context (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar).

  (** The gap to the optimal arm. *)
  Definition bandit_gap `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : R := r astar - bandit_value l r θ.

  Lemma bandit_gap_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) : 0 ≤ bandit_gap θ /\ bandit_gap θ ≤ 1.
  Proof.
    clear G hη0 hη2.
    unfold bandit_gap. split.
    - pose proof (bandit_mean_nonneg l ne θ (fun b => r astar + (0 - 1) * r b)
                    (fun b i => ltac:(pose proof (hopt b i); linarith))) as h.
      rewrite (bandit_mean_plus l), (bandit_mean_scal l), (bandit_mean_const l ne) in h.
      unfold bandit_value. linarith.
    - destruct (bandit_value_bounds l ne r hr0 hr1 θ) as [h _]. pose proof (hr1 astar ia).
      linarith.
  Qed.

  (** The non-uniform Łojasiewicz inequality, squared: the squared
      gradient is at least [(π(a⋆) δ)²]. *)
  Theorem bandit_lojasiewicz `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R)
    : (bandit_pi l θ astar * bandit_gap θ) * (bandit_pi l θ astar * bandit_gap θ) ≤ G θ.
  Proof.
    exact (list_sum_map_inlist_le (fun b => bandit_grad l r θ b * bandit_grad l r θ b) l (fun b _ => Rle_0_sqr _) astar ia).
  Qed.

  Theorem bandit_gap_step `{lem : ExcludedMiddle} `{ua : Univalence} (θ : B -> R)
    : bandit_gap (bandit_update θ)
      ≤ bandit_gap θ - ascent_coef * ((bandit_pi l θ astar * bandit_gap θ)
                                       * (bandit_pi l θ astar * bandit_gap θ)).
  Proof.
    pose proof (bandit_update_improves θ) as h1.
    pose proof (Rmult_le_compat_l _ _ _ (fst ascent_coef_bounds) (bandit_lojasiewicz θ)) as h2.
    unfold bandit_gap in *. clearbody G. linarith.
  Qed.

  (** * 3. The pseudo-rate *)

  Context (θ1 : B -> R).

  (** The first bound of Mei et al.'s lemma 4: a lower bound [m] on
      [π_s(a⋆)] before [T] gives [δ_T ≤ 1 / (1 + c m² T)]. *)
  Theorem bandit_pseudo_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : R) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (T : nat)
    (hm : forall s, (s < T)%nat -> m ≤ bandit_pi l (bandit_iter θ1 s) astar)
    : bandit_gap (bandit_iter θ1 T) * (1 + ascent_coef * (m * m) * INR T) ≤ 1.
  Proof.
    destruct ascent_coef_bounds as [hc0 hc1].
    assert (hmm : m * m ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ hm0 hm1). linarith. }
    refine (Rle_rewrite_l _ (quadratic_recurrence_rate (ascent_coef * (m * m))
              (Rmult_le_pos _ _ hc0 (Rle_0_sqr m)) _ (fun s => bandit_gap (bandit_iter θ1 s))
              (fun s => fst (bandit_gap_bounds _)) (snd (bandit_gap_bounds _)) T (fun s p => _))).
    - cring_paths.
    - pose proof (Rmult_le_compat_r _ _ _ (Rle_0_sqr m) hc1) as h.
      assert (e : 2 * ascent_coef * (m * m) = 2 * (ascent_coef * (m * m))) by cring_paths.
      rewrite e in h. linarith.
    - pose proof (bandit_gap_step (bandit_iter θ1 s)) as h.
      change (bandit_iter θ1 (S s)) with (bandit_update (bandit_iter θ1 s)).
      set (p1 := bandit_pi l (bandit_iter θ1 s) astar) in *.
      set (δ := bandit_gap (bandit_iter θ1 s)) in *.
      assert (hδ : 0 ≤ δ) by exact (fst (bandit_gap_bounds _)).
      assert (hmπ : m * δ ≤ p1 * δ) by exact (Rmult_le_compat_r _ _ _ hδ (hm s p)).
      assert (hmδ : 0 ≤ m * δ) by exact (Rmult_le_pos _ _ hm0 hδ).
      pose proof (Rmult_le_compat_l _ _ _ hmδ hmπ) as q1.
      pose proof (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ hmδ hmπ) hmπ) as q2.
      pose proof (Rmult_le_compat_l _ _ _ hc0 (Rle_trans _ _ _ q1 q2)) as q.
      assert (e : ascent_coef * ((m * δ) * (m * δ)) = ascent_coef * (m * m) * (δ * δ))
        by cring_paths.
      rewrite e in q. clearbody p1 δ. linarith.
  Qed.

End Update.

(** * 4. Examples *)

Section Examples.

  Context {B : Type} (b : B) (r θ : B -> R) (η : R).

  (** On a one-arm support the gradient vanishes, so the update leaves
      the scores unchanged and the gap to the arm is 0. *)
  Example bandit_update_one `{lem : ExcludedMiddle} `{ua : Univalence}
      : bandit_update [b] r η θ b = θ b.
  Proof. unfold bandit_update. rewrite bandit_grad_one. cring_paths. Qed.

  Example bandit_iter_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : bandit_iter [b] r η θ O = θ := idpath.

  Example bandit_gap_one `{lem : ExcludedMiddle} `{ua : Univalence} : bandit_gap [b] r b θ = 0.
  Proof. unfold bandit_gap. rewrite bandit_value_one. cring_paths. Qed.

  (** At [η = 2/5], [c = 8/25]. *)
  Example ascent_coef_mei `{lem : ExcludedMiddle} `{ua : Univalence}
      : ascent_coef (2 / (4 + 1)) * ((4 + 1) * (4 + 1)) = 4 + 4.
  Proof.
    unfold ascent_coef. cfield_paths. repeat split; positivity.
  Qed.

End Examples.
