(** The pseudo-rate of exact softmax policy gradient on an MDP. Take
    rewards in [[0, 1]], start weights [μ > 0] summing to 1, an optimal
    rule [σ] on listed actions, and the gap [δ] of SoftmaxGap. One step
    at [η = (1 - γ)³ / 4] gains [η G / 2] (SoftmaxStep), and
    SoftmaxLojasiewicz gives [δ² ≤ n G / ((1 - γ) m c)²] while
    [μ ≥ m] and [π_θ(σ x | x) ≥ c], so
    [δ_{t+1} ≤ δ_t - a δ_t²] for [(1 - γ) δ], with
    [a = η (m c)² (1 - γ) / (2 n)], and BanditAscent's recurrence gives
    [δ_T (1 + a T) ≤ 1/(1 - γ)] while [π_{θ_t}(σ x | x) ≥ c] for
    [t < T]: the [O(1/t)] rate of Mei et al.'s theorem 4, given the lower
    bound [c] that their lemma 9 supplies. The proof assumes only the
    squared Łojasiewicz inequality at each step
    ([softmax_pseudo_rate_loj]), so SoftmaxOptimalWeight may apply it
    with a rule that changes from step to step. The iterates are defined
    at any step [η] ([softmax_iter_at]), for SoftmaxLimits and the files
    after it. Examples: two iterates are two updates, and one iterate
    at any step is one update; the coefficient is 0 for [m = 0].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, theorem 4 (page 6); the constants differ (theirs
    [16 S / (c² (1 - γ)⁶ t)] times distribution-mismatch factors), as
    the Łojasiewicz inequality here is weighted by [1/μ(x)] and the step
    is [(1 - γ)³ / 4]; their [ρ] is [μ] here; nothing copied.

    Contents:
    1. The iterates
    2. The pseudo-rate
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations OrderedRing CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Positivity Derived Order Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf Mdp BellmanOptimal SoftmaxPolicy
  BanditAscent SoftmaxGradient SoftmaxStep SoftmaxGap SoftmaxLojasiewicz.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The iterates *)

Section Iterates.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R).

  (** The iterates [θ_{k+1} = θ_k + η g(θ_k)] from [θ1], at any step [η]. *)
  Fixpoint softmax_iter_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (η : R) (θ1 : forall s, A s -> R) (k : nat) : forall s, A s -> R
    := match k with
       | O => θ1
       | S k => softmax_update t reward acts ne γ hγ0 hγ1 μ η (softmax_iter_at η θ1 k)
       end.

End Iterates.

(** The iterates at SoftmaxStep's step [(1 - γ)³ / 4]. *)
Notation softmax_iter t reward acts ne γ hγ0 hγ1 μ :=
  (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ (step_size γ)).

(** * 2. The pseudo-rate *)

Section PseudoRate.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (hr0 : forall s a y, 0 ≤ reward s a y)
    (hr1 : forall s a y, reward s a y ≤ 1) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R)
    (hμ : forall x, 0 < μ x) (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)).

  Local Notation ι := (/ (1 - γ)).
  Local Notation η := (step_size γ).
  Local Notation softmax_iter θ1 k := (softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 k).
  Local Notation gap := (softmax_gap t reward acts ne γ hγ0 hγ1 μ σ).
  Local Notation G θ := (grad_sq t reward acts ne γ hγ0 hγ1 μ θ).
  Local Notation n := (fsum (fun _ : X => 1)).

  Lemma gap_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1) (θ : forall s, A s -> R)
    : gap (softmax_update t reward acts ne γ hγ0 hγ1 μ η θ) ≤ gap θ - η / 2 * G θ.
  Proof.
    pose proof (softmax_step_improves t reward hr0 hr1 acts ne γ hγ0 hγ1 μ
                  (fun s => Rlt_le_incl _ _ (hμ s)) hμ1 θ) as h.
    unfold softmax_gap.
    set (J1 := softmax_objective t reward acts ne γ hγ0 hγ1 μ θ) in *.
    set (J2 := softmax_objective t reward acts ne γ hγ0 hγ1 μ
                 (softmax_update t reward acts ne γ hγ0 hγ1 μ η θ)) in *.
    set (C := fsum _) in *. set (GG := G θ) in *. clearbody J1 J2 C GG. linarith.
  Qed.

  (** At least one state, as [μ] sums to 1. *)
  Lemma states_ge_one `{ua : Univalence} (hμ1 : fsum μ = 1) : 1 ≤ n.
  Proof.
    refine (Rle_rewrite_l hμ1 (fsum_le _ _ (fun x => _))).
    exact (Rle_rewrite_r hμ1 (fsum_term_le μ (fun y => Rlt_le_incl _ _ (hμ y)) x)).
  Qed.

  Definition rate_coef `{lem : ExcludedMiddle} `{ua : Univalence}
      (m c : R) : R := η / 2 * (m * c * (m * c)) * (1 - γ) * / n.

  (** Mei et al.'s theorem 4, given the squared Łojasiewicz inequality
      with constant [m c] along the first [T] iterates. *)
  Theorem softmax_pseudo_rate_loj `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (θ1 : forall s, A s -> R) (m c : R) (hm : 0 < m)
    (hc : 0 < c) (hm1 : m ≤ 1) (hc1 : c ≤ 1) (T : nat)
    (hl : forall k, (k < T)%nat
          -> (gap (softmax_iter θ1 k) * ((1 - γ) * (m * c)))
             * (gap (softmax_iter θ1 k) * ((1 - γ) * (m * c)))
             ≤ n * G (softmax_iter θ1 k))
    : gap (softmax_iter θ1 T) * (1 + rate_coef m c * INR T) ≤ ι.
  Proof.
    pose proof (Rlt_minus_pos _ _ hγ1) as hg. pose proof (Rinv_pos _ hg) as hi.
    pose proof (states_ge_one hμ1) as hn1.
    assert (hn : 0 < n) by (pose proof Rlt_0_1; linarith).
    pose proof (Rinv_pos _ hn) as hin.
    assert (hin1 : / n ≤ 1).
    { pose proof (Rinv_le_contravar _ _ Rlt_0_1 hn1) as q. refine (Rle_rewrite_r _ q).
      cfield_paths. }
    set (r := 1 - γ) in *.
    assert (le1 : forall x y, 0 ≤ x -> x ≤ 1 -> 0 ≤ y -> y ≤ 1 -> 0 ≤ x * y /\ x * y ≤ 1).
    { intros x y x0 x1 y0 y1. split; [exact (Rmult_le_pos _ _ x0 y0) |].
      pose proof (Rmult_le_compat_r _ _ _ y0 x1) as k. rewrite Rmult_1_l in k. linarith. }
    assert (hrl : r ≤ 1) by (unfold r; clear - lem ua hγ0; linarith).
    assert (eη : η = r * r * r / 4) by reflexivity.
    assert (ea : rate_coef m c = η / 2 * (m * c * (m * c)) * r * / n) by reflexivity.
    assert (er : r = 1 - γ) by reflexivity.
    set (a := rate_coef m c) in *. clearbody r a.
    (* The coefficient lies in [[0, 1/2]]. *)
    assert (hmc : 0 ≤ m * c /\ m * c ≤ 1)
      by exact (le1 _ _ (Rlt_le_incl _ _ hm) hm1 (Rlt_le_incl _ _ hc) hc1).
    assert (hq : 0 ≤ m * c * (m * c) /\ m * c * (m * c) ≤ 1)
      by exact (le1 _ _ (fst hmc) (snd hmc) (fst hmc) (snd hmc)).
    assert (hqr : 0 ≤ m * c * (m * c) * r /\ m * c * (m * c) * r ≤ 1)
      by exact (le1 _ _ (fst hq) (snd hq) (Rlt_le_incl _ _ hg) hrl).
    assert (hw : 0 ≤ m * c * (m * c) * r * / n /\ m * c * (m * c) * r * / n ≤ 1)
      by exact (le1 _ _ (fst hqr) (snd hqr) (Rlt_le_incl _ _ hin) hin1).
    assert (hr2 : 0 ≤ r * r /\ r * r ≤ 1)
      by exact (le1 _ _ (Rlt_le_incl _ _ hg) hrl (Rlt_le_incl _ _ hg) hrl).
    assert (hr3 : 0 ≤ r * r * r /\ r * r * r ≤ 1)
      by exact (le1 _ _ (fst hr2) (snd hr2) (Rlt_le_incl _ _ hg) hrl).
    assert (h4 : 0 < / 4) by (apply Rinv_pos; pose proof Rlt_0_2; linarith).
    assert (hη : 0 ≤ η /\ η ≤ 1).
    { rewrite eη. split; [exact (Rmult_le_pos _ _ (fst hr3) (Rlt_le_incl _ _ h4)) |].
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h4) (snd hr3)) as k.
      clear - lem ua k. linarith. }
    assert (e2a : 2 * a = η * (m * c * (m * c) * r * / n)).
    { rewrite ea. cfield_paths. repeat split; positivity. }
    assert (ha0 : 0 ≤ a).
    { pose proof (Rmult_le_pos _ _ (fst hη) (fst hw)) as k. rewrite <- e2a in k.
      clear - lem ua k. linarith. }
    assert (ha1 : 2 * a ≤ 1).
    { rewrite e2a. pose proof (Rmult_le_compat_l _ _ _ (fst hη) (snd hw)) as k.
      rewrite Rmult_1_r in k. destruct hη as [_ k2]. clear - lem ua k k2. linarith. }
    (* The scaled gaps [δ_k = (1 - γ) δ(θ_k)] satisfy the recurrence. *)
    set (δ := fun k => r * gap (softmax_iter θ1 k)).
    assert (hδ : forall k, 0 ≤ δ k).
    { intros k. exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ hg)
        (fst (softmax_gap_bounds t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hμ1 hopt _))). }
    assert (h0 : δ O ≤ 1).
    { unfold δ.
      pose proof (snd (softmax_gap_bounds t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hμ1 hopt θ1))
        as k.
      rewrite <- er in k. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hg) k) as k'.
      rewrite (Rinv_l _ (Rlt_neq _ hg)) in k'. exact k'. }
    assert (hs : forall k, (k < T)%nat -> δ (S k) ≤ δ k - a * (δ k * δ k)).
    { intros k p. unfold δ.
      change (softmax_iter θ1 (S k))
        with (softmax_update t reward acts ne γ hγ0 hγ1 μ η (softmax_iter θ1 k)).
      pose proof (hl k p) as s2.
      set (θk := softmax_iter θ1 k) in *.
      pose proof (gap_step hμ1 θk) as s1.
      set (g0 := gap θk) in *.
      set (g1 := gap (softmax_update t reward acts ne γ hγ0 hγ1 μ η θk)) in *.
      set (GG := grad_sq t reward acts ne γ hγ0 hγ1 μ θk) in *.
      set (D := g0 * (r * (m * c)) * (g0 * (r * (m * c)))) in *.
      assert (s3 : D * / n ≤ GG).
      { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hin) s2) as q.
        refine (Rle_trans _ _ _ q (Rle_rewrite_r _ (Rle_refl _))).
        cfield_paths. repeat split; positivity. }
      assert (hrη : 0 ≤ r * (η / 2)).
      { apply Rmult_le_pos; [exact (Rlt_le_incl _ _ hg) |].
        exact (Rmult_le_pos _ _ (fst hη) (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))). }
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hg) s1) as q1.
      pose proof (Rmult_le_compat_l _ _ _ hrη s3) as q2.
      assert (e1 : r * (g0 - η / 2 * GG) ≤ r * g0 - r * (η / 2) * GG)
        by (refine (Rle_rewrite_r _ (Rle_refl _)); cring_paths).
      assert (e2 : r * g0 - r * (η / 2) * (D / n) ≤ r * g0 - a * (r * g0 * (r * g0))).
      { refine (Rle_rewrite_r _ (Rle_refl _)). rewrite ea. unfold D. cring_paths. }
      clearbody g0 g1 GG D. clear - lem ua q1 q2 e1 e2. linarith. }
    pose proof (quadratic_recurrence_rate a ha0 ha1 δ hδ h0 T hs) as k.
    unfold δ in k.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) k) as k'.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ k')).
    - transitivity ((/ r * r) * (gap (softmax_iter θ1 T) * (1 + a * INR T))); [cring_paths |].
      rewrite (Rinv_l_left r (Rlt_neq _ hg)). cring_paths.
    - cring_paths.
  Qed.

  (** Mei et al.'s theorem 4, given the lower bound [c] on the optimal
      actions' probabilities along the first [T] iterates. *)
  Theorem softmax_pseudo_rate `{lem : ExcludedMiddle} `{ua : Univalence}
      (hμ1 : fsum μ = 1)
      (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
      (θ1 : forall s, A s -> R) (m c : R) (hm : 0 < m) (hc : 0 < c)
    (hm1 : m ≤ 1) (hc1 : c ≤ 1) (hμm : forall x, m ≤ μ x) (T : nat)
    (hpc : forall k, (k < T)%nat -> forall x, c ≤ softmax_weight acts (softmax_iter θ1 k) x (σ x))
    : gap (softmax_iter θ1 T) * (1 + rate_coef m c * INR T) ≤ ι.
  Proof.
    apply (softmax_pseudo_rate_loj hμ1 hopt θ1 m c hm hc hm1 hc1 T). intros k p.
    exact (gap_sq_le t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hσ (softmax_iter θ1 k) m
             c hm hc hμm hμ1 hopt (hpc k p)).
  Qed.

End PseudoRate.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (σ : DecRule (A := A))
    (θ1 : forall s, A s -> R).

  (** Two iterates are two updates. *)
  Example softmax_iter_two `{lem : ExcludedMiddle} `{ua : Univalence}
    : softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 2
      = softmax_update t reward acts ne γ hγ0 hγ1 μ (step_size γ)
          (softmax_update t reward acts ne γ hγ0 hγ1 μ (step_size γ) θ1).
  Proof. reflexivity. Qed.

  (** At any step, one iterate is one update. *)
  Example softmax_iter_at_one `{lem : ExcludedMiddle} `{ua : Univalence} (η : R)
    : softmax_iter_at t reward acts ne γ hγ0 hγ1 μ η θ1 1
      = softmax_update t reward acts ne γ hγ0 hγ1 μ η θ1.
  Proof. reflexivity. Qed.

  (** With no start weight bound the coefficient is 0. *)
  Example rate_coef_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : rate_coef (X := X) γ 0 c = 0.
  Proof. unfold rate_coef. cring_paths. Qed.

End Examples.
