(** Exact softmax policy gradient on a bandit from scores that rank an
    optimal arm first, as uniform scores do. If [θ(b) ≤ θ(a⋆)] for every
    listed [b], then [π_θ(b) ≤ π_θ(a⋆)], and the update keeps [a⋆]
    first: the gradients differ by
    [g(a⋆) - g(b) = (π(a⋆) - π(b)) δ + π(b) (r(a⋆) - r(b)) ≥ 0], with
    [δ] the gap of [BanditAscent]. So along the iterates
    [K π_t(a⋆) ≥ Σ_b π_t(b) = 1] for [K] the number of listed arms, and
    [BanditAscent]'s pseudo-rate with [m = 1/K] gives
    [δ_T (K² + c T) ≤ K²] for any step [0 ≤ η ≤ 2], [c = η (1 - η/2)].
    At [η = 2/5], [c = 8/25] and [δ_T (T + 1) ≤ 5 K²]: the first bound
    of Mei et al.'s theorem 3, whose [t] is [T + 1]. Example: on a
    one-arm support the single arm ranks first and [K = 1].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods",
    arXiv 2005.06392v3, section 3.2.1, theorem 3's first bound (page 4),
    for the statement; its bound on the summed gaps is BanditRegret's;
    the ranking invariant replaces their proposition 2; nothing copied.

    Contents:
    1. The update keeps an optimal arm first
    2. The rate
    3. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import ListSumMap.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.MDP Require Import SoftmaxPolicy BanditSoftmax BanditAscent.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The update keeps an optimal arm first *)

Section Ranked.

  Context `{Funext} {B : Type} (l : list B) (ne : l <> nil) (r : B -> R)
    (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
    (η : R) (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar).

  Lemma bandit_pi_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (b : B) (hb : θ b ≤ θ astar)
    : bandit_pi l θ b ≤ bandit_pi l θ astar.
  Proof.
    unfold bandit_pi, softmax_weight.
    exact (Rmult_le_compat_r _ _ _
             (Rlt_le_incl _ _ (Rinv_pos _ (softmax_Z_pos (fun _ => l) (fun _ => ne) _ tt)))
             (exp_le _ _ hb)).
  Qed.

  Lemma bandit_update_ranks `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : B -> R) (hθ : forall b, InList b l -> θ b ≤ θ astar)
    : forall b, InList b l -> bandit_update l r η θ b ≤ bandit_update l r η θ astar.
  Proof.
    intros b i. unfold bandit_update, bandit_grad.
    pose proof (bandit_pi_le θ b (hθ b i)) as hπ.
    pose proof (bandit_pi_nonneg l ne θ b) as hπ0.
    pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt θ)) as hδ. unfold bandit_gap in hδ.
    assert (h1 : 0 ≤ (bandit_pi l θ astar - bandit_pi l θ b) * (r astar - bandit_value l r θ))
      by (refine (Rmult_le_pos _ _ _ hδ); linarith).
    assert (h2 : 0 ≤ bandit_pi l θ b * (r astar - r b))
      by (refine (Rmult_le_pos _ _ hπ0 _); pose proof (hopt b i); linarith).
    assert (hg : bandit_pi l θ b * (r b - bandit_value l r θ)
                 ≤ bandit_pi l θ astar * (r astar - bandit_value l r θ)).
    { assert (e : bandit_pi l θ astar * (r astar - bandit_value l r θ)
                  = bandit_pi l θ b * (r b - bandit_value l r θ)
                    + ((bandit_pi l θ astar - bandit_pi l θ b) * (r astar - bandit_value l r θ)
                       + bandit_pi l θ b * (r astar - r b))) by cring_paths.
      rewrite e. linarith. }
    pose proof (Rmult_le_compat_l _ _ _ hη0 hg). pose proof (hθ b i). linarith.
  Qed.

  Context (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar).

  Lemma bandit_iter_ranks `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
    : forall b, InList b l -> bandit_iter l r η θ1 t b ≤ bandit_iter l r η θ1 t astar.
  Proof.
    induction t as [| t IH]; [exact hθ1 |].
    exact (bandit_update_ranks (bandit_iter l r η θ1 t) IH).
  Qed.

  Let K : R := INR (length l).

  Lemma bandit_iter_pi_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) : 1 ≤ K * bandit_pi l (bandit_iter l r η θ1 t) astar.
  Proof.
    rewrite <- (bandit_pi_sum l ne (bandit_iter l r η θ1 t)).
    refine (Rle_rewrite_r _ (list_sum_map_le _ (fun _ => bandit_pi l (bandit_iter l r η θ1 t) astar) l
              (fun b i => bandit_pi_le _ b (bandit_iter_ranks t b i)))).
    refine (list_sum_map_const _ l @ _).
    unfold K. rewrite INR_of_nat. reflexivity.
  Qed.

  Lemma bandit_arms_ge_one `{lem : ExcludedMiddle} `{ua : Univalence} : 1 ≤ K.
  Proof.
    pose proof (bandit_iter_pi_lower O) as h0.
    pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg (length l))
                  (bandit_pi_le_one l ne (bandit_iter l r η θ1 O) astar ia)) as h1.
    change (INR (length l)) with K in h1. assert (e : K * 1 = K) by cring_paths.
    rewrite e in h1. clearbody K. linarith.
  Qed.

  (** So [1/K] is a lower bound of the optimal arm's weight at every step. *)
  Lemma bandit_iter_pi_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : nat) : / K ≤ bandit_pi l (bandit_iter l r η θ1 s) astar.
  Proof.
    pose proof bandit_arms_ge_one as hK.
    assert (hKp : 0 < K) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hKp)) (bandit_iter_pi_lower s))
      as q.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ q)); cfield_paths; repeat split; positivity.
  Qed.

  (** * 2. The rate *)

  (** The first bound of Mei et al.'s theorem 3, for any step [0 ≤ η ≤ 2]:
      [δ_T ≤ K² / (K² + c T)]. *)
  Theorem bandit_rate_ranked `{lem : ExcludedMiddle} `{ua : Univalence} (T : nat)
    : bandit_gap l r astar (bandit_iter l r η θ1 T) * (K * K + ascent_coef η * INR T) ≤ K * K.
  Proof.
    pose proof bandit_arms_ge_one as hK.
    assert (hKp : 0 < K) by linarith.
    assert (hm0 : 0 ≤ / K) by exact (Rlt_le_incl _ _ (Rinv_pos _ hKp)).
    assert (eK : / K * K = 1) by (cfield_paths; repeat split; positivity).
    assert (hm1 : / K ≤ 1).
    { pose proof (Rmult_le_compat_l _ _ _ hm0 hK) as q. rewrite eK in q.
      assert (e : / K * 1 = / K) by cring_paths. rewrite e in q. exact q. }
    pose proof (bandit_pseudo_rate l ne r hr0 hr1 η hη0 hη2 astar ia hopt θ1 (/ K) hm0 hm1 T
                  (fun s _ => bandit_iter_pi_inv s)) as h.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr K) h) as q.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ q)).
    - cfield_paths. repeat split; positivity.
    - cring_paths.
  Qed.

End Ranked.

(** At Mei et al.'s step [η = 2/5], [c = 8/25] and
    [δ_T (T + 1) ≤ 5 K²]: the first bound of their theorem 3, whose [t]
    is [T + 1]. *)
Corollary bandit_rate_mei `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {B : Type} (l : list B) (ne : l <> nil)
  (r : B -> R) (hr0 : forall b, InList b l -> 0 ≤ r b) (hr1 : forall b, InList b l -> r b ≤ 1)
  (astar : B) (ia : InList astar l) (hopt : forall b, InList b l -> r b ≤ r astar)
  (θ1 : B -> R) (hθ1 : forall b, InList b l -> θ1 b ≤ θ1 astar) (T : nat)
  : bandit_gap l r astar (bandit_iter l r (2 / 5) θ1 T) * INR (S T)
    ≤ 5 * (INR (length l) * INR (length l)).
Proof.
  assert (hη0 : 0 ≤ 2 / 5) by linarith.
  assert (hη2 : 2 / 5 ≤ 2) by linarith.
  pose proof (bandit_rate_ranked l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1 T) as h.
  pose proof (bandit_arms_ge_one l ne r hr0 hr1 _ hη0 hη2 astar ia hopt θ1 hθ1) as hK.
  pose proof (fst (bandit_gap_bounds l ne r hr0 hr1 astar ia hopt
                     (bandit_iter l r (2 / 5) θ1 T))) as hg.
  change (INR T.+1) with (1 + INR T). unfold ascent_coef in h.
  set (g := bandit_gap l r astar (bandit_iter l r (2 / 5) θ1 T)) in *.
  set (K := INR (length l)) in *. set (t := INR T) in *.
  assert (hKK : K ≤ K * K).
  { pose proof (Rmult_le_compat_l _ _ _ (INR_nonneg (length l)) hK) as q.
    change (INR (length l)) with K in q.
    assert (e : K * 1 = K) by cring_paths. rewrite e in q. exact q. }
  assert (hc : 0 ≤ g * (K * K - 2 / 5 * (1 - 2 / 5 / 2))).
  { refine (Rmult_le_pos _ _ hg _). clearbody K. linarith. }
  assert (e : g * (K * K + 2 / 5 * (1 - 2 / 5 / 2) * t)
              = 2 / 5 * (1 - 2 / 5 / 2) * (g * (1 + t))
                + g * (K * K - 2 / 5 * (1 - 2 / 5 / 2))) by cring_paths.
  rewrite e in h. clearbody g K t. linarith.
Qed.

(** * 3. Examples *)

Section Examples.

  Context {B : Type} (b : B) (θ : B -> R).

  Example bandit_one_ranked : forall a, InList a [b] -> θ a ≤ θ b.
  Proof. intros a [e | []]. destruct e. exact (Rle_refl _). Qed.

  Example bandit_one_arm `{ua : Univalence} : INR (length [b]) = 1.
  Proof. change (1 + 0 = 1). cring_paths. Qed.

End Examples.
