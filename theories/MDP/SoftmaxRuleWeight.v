(** The optimal action's weight is bounded below along exact softmax
    policy gradient on an MDP, so Mei et al.'s [O(1/t)] rate holds from
    any start. Take rewards in [[0, 1]], start weights [μ > 0] at every
    state summing to 1, any start [θ₁], and a rule [σ] on the listed
    actions that no listed action improves on and that is the only
    listed action attaining its value: a listed [a] with
    [Q^σ(x, a) = V^σ(x)] is [σ(x)], as the gap [Δ*(s) > 0] in Mei et
    al.'s proof of lemma 9 requires. By SoftmaxOptimal the limit
    value is [V^σ], so an action of limit advantage 0 is [σ(x)], and
    by SoftmaxVanish the actions of limit advantage 0 carry weight
    tending to 1: from some time on [π_k(σ(x) | x) ≥ 1/(2 n_x)] for
    [n_x] listed actions. The earlier weights are positive, so each
    state has a positive lower bound [c_x] over all times, and
    [c = 1/(1 + Σ_x 1/c_x)] bounds them all (lemma 9). SoftmaxRate's
    pseudo-rate then holds with this [c] at every [T] (theorem 4).
    Mei et al. prove lemma 9 through regions the iterates do not leave;
    the asymptotic convergence of theorem 5.1 makes them unnecessary.
    Example: a constant positive function on [Unit] has a positive
    lower bound.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 9 and theorem 4 (page 6; lemma 9 proved on
    pages 30 to 33); nothing copied.

    Contents:
    1. Actions of limit advantage 0
    2. The rule's weight from some time on
    3. A lower bound at all times and states (lemma 9)
    4. The rate from any start (theorem 4)
    5. Examples

    Layer: MDP.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  OrderedRing Group CRingTactic CFieldTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSumMap FiniteSum
  FiniteSumRing.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Archimedean MinMax Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.MDP Require Import Pmf Mdp BellmanOptimal SoftmaxPolicy
  SoftmaxStep SoftmaxRate SoftmaxGap SoftmaxLimits SoftmaxVanish SoftmaxScores
  SoftmaxOptimal BanditLists.
Local Open Scope hierarchy_scope.

(** A positive function on a finite type has a positive lower bound at
    most 1: [1/(1 + Σ_x 1/c_x)]. *)
Lemma finite_pos_lower `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type} `{Finite X} (c : X -> R) (h : forall x, 0 < c x)
  : {b : R & ((0 < b) * (b ≤ 1) * (forall x, b ≤ c x))%type}.
Proof.
  set (S := fsum (fun x => / c x)).
  assert (hS : 0 ≤ S) by exact (fsum_nonneg _ (fun x => Rlt_le_incl _ _ (Rinv_pos _ (h x)))).
  assert (h1 : 0 < 1 + S) by (pose proof Rlt_0_1; linarith).
  exists (/ (1 + S)). refine ((Rinv_pos _ h1, _), _).
  - pose proof (Rinv_le_contravar _ _ Rlt_0_1 (ltac:(linarith) : 1 ≤ 1 + S)) as q.
    refine (Rle_rewrite_r _ q). cfield_paths.
  - intros x. pose proof (fsum_term_le (fun x => / c x)
                            (fun x => Rlt_le_incl _ _ (Rinv_pos _ (h x))) x) as q.
    assert (q' : / c x ≤ 1 + S) by (change (/ c x ≤ S) in q; linarith).
    refine (Rle_rewrite_r _ (Rinv_le_contravar _ _ (Rinv_pos _ (h x)) q')).
    cfield_paths. repeat split; positivity.
Qed.

Section RuleWeight.

  Context {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (hr0 : forall s a y, 0 ≤ reward s a y) (hr1 : forall s a y, reward s a y ≤ 1)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R) (hμ0 : forall s, 0 ≤ μ s)
    (hμ : forall s, 0 < μ s) (θ1 : forall s, A s -> R)
    (σ : DecRule (A := A)) (hσ : forall s, InList (σ s) (acts s)).

  Local Notation η := (step_size γ).
  Local Notation hη0 := (step_size_pos γ hγ0 hγ1).
  Local Notation hη1 := (Rle_refl (step_size γ)).
  Local Notation th k := (softmax_iter t reward acts ne γ hγ0 hγ1 μ θ1 k).
  Local Notation p k := (softmax_weight acts (th k)).
  Local Notation Al hμ1 := (adv_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).
  Local Notation ind hμ1 := (adv_zero_ind t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1).

  (** * 1. Actions of limit advantage 0 *)

  Lemma adv_zero_rule `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1)
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    (huniq : forall x a, InList a (acts x)
                         -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                            = ltv t reward σ γ hγ0 hγ1 x -> a = σ x)
    (x : X) (a : A x) (i : InList a (acts x)) (h : (Al hμ1) x a = 0) : a = σ x.
  Proof.
    apply (huniq x a i).
    assert (e : value_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1
                = ltv t reward σ γ hγ0 hγ1).
    { apply path_forall. intros y.
      exact (value_lim_rule t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 hμ η hη0 θ1 hμ1 hη1 σ hσ
          hopt y). }
    rewrite <- e, <- (q_lim_act t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1 hμ1 hη1 x a).
    unfold adv_lim in h. exact (group_eq_of_op_inv (op := plus) _ _ h).
  Qed.

  (** * 2. The rule's weight from some time on *)

  Theorem rule_weight_eventually `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1)
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    (huniq : forall x a, InList a (acts x)
                         -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                            = ltv t reward σ γ hγ0 hγ1 x -> a = σ x)
    (x : X)
    : merely {K : nat & forall k, (K <= k)%nat
                         -> / (2 * INR (length (acts x))) ≤ p k x (σ x)}.
  Proof.
    pose proof (list_length_ge_one (acts x) (ne x)) as hn.
    pose proof (Rhalf_pos _ Rlt_0_1) as h2.
    refine (Trunc_functor (-1) _ (zero_share_lim t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0
        θ1 hμ1 hη1
                                    x (hμ x) _ h2)).
    intros [K hK]. exists K. intros k hk.
    pose proof (fst (Rdist_lt_bounds _ _ _ (hK k hk))) as b.
    assert (hl : forall a, InList a (acts x) -> ind hμ1 x a * p k x a ≤ p k x (σ x)).
    { intros a i. destruct (adv_zero_cases t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ0 η hη0 θ1
        hμ1 hη1 x a)
        as [[e z] | [e _]]; rewrite e.
      - destruct (adv_zero_rule hμ1 hopt huniq x a i z). refine (Rle_rewrite_l _ (Rle_refl _)). cring_paths.
      - assert (e0 : 0 * p k x a = 0) by cring_paths. rewrite e0.
        exact (softmax_nonneg acts ne (th k) x (σ x)). }
    pose proof (list_sum_map_le_const _ _ (acts x) hl) as hs. rewrite <- INR_of_nat in hs.
    assert (hn0 : 0 < 2 * INR (length (acts x))) by linarith.
    assert (h1 : 1 ≤ 2 * (INR (length (acts x)) * p k x (σ x))) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hn0)) h1) as h3.
    refine (Rle_trans _ _ _ (Rle_rewrite_l _ (Rle_refl _))
              (Rle_trans _ _ _ h3 (Rle_rewrite_l _ (Rle_refl _)))).
    - cring_paths.
    - cfield_paths. assert (hn1 : 0 < INR (length (acts x))) by linarith.
      repeat split; apply Rlt_neq; first [assumption | linarith].
  Qed.

  (** * 3. A lower bound at all times and states (lemma 9) *)

  Lemma rule_weight_state `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1)
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    (huniq : forall x a, InList a (acts x)
                         -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                            = ltv t reward σ γ hγ0 hγ1 x -> a = σ x)
    (x : X)
    : merely {c : R & ((0 < c) * (forall k, c ≤ p k x (σ x)))%type}.
  Proof.
    pose proof (list_length_ge_one (acts x) (ne x)) as hn.
    assert (hn0 : 0 < 2 * INR (length (acts x))) by linarith.
    refine (Trunc_functor (-1) _ (rule_weight_eventually hμ1 hopt huniq x)). intros [K hK].
    destruct (nat_pos_lower (fun k => p k x (σ x))
                (fun k => weight_pos t reward acts ne γ hγ0 hγ1 μ η θ1 k x (σ x)) K) as [e [he hk]].
    exists (Rmin e (/ (2 * INR (length (acts x))))). split.
    - exact (Rmin_pos _ _ he (Rinv_pos _ hn0)).
    - intros k. destruct (leq_dichotomy k K) as [l | l].
      + exact (Rle_trans _ _ _ (Rmin_l _ _) (hk k l)).
      + exact (Rle_trans _ _ _ (Rmin_r _ _) (hK k (leq_succ_l l))).
  Qed.

  Theorem rule_weight_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1)
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    (huniq : forall x a, InList a (acts x)
                         -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                            = ltv t reward σ γ hγ0 hγ1 x -> a = σ x)
    : merely {c : R & ((0 < c) * (c ≤ 1) * (forall k x, c ≤ p k x (σ x)))%type}.
  Proof.
    refine (Trunc_functor (-1) _ (finite_choice _ (fun _ => tt) (rule_weight_state hμ1 hopt huniq))). intros g.
    destruct (finite_pos_lower (fun x => (g x).1) (fun x => fst (g x).2)) as [c [[hc hc1] hb]].
    exists c. refine ((hc, hc1), _). intros k x. exact (Rle_trans _ _ _ (hb x) (snd (g x).2 k)).
  Qed.

  (** * 4. The rate from any start (theorem 4) *)

  Theorem softmax_rate_any `{lem : ExcludedMiddle} `{ua : Univalence}
    (hμ1 : fsum μ = 1)
    (hopt : forall x a, InList a (acts x)
                        -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                           ≤ ltv t reward σ γ hγ0 hγ1 x)
    (huniq : forall x a, InList a (acts x)
                         -> act_value t reward γ (ltv t reward σ γ hγ0 hγ1) x a
                            = ltv t reward σ γ hγ0 hγ1 x -> a = σ x)
    (m : R) (hm : 0 < m) (hm1 : m ≤ 1) (hμm : forall x, m ≤ μ x)
    : merely {c : R & prod (0 < c)
                       (forall T, softmax_gap t reward acts ne γ hγ0 hγ1 μ σ (th T)
                                  * (1 + rate_coef γ m c * INR T) ≤ / (1 - γ))}.
  Proof.
    refine (Trunc_functor (-1) _ (rule_weight_lower hμ1 hopt huniq)). intros [c [[hc hc1] hb]].
    exists c. split; [exact hc |]. intros T.
    exact (softmax_pseudo_rate t reward hr0 hr1 acts ne γ hγ0 hγ1 μ hμ σ hσ hμ1 hopt θ1 m c hm hc
             hm1 hc1 hμm T (fun k _ x => hb k x)).
  Qed.

End RuleWeight.

(** * 5. Examples *)

Example finite_pos_lower_unit `{lem : ExcludedMiddle} `{ua : Univalence}
  : 0 < (finite_pos_lower (X := Unit) (fun _ => 1) (fun _ => Rlt_0_1)).1.
Proof. exact (fst (fst (finite_pos_lower (X := Unit) (fun _ => 1) (fun _ => Rlt_0_1)).2)). Qed.
