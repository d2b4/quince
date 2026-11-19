(** Softmax policies and their policy gradient. For scores [θ(s, a)] on
    a nonempty listed support, the softmax policy weighs [a] at [s] by
    [π_θ(a | s) = exp θ(s, a) / Σ_b exp θ(s, b)]. Along the line
    [θ + v d] in the scores, its weights are differentiable, with
    derivative [π(a | s) (d(s, a) - Σ_b π(b | s) d(s, b))] at [v = u],
    the reciprocal of the normaliser being [exp (- ln Z)]. So by the
    policy gradient theorem the value of the softmax policy at [s] has
    derivative [Σ γⁿ E_{Pⁿ(s)} Σ_a π(a | x) d(x, a) A(x, a)] along [d],
    where [A(x, a) = Q(x, a) - V(x)] is the advantage: the centring of
    [d] against [π] moves to the Q-values, as the policy averages them
    to [V]. Taking [d] the indicator of one state-action pair gives the
    partial derivative in that score,
    [Σ γⁿ E_{Pⁿ(s)} 1{x = s'} π(a' | s') A(s', a')]. Example: on a
    one-action support the softmax weight is 1.

    Original, following Agarwal, Kakade, Lee and Mahajan, "On the theory
    of policy gradient methods: optimality, approximation, and
    distribution shift", arXiv 1908.00261v5, lemma C.1 (page 59), and
    Mei, Xiao, Szepesvári and Schuurmans, "On the global convergence
    rates of softmax policy gradient methods", arXiv 2005.06392v3,
    lemma 1 (page 3), for the softmax policy gradient, here along a
    direction [d] and from a start state rather than in one score and
    from start weights; nothing copied.

    Contents:
    1. Softmax weights
    2. Their derivative along a line of scores
    3. The softmax policy gradient
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic.
From Quince.Combinatorics Require Import FiniteTypes ListSum ListSumMap.
From Quince.Reals Require Import Axioms Ring Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Reals Require Import Positivity.
From Quince.Analysis Require Import Exp Ln Derivatives ExpDerivative
  LnDerivative LimitFiniteSum.
From Quince.MDP Require Import Pmf BellmanResidual StochasticPolicy
  PolicyGradient.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Softmax weights *)

Lemma list_sum_exp_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    {B : Type} (l : list B) (f : B -> R) (ne : l <> nil)
  : 0 < list_sum (list_map (fun b => exp (f b)) l).
Proof.
  destruct l as [| b l]; [exact (Empty_rec (ne idpath)) |].
  assert (h : 0 ≤ list_sum (list_map (fun b => exp (f b)) l)).
  { clear ne. induction l as [| c l IH]; [exact (Rle_refl _) |].
    change (0 ≤ exp (f c) + list_sum (list_map (fun b => exp (f b)) l)).
    pose proof (exp_pos (f c)). linarith. }
  change (0 < exp (f b) + list_sum (list_map (fun b => exp (f b)) l)).
  pose proof (exp_pos (f b)). linarith.
Qed.

Section Softmax.

  Context {X : Type} {A : X -> Type} (acts : forall s, list (A s)) (ne : forall s, acts s <> nil).

  Definition softmax_Z `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) (s : X) : R
    := list_sum (list_map (fun b => exp (θ s b)) (acts s)).

  Lemma softmax_Z_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) (s : X) : 0 < softmax_Z θ s.
  Proof. exact (list_sum_exp_pos _ _ (ne s)). Qed.

  Definition softmax_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) (s : X) (a : A s) : R
    := exp (θ s a) * / softmax_Z θ s.

  Lemma softmax_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) (s : X) (a : A s) : 0 ≤ softmax_weight θ s a.
  Proof.
    exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (exp_pos _) (Rinv_pos _ (softmax_Z_pos θ s)))).
  Qed.

  Lemma softmax_sum `{lem : ExcludedMiddle} `{ua : Univalence} (θ : forall s, A s -> R) (s : X)
    : list_sum (list_map (softmax_weight θ s) (acts s)) = 1.
  Proof.
    unfold softmax_weight.
    transitivity (list_sum (list_map (fun b => / softmax_Z θ s * exp (θ s b)) (acts s))).
    - apply list_sum_map_ext. intros b _. cring_paths.
    - rewrite list_sum_map_mult_l.
      exact (Rinv_l_left (softmax_Z θ s) (Rlt_neq _ (softmax_Z_pos θ s))).
  Qed.

  Definition softmax `{lem : ExcludedMiddle} `{ua : Univalence}
      (θ : forall s, A s -> R) : ListPolicy acts
    := {| lp_weight := softmax_weight θ ; lp_nonneg := softmax_nonneg θ ;
          lp_sum := softmax_sum θ |}.

  (** * 2. Their derivative along a line of scores *)

  Context (θ d : forall s, A s -> R).

  Definition line (v : R) (s : X) (a : A s) : R := θ s a + v * d s a.

  Lemma derivable_line `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (a : A s) (u : R)
    : derivable_pt_lim (fun v => line v s a) u (d s a).
  Proof.
    refine (derivable_pt_lim_ext (fun v => θ s a + d s a * v) _ u _ (fun v => _) _).
    - unfold line. cring_paths.
    - refine (transport (derivable_pt_lim _ u) _
                (derivable_pt_lim_plus _ _ u _ _ (derivable_pt_lim_const _ u)
                   (derivable_pt_lim_scal (d s a) _ u _ (derivable_pt_lim_id u)))).
      cring_paths.
  Qed.

  Lemma derivable_softmax_Z `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (u : R)
    : derivable_pt_lim (fun v => softmax_Z (line v) s) u
        (list_sum (list_map (fun b => exp (line u s b) * d s b) (acts s))).
  Proof.
    exact (derivable_pt_lim_list_sum _ (fun b v => exp (line v s b)) _ u
             (fun b => derivable_pt_lim_exp_comp _ u _ (derivable_line s b u))).
  Qed.

  (** The weights' derivative: [π(a | s) (d(s, a) - Σ_b π(b | s) d(s, b))]. *)
  Theorem derivable_softmax `{lem : ExcludedMiddle} `{ua : Univalence} (s : X) (a : A s) (u : R)
    : derivable_pt_lim (fun v => softmax_weight (line v) s a) u
        (softmax_weight (line u) s a
         * (d s a - list_sum (list_map (fun b => softmax_weight (line u) s b * d s b) (acts s)))).
  Proof.
    pose proof (softmax_Z_pos (line u) s) as hZ.
    assert (inv : forall v, / softmax_Z (line v) s = exp (- ln (softmax_Z (line v) s))).
    { intros v. rewrite exp_Ropp, exp_ln; [reflexivity | exact (softmax_Z_pos _ s)]. }
    pose proof (derivable_pt_lim_exp_comp _ u _
                  (derivable_pt_lim_opp _ u _
                     (derivable_pt_lim_ln_comp _ u _ hZ (derivable_softmax_Z s u)))) as dinv.
    rewrite <- inv in dinv.
    pose proof (derivable_pt_lim_mult _ _ u _ _
                  (derivable_pt_lim_exp_comp _ u _ (derivable_line s a u)) dinv) as dm.
    refine (derivable_pt_lim_ext _ _ u _ (fun v => ap (fun z => _ * z) (inv v)^) _).
    refine (transport (derivable_pt_lim _ u) _ dm).
    unfold softmax_weight. rewrite <- inv.
    assert (e : list_sum (list_map (fun b => exp (line u s b) / softmax_Z (line u) s * d s b)
                            (acts s))
                = / softmax_Z (line u) s
                  * list_sum (list_map (fun b => exp (line u s b) * d s b) (acts s))).
    { rewrite <- list_sum_map_mult_l. apply list_sum_map_ext. intros b _. cring_paths. }
    rewrite e. cring_paths.
  Qed.

End Softmax.

(** Each needs the context's proof that no list of actions is empty. *)
#[export] Hint Extern 1 (lt zero (softmax_Z _ _ _)) =>
  solve [simple apply softmax_Z_pos; assumption] : positivity.
#[export] Hint Extern 1 (le zero (softmax_weight _ _ _ _)) =>
  solve [simple apply softmax_nonneg; assumption] : positivity.

Example positivity_softmax `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} {A : X -> Type} (acts : forall s, list (A s))
  (ne : forall s, acts s <> nil) (θ : forall s, A s -> R) (s : X) (a : A s)
  : 0 ≤ softmax_weight acts θ s a / softmax_Z acts θ s.
Proof. positivity. Qed.

(** * 3. The softmax policy gradient *)

Section SoftmaxGradient.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (acts : forall s, list (A s))
    (ne : forall s, acts s <> nil) (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (θ d : forall s, A s -> R) (u : R).

  Local Notation pol v := (softmax acts ne (line θ d v)).
  Local Notation p := (softmax_weight acts (line θ d u)).
  Local Notation V v := (pol_value t reward acts (pol v) γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts (pol u) γ hγ0 hγ1).

  Definition softmax_advantage `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : X) (a : A x) : R := Q x a - V u x.

  Theorem softmax_policy_gradient `{lem : ExcludedMiddle} `{ua : Univalence} (s : X)
    : derivable_pt_lim (fun v => V v s) u
        (disc_expect (pol_kernel t acts (pol u)) γ hγ0 hγ1 pol_rule s
           (fun x => list_sum (list_map (fun a => p x a * d x a * softmax_advantage x a) (acts x)))).
  Proof.
    pose proof (policy_gradient t reward acts γ hγ0 hγ1 (fun v => pol v) u _
                  (fun x a => derivable_softmax acts ne θ d x a u) s) as g.
    refine (transport (derivable_pt_lim _ u) _ g).
    apply disc_expect_ext. intros x. unfold pg_integrand, softmax_advantage.
    set (db := list_sum (list_map (fun b : A x => p x b * d x b) (acts x))).
    transitivity (list_sum (list_map (fun a => p x a * d x a * Q x a - db * (p x a * Q x a))
                              (acts x)));
      [apply list_sum_map_ext; intros a _; cring_paths |].
    transitivity (list_sum (list_map (fun a => p x a * d x a * Q x a - V u x * (p x a * d x a))
                              (acts x)));
      [| apply list_sum_map_ext; intros a _; cring_paths].
    rewrite !list_sum_map_minus, !list_sum_map_mult_l.
    rewrite (pol_value_bellman t reward acts (pol u) γ hγ0 hγ1 x).
    change (lp_weight acts (pol u)) with p.
    change (list_sum (list_map (fun b : A x => p x b * d x b) (acts x))) with db. cring_paths.
  Qed.

End SoftmaxGradient.

(** * 4. Examples *)

(** On a one-action support the softmax weight is 1. *)
Example softmax_one `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} {A : X -> Type} (a0 : forall s, A s) (θ : forall s, A s -> R)
  (s : X)
  : softmax_weight (fun s => a0 s :: nil) θ s (a0 s) = 1.
Proof.
  unfold softmax_weight, softmax_Z. change (exp (θ s (a0 s)) * / (exp (θ s (a0 s)) + 0) = 1).
  assert (e : exp (θ s (a0 s)) + 0 = exp (θ s (a0 s))) by cring_paths. rewrite e.
  exact (Rinv_l _ (Rlt_neq _ (exp_pos _))).
Qed.

Example line_at_zero `{ua : Univalence}
    {X : Type} {A : X -> Type} (θ d : forall s, A s -> R) (s : X) (a : A s)
  : line θ d 0 s a = θ s a.
Proof. unfold line. cring_paths. Qed.
