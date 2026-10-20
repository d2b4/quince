(** The gradient of the softmax value of an MDP. Take start weights [μ ≥ 0] summing
    to 1 and the objective [V_θ(μ) = Σ_s μ(s) V_θ(s)]. Write
    [N(x) = Σ_s μ(s) Σ γⁿ P_θⁿ(s, x)] for the discounted visits to [x]
    from [μ]. The gradient has coordinates
    [g(x, a) = N(x) π_θ(a | x) A_θ(x, a)] on the listed actions, and its
    pairing [Σ_x Σ_a g(x, a) u(x, a)] with any direction [u] is the
    derivative of [V_θ(μ)] along [u] ([grad_pairing]), as a discounted
    expectation is a sum over the states of the visits. With repeated
    listings an action's coordinate is counted once per listing, as in
    the bandit of BanditAscent. The visits to [x] are at least [μ(x)]
    ([visits_ge_start]).
    Examples: with
    a single listed action at every state the gradient is 0; from the
    start weights [0] the objective, the visits and the gradient are 0.

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods", arXiv
    2005.06392v3, lemma 1 (page 6); nothing copied.

    Contents:
    1. Discounted expectations as sums over the visits
    2. The gradient and its pairing with a direction
    3. Examples

    Layer: MDP.
    Dependencies: SoftmaxDirection, SoftmaxPolicy, SoftmaxPartial,
    BanditSoftmax, StochasticPolicy, BellmanResidual, Mdp, Pmf;
    Combinatorics ListSum, ListSumMap, FiniteSum, FiniteSumRing; Reals Axioms, Ring,
    Order, Inequalities, Abs, AbsTriangle; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Ring, OrderedRing, OrderedField; HoTT Basics, Types, Truncations, Spaces.List,
    Spaces.Finite, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Finite.Fin
  Spaces.Finite.Finite ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf Mdp BellmanResidual StochasticPolicy SoftmaxPolicy
  SoftmaxPartial BanditSoftmax SoftmaxDirection.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** * 1. Discounted expectations as sums over the visits *)

Lemma list_sum_map_nonneg {B : Type} (l : list B) (f : B -> R) (h : forall b, 0 ≤ f b)
  : 0 ≤ list_sum (list_map f l).
Proof.
  induction l as [| b l IH]; [exact (Rle_refl 0) |].
  change (0 ≤ f b + list_sum (list_map f l)). pose proof (h b). linarith.
Qed.

Section Visits.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)).

  Local Notation D := (disc_expect t γ hγ0 hγ1 σ).

  Lemma disc_expect_sum_fin (n : nat) (F : Fin n -> X -> R) (s : X)
    : D s (fun x => sum_fin n (fun k => F k x)) = sum_fin n (fun k => D s (F k)).
  Proof.
    induction n as [| n IH].
    - change (D s (fun _ => 0) = 0).
      transitivity (D s (fun _ => 0 * 0)); [apply disc_expect_ext; intros x; ring_paths |].
      rewrite (disc_expect_scal t γ hγ0 hγ1 σ s 0 (fun _ => 0)). ring_paths.
    - change (D s (fun x => sum_fin n (fun k => F (inl k) x) + F (inr tt) x)
              = sum_fin n (fun k => D s (F (inl k))) + D s (F (inr tt))).
      rewrite disc_expect_plus, (IH (fun k => F (inl k))). reflexivity.
  Qed.

  Lemma disc_expect_fsum {Y : Type} `{Finite Y} (F : Y -> X -> R) (s : X)
    : D s (fun x => fsum (fun y => F y x)) = fsum (fun y => D s (F y)).
  Proof.
    pose proof (merely_equiv_fin Y) as e. strip_truncations.
    rewrite (fsum_enum _ e (fun y => D s (F y))).
    refine (disc_expect_ext t γ hγ0 hγ1 σ s _ _ (fun x => fsum_enum _ e (fun y => F y x)) @ _).
    exact (disc_expect_sum_fin _ (fun k => F (e^-1 k)) s).
  Qed.

  (** A discounted expectation is the sum over the states of the
      function against the visits. *)
  Theorem disc_expect_visits (f : X -> R) (s : X)
    : D s f = fsum (fun x => f x * D s (fun y => if dec_paths x y then 1 else 0)).
  Proof.
    transitivity (D s (fun y => fsum (fun x => f x * (if dec_paths x y then 1 else 0)))).
    { apply disc_expect_ext. intros y. symmetry.
      transitivity (f y * (if dec_paths y y then 1 else 0)).
      - refine (fsum_single (fun x => f x * (if dec_paths x y then 1 else 0)) y (fun x nx => _)).
        destruct (dec_paths x y) as [q | _]; [destruct (nx q) | ring_paths].
      - destruct (dec_paths y y) as [_ | q]; [ring_paths | destruct (q idpath)]. }
    rewrite (disc_expect_fsum (fun x y => f x * (if dec_paths x y then 1 else 0)) s).
    apply fsum_ext. intros x. exact (disc_expect_scal t γ hγ0 hγ1 σ s (f x) _).
  Qed.

End Visits.

(** * 2. The gradient and its pairing with a direction *)

Section Gradient.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : X -> R).

  (** The objective: the value of the scores [θ] from [μ]. *)
  Definition softmax_objective (θ : forall s, A s -> R) : R
    := fsum (fun s => μ s * pol_value t reward acts (softmax acts ne θ) γ hγ0 hγ1 s).

  Context (θ : forall s, A s -> R).

  Local Notation pol := (softmax acts ne θ).
  Local Notation p := (softmax_weight acts θ).
  Local Notation V := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation Dθ := (disc_expect (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule).

  (** The discounted visits to [x] from [μ]. *)
  Definition softmax_visits (x : X) : R
    := fsum (fun s => μ s * Dθ s (fun y => if dec_paths x y then 1 else 0)).

  (** The visits to [x] are at least its start weight. *)
  Lemma visits_ge_start (hμ0 : forall s, 0 ≤ μ s) (x : X) : μ x ≤ softmax_visits x.
  Proof.
    unfold softmax_visits.
    set (f := fun y => if dec_paths x y then 1 else 0).
    assert (hf : forall y, 0 ≤ f y).
    { intros y. unfold f. destruct (dec_paths x y); linarith. }
    assert (hD : forall s, f s ≤ Dθ s f).
    { intros s. exact (disc_expect_ge_start _ γ hγ0 hγ1 _ s f hf). }
    refine (Rle_trans _ _ _ _ (fsum_term_le _ (fun s => Rmult_le_pos _ _ (hμ0 s)
                                                 (Rle_trans _ _ _ (hf s) (hD s))) x)).
    refine (Rle_trans _ _ _ _ (Rmult_le_compat_l _ _ _ (hμ0 x) (hD x))).
    unfold f. destruct (dec_paths x x) as [_ | n]; [| destruct (n idpath)].
    refine (Rle_rewrite_r _ (Rle_refl _)). ring_paths.
  Qed.

  Definition softmax_grad (x : X) (a : A x) : R := softmax_visits x * (p x a * (Q x a - V x)).

  Definition grad_sq : R
    := fsum (fun x => list_sum (list_map (fun a => softmax_grad x a * softmax_grad x a) (acts x))).

  (** The pairing of the gradient with [u] is the derivative of the
      objective along [u], [Σ_s μ(s) D_θ(s) (softmax_dir u)]. *)
  Theorem grad_pairing (u : forall s, A s -> R)
    : fsum (fun s => μ s * Dθ s (softmax_dir t reward acts ne γ hγ0 hγ1 θ u))
      = fsum (fun x => list_sum (list_map (fun a => softmax_grad x a * u x a) (acts x))).
  Proof.
    set (dir := softmax_dir t reward acts ne γ hγ0 hγ1 θ u).
    transitivity (fsum (fun s => fsum (fun x => μ s * (dir x
                    * Dθ s (fun y => if dec_paths x y then 1 else 0))))).
    { apply fsum_ext. intros s. rewrite disc_expect_visits. exact (fsum_mult_l (μ s) _). }
    rewrite fsum_swap. apply fsum_ext. intros x.
    transitivity (dir x * softmax_visits x).
    { unfold softmax_visits. rewrite fsum_mult_l. apply fsum_ext. intros s. ring_paths. }
    unfold dir, softmax_dir, softmax_grad.
    transitivity (softmax_visits x * list_sum (list_map (fun a => p x a * u x a * (Q x a - V x))
                                                 (acts x))); [ring_paths |].
    rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros a. ring_paths.
  Qed.

  Lemma grad_sq_nonneg : 0 ≤ grad_sq.
  Proof.
    apply fsum_nonneg. intros x. apply list_sum_map_nonneg. intros a. apply Rle_0_sqr.
  Qed.

  (** Each coordinate squared is at most [G]. *)
  Lemma grad_coord_sq (x : X) (a : A x) (i : InList a (acts x))
    : softmax_grad x a * softmax_grad x a ≤ grad_sq.
  Proof.
    refine (Rle_trans _ _ _ _ (fsum_term_le _ (fun y => list_sum_map_nonneg _ _
                                 (fun b => Rle_0_sqr (softmax_grad y b))) x)).
    exact (list_sum_map_inlist (acts x) (fun b => softmax_grad x b * softmax_grad x b)
             (fun b => Rle_0_sqr _) a i).
  Qed.

End Gradient.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
    (reward : forall s, A s -> X -> R) (a0 : forall s, A s) (γ : R) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ θ : X -> R).

  (** With a single listed action at every state the advantage of that
      action is 0, so its gradient coordinate is 0. *)
  Example softmax_grad_one_action (x : X)
    : softmax_grad t reward (fun s => a0 s :: nil)
        (fun s q => transport (fun l => match l with nil => Empty | _ => Unit end) q tt)
        γ hγ0 hγ1 μ
        (fun s _ => θ s) x (a0 x) = 0.
  Proof.
    unfold softmax_grad.
    rewrite (pol_value_bellman t reward (fun s => a0 s :: nil) _ γ hγ0 hγ1 x).
    cbn [list_map list_sum lp_weight softmax].
    rewrite !(softmax_one a0 (fun s _ => θ s) x).
    match goal with |- context [list_sum [?y]] => change (list_sum [y]) with (y + 0) end.
    ring_paths.
  Qed.

  Context (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (φ : forall s, A s -> R).

  (** From the start weights [0] the objective and the visits are 0. *)
  Example softmax_objective_zero_weight
    : softmax_objective t reward acts ne γ hγ0 hγ1 (fun _ => 0) φ = 0.
  Proof.
    unfold softmax_objective.
    refine (fsum_ext _ _ (fun s => _) @ fsum_zero). ring_paths.
  Qed.

  Example softmax_visits_zero_weight (x : X)
    : softmax_visits t acts ne γ hγ0 hγ1 (fun _ => 0) φ x = 0.
  Proof.
    unfold softmax_visits.
    refine (fsum_ext _ _ (fun s => _) @ fsum_zero). ring_paths.
  Qed.

  (** So the gradient is 0. *)
  Example grad_sq_zero_weight
    : grad_sq t reward acts ne γ hγ0 hγ1 (fun _ => 0) φ = 0.
  Proof.
    unfold grad_sq, softmax_grad.
    refine (fsum_ext _ _ (fun x => _) @ fsum_zero).
    transitivity (0 * list_sum (list_map (fun _ => 0) (acts x))).
    - rewrite <- list_sum_map_mult_l. apply list_sum_map_ext'. intros a.
      rewrite softmax_visits_zero_weight. ring_paths.
    - ring_paths.
  Qed.

End Examples.
