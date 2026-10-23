(** The partial derivatives of a softmax policy's value in single
    scores. Take a softmax policy [π_θ] on listed actions, start weights
    [μ] and a deterministic policy [σ]. Let [g_x] be the derivative of
    [V_θ(μ) = Σ_s μ(s) V_θ(s)] along the direction [score_coord σ x], which
    moves only the score [θ(x, σ x)]. By the softmax policy gradient, [g_x]
    exists ([score_grad_spec]) and factors as
    [g_x = L_x A(x, σ x) N_x] ([score_grad_factor]). Here [L_x] is the weight
    of [σ x] under [π_θ(· | x)], counted once per listing,
    [A(x, σ x) = Q_θ(x, σ x) - V_θ(x)] is the advantage, and [N_x] counts the discounted
    visits to [x] from [μ]: the direction is zero off [x], and at [x] it
    picks out the listings of [σ x]. Two bounds used by
    [SoftmaxDomination]: a listed non-negative term is at most the sum, and
    a discounted expectation of a non-negative function is at least its
    value at the start. Example: the coordinate direction of [x] is 1 at
    [(x, σ x)].

    Original, following Mei, Xiao, Szepesvári and Schuurmans, "On the
    global convergence rates of softmax policy gradient methods" (2020),
    lemma 8, and Agarwal, Kakade, Lee and Mahajan (2021), lemma C.1;
    nothing copied.

    Contents:
    1. A listed term is at most the sum; the first discounted step
    2. The partial derivatives of the softmax value
    3. Examples

    Layer: MDP.
    Dependencies: SoftmaxPolicy, PolicyGradient, StochasticPolicy,
    BellmanResidual, BellmanPolicy, BellmanOptimal, Mdp, Pmf,
    PmfExpectation; Analysis Series, AbsoluteSeries, FunctionLimits,
    Derivatives, LimitFiniteSum; Combinatorics ListSum, ListSumMap, FiniteSum,
    FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities; Numbers
    Linarith; Hierarchy Operations, Notations, Orders, Ring, OrderedRing,
    OrderedField, RangeSum; HoTT Basics, Types, Spaces.List,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField
  RangeSum.
From Quince.Combinatorics Require Import ListSum ListSumMap FiniteSum FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Series AbsoluteSeries FunctionLimits Derivatives
  LimitFiniteSum.
From Quince.MDP Require Import Pmf PmfExpectation Mdp BellmanPolicy BellmanOptimal
  BellmanResidual StochasticPolicy PolicyGradient SoftmaxPolicy.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance iscommutativemonoid_plus_finitesumring.

(** * 1. A listed term is at most the sum; the first discounted step *)

Lemma list_sum_map_inlist {B : Type} (l : list B) (f : B -> R) (hf : forall b, 0 ≤ f b)
  (b : B) (i : InList b l)
  : f b ≤ list_sum (list_map f l).
Proof.
  assert (pos : forall l', 0 ≤ list_sum (list_map f l')).
  { intros l'. induction l' as [| c l' IH]; [exact (Rle_refl 0) |].
    change (0 ≤ f c + list_sum (list_map f l')). pose proof (hf c). linarith. }
  induction l as [| c l IH]; [destruct i |].
  change (f b ≤ f c + list_sum (list_map f l)).
  destruct i as [e | i].
  - destruct e. pose proof (pos l). linarith.
  - pose proof (IH i). pose proof (hf c). linarith.
Qed.

(** A discounted expectation of a non-negative function is at least its
    value at the start. *)
Lemma disc_expect_ge_start {X : Type} `{Finite X} {A : X -> Type} (t : forall s, A s -> Pmf X)
  (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : DecRule (A := A)) (s : X) (f : X -> R)
  (hf : forall x, 0 ≤ f x)
  : f s ≤ disc_expect t γ hγ0 hγ1 σ s f.
Proof.
  pose proof (infinite_sum_tail _ _ (disc_expect_spec t γ hγ0 hγ1 σ s f) 1) as h.
  refine (_ (infinite_sum_nonneg _ _ _ h)).
  - intros q. assert (e : sum_range (disc_term t γ σ s f) 1 = f s).
    { unfold disc_term. cbn. ring_paths. }
    rewrite e in q. linarith.
  - intros n. unfold disc_term.
    apply Rmult_le_pos; [exact (Pow.pow_le γ _ hγ0) | exact (pmf_expect_nonneg _ _ hf)].
Qed.

(** * 2. The partial derivatives of the softmax value *)

Section Partials.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, DecidablePaths (A s)}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ : forall s, A s -> R)
    (σ : DecRule (A := A)) (μ : X -> R).

  Local Notation pol := (softmax acts ne θ).
  Local Notation p := (softmax_weight acts θ).
  Local Notation Vθ := (pol_value t reward acts pol γ hγ0 hγ1).
  Local Notation Q := (pol_q t reward acts pol γ hγ0 hγ1).
  Local Notation Dθ := (disc_expect (pol_kernel t acts pol) γ hγ0 hγ1 pol_rule).

  (** The direction of the single score [θ(x, σ x)]. *)
  Definition score_coord (x : X) : forall y, A y -> R
    := fun y a => if dec_paths x y then (if dec_paths (σ y) a then 1 else 0) else 0.

  (** The value of the scores [θ'] from [μ]. *)
  Definition softmax_value_from (θ' : forall s, A s -> R) : R
    := fsum (fun s => μ s * pol_value t reward acts (softmax acts ne θ') γ hγ0 hγ1 s).

  (** The partial derivative in the score [θ(x, σ x)], by the softmax
      policy gradient. *)
  Definition score_grad (x : X) : R
    := fsum (fun s => μ s * Dθ s (fun y => list_sum (list_map
         (fun a => p y a * score_coord x y a * (Q y a - Vθ y)) (acts y)))).

  Theorem score_grad_spec (x : X)
    : derivable_pt_lim (fun v => softmax_value_from (line θ (score_coord x) v)) 0 (score_grad x).
  Proof.
    assert (e0 : line θ (score_coord x) 0 = θ).
    { apply path_forall. intros s. apply path_forall. intros a. unfold line. ring_paths. }
    set (W := fun v s => pol_value t reward acts (softmax acts ne (line θ (score_coord x) v))
                           γ hγ0 hγ1 s).
    assert (g : forall s, derivable_pt_lim (fun v => W v s) 0 (Dθ s (fun y => list_sum (list_map
                  (fun a => p y a * score_coord x y a * (Q y a - Vθ y)) (acts y))))).
    { intros s.
      pose proof (softmax_policy_gradient t reward acts ne γ hγ0 hγ1 θ (score_coord x) 0 s) as g.
      unfold softmax_advantage in g. rewrite e0 in g. exact g. }
    unfold derivable_pt_lim, softmax_value_from, score_grad.
    refine (limit_ext _ _ _ _ (fun h => _)
              (limit_fsum (fun s h => μ s * ((W (0 + h) s - W 0 s) / h)) _ 0
                 (fun s => limit_mult _ _ 0 _ _ (limit_const (μ s) 0) (g s)))).
    cbn beta. rewrite <- (fsum_neg (fun s => μ s * W 0 s)), <- fsum_plus, fsum_mult_r.
    apply fsum_ext. intros s. unfold W. ring_paths.
  Qed.

  (** The discounted visits to [x] from [μ]. *)
  Local Notation visits x := (fsum (fun s => μ s * Dθ s (fun y => if dec_paths x y then 1 else 0))).

  (** How often [σ x] is listed, weighted by [π_θ]. *)
  Local Notation listed x
    := (list_sum (list_map (fun a => p x a * (if dec_paths (σ x) a then 1 else 0)) (acts x))).

  Lemma score_grad_factor (x : X)
    : score_grad x = listed x * (Q x (σ x) - Vθ x) * visits x.
  Proof.
    set (c := listed x * (Q x (σ x) - Vθ x)). unfold score_grad.
    transitivity (fsum (fun s => c * (μ s * Dθ s (fun y => if dec_paths x y then 1 else 0)))).
    2: { rewrite fsum_mult_l. ring_paths. }
    apply fsum_ext. intros s.
    assert (e : Dθ s (fun y => list_sum (list_map
                  (fun a => p y a * score_coord x y a * (Q y a - Vθ y)) (acts y)))
                = Dθ s (fun y => c * (if dec_paths x y then 1 else 0))).
    { apply disc_expect_ext. intros y. unfold score_coord. destruct (dec_paths x y) as [q | q].
      - destruct q.
        transitivity (list_sum (list_map (fun a => (Q x (σ x) - Vθ x)
                        * (p x a * (if dec_paths (σ x) a then 1 else 0))) (acts x))).
        + apply list_sum_map_ext'. intros a.
          destruct (dec_paths (σ x) a) as [r | r]; [destruct r |]; ring_paths.
        + rewrite list_sum_map_mult_l. unfold c. ring_paths.
      - transitivity (list_sum (list_map (fun a => 0 * p y a) (acts y))).
        + apply list_sum_map_ext'. intros a. ring_paths.
        + rewrite list_sum_map_mult_l. ring_paths. }
    rewrite e, disc_expect_scal. ring_paths.
  Qed.

End Partials.

(** * 3. Examples *)

Section Examples.

  Context `{Funext} {X : Type} `{Finite X} {A : X -> Type} `{forall s, DecidablePaths (A s)}
    (t : forall s, A s -> Pmf X) (reward : forall s, A s -> X -> R)
    (acts : forall s, list (A s)) (ne : forall s, acts s <> nil)
    (γ : R) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (θ : forall s, A s -> R) (σ : DecRule (A := A)).

  (** The coordinate direction of [x] is 1 at [(x, σ x)] and 0 off [x]. *)
  Example score_coord_own (x : X) : score_coord σ x x (σ x) = 1.
  Proof.
    unfold score_coord. destruct (dec_paths x x) as [q | q]; [| destruct (q idpath)].
    destruct (dec_paths (σ x) (σ x)) as [r | r]; [reflexivity | destruct (r idpath)].
  Qed.

  Example score_coord_off (x y : X) (a : A y) (n : x <> y) : score_coord σ x y a = 0.
  Proof. unfold score_coord. destruct (dec_paths x y) as [q | q]; [destruct (n q) | reflexivity]. Qed.

  (** With no start weight there is no value and no gradient. *)
  Example softmax_value_from_zero
    : softmax_value_from t reward acts ne γ hγ0 hγ1 (fun _ => 0) θ = 0.
  Proof.
    unfold softmax_value_from. refine (fsum_ext _ (fun _ => 0) (fun s => _) @ fsum_zero).
    ring_paths.
  Qed.

  Example score_grad_zero (x : X) : score_grad t reward acts ne γ hγ0 hγ1 θ σ (fun _ => 0) x = 0.
  Proof.
    unfold score_grad. refine (fsum_ext _ (fun _ => 0) (fun s => _) @ fsum_zero). ring_paths.
  Qed.

End Examples.
