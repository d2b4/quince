(** A Markov chain as a process. States [sₖ] in a finite type, on a
    probability space with a filtration [Fₖ], are a chain with
    transition [t] when the events [{sₖ = x}] lie in [Fₖ] and, for every
    [U] in [Fₖ],
    [P(U ∩ {sₖ = x} ∩ {sₖ₊₁ = y}) = P(U ∩ {sₖ = x}) t(x)(y)]: given the
    past and the present state [x], the next state is [y] with
    probability [t(x)(y)]. Summing over [x],
    [Σ_y f(y) P(U ∩ {sₖ₊₁ = y}) = Σ_x (P f)(x) P(U ∩ {sₖ = x})], and by
    induction [n] steps on,
    [Σ_y f(y) P(U ∩ {sₙ₊ₖ = y}) = Σ_x (Pⁿ f)(x) P(U ∩ {sₖ = x})], with
    [Pⁿ] the action of [n] steps of [MDP/ChainMixing]. The left side is
    the integral of [f(sₙ₊ₖ)] over [U] and the right that of
    [(Pⁿ f)(sₖ)]; [MDP/ChainCondExp] reads this as a conditional
    expectation. With [U] the whole space, the law of [sₙ₊ₖ] is that of
    [sₖ] moved [n] steps.

    Original, following D. A. Levin, Y. Peres and E. L. Wilmer, *Markov
    Chains and Mixing Times*, second edition, section 1.1, for the
    Markov property (1.1) (p. 2) and the law [μₜ = μ₀ Pᵗ] (1.10)
    (p. 4); nothing copied. (1.1) conditions on the chain's own history
    [H_{t-1} ∩ {Xₜ = x}] of positive probability; here the property is
    assumed over every set of a filtration, in product form.

    Contents:
    1. The events of the chain and its transition probabilities
    2. Sums over the states
    3. The Markov property, one step and n steps
    4. Examples

    Layer: MDP.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra Borel Integrable
  IndicatorReal.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue Filtration
  FiniteSpace.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect FiniteSelect StationaryNorm ChainMixing.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The events of the chain and its transition probabilities *)

(** The event that the state at time [k] is [x]. *)
Definition chain_event {Ω X : Type} `{IsHSet X} (s : nat -> Ω -> X) (k : nat) (x : X) : Ω -> HProp
  := fun z => Build_HProp (s k z = x).

(** The probability [t(x)(y)] of a step from [x] to [y]. *)
Definition chain_prob {X : Type} `{DecidablePaths X} (t : X -> Pmf X) (x y : X) : R
  := pmf_expect (t x) (fun z => point_ind z y).

Section Process.

  Context {X : Type} `{Finite X} (t : X -> Pmf X).
  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) (F : nat -> (Ω -> HProp) -> Type)
    `{!IsFiltration F} (s : nat -> Ω -> X).

  Local Notation ev := (chain_event s).
  Local Notation mu := (pmeasure P).

  Lemma chain_event_measurable `{ua : Univalence}
      (hs : forall k x, F k (chain_event s k x)) (k : nat) (x : X) : is_measurable (ev k x).
  Proof. exact (filtration_sub k _ (hs k x)). Qed.

  (** * 2. Sums over the states *)

  Lemma rind_meet_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : Ω -> HProp) (k : nat) (x : X) (z : Ω)
    : rind A z * point_ind (s k z) x = rind (A ⊓ ev k x) z.
  Proof.
    rewrite <- (rind_point (s k) x z).
    destruct (LEM (A z) _) as [a | na].
    - destruct (LEM (ev k x z) _) as [b | nb].
      + rewrite (rind_in A z a), (rind_in _ z b), (rind_in (A ⊓ ev k x) z (a, b)). cring_paths.
      + rewrite (rind_in A z a), (rind_out _ z nb), (rind_out (A ⊓ ev k x) z (fun ab => nb (snd ab))).
        cring_paths.
    - rewrite (rind_out A z na), (rind_out (A ⊓ ev k x) z (fun ab => na (fst ab))). cring_paths.
  Qed.

  (** A function of [sⱼ] times the indicator of [U] is a sum over the
      states of indicators of [U ∩ {sⱼ = y}]. *)
  Lemma chain_select `{lem : ExcludedMiddle} `{ua : Univalence}
      (j : nat) (f : X -> R) (U : Ω -> HProp) (z : Ω)
    : f (s j z) * rind U z = fsum (fun y => f y * rind (U ⊓ ev j y) z).
  Proof.
    rewrite (fsum_select f (s j z)), fsum_mult_r. apply fsum_ext. intros y.
    rewrite <- (rind_meet_point U j y z). cring_paths.
  Qed.

  (** The integral of [f(sⱼ)] over a measurable [U]. *)
  Theorem chain_expect_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (j : nat) (f : X -> R) (U : Ω -> HProp) (mU : is_measurable U)
    : expectation P (fun z => f (s j z) * rind U z) = fsum (fun y => f y * P (U ⊓ ev j y)).
  Proof.
    pose proof (fun y => measurable_meet U (ev j y) mU (chain_event_measurable hs j y)) as m.
    pose proof (fun y => integrable_prind P _ (m y)) as hi.
    pose proof (fun y => measurable_rind _ (m y)) as hm.
    unfold expectation. rewrite (ap (integral mu) (path_forall _ _ (chain_select j f U))).
    rewrite (integral_fsum mu _ (fun y => integrable_scal mu (f y) _)).
    apply fsum_ext. intros y.
    change (expectation P (fun z => f y * rind (U ⊓ ev j y) z) = f y * P (U ⊓ ev j y)).
    exact (expectation_scal P (f y) (rind (U ⊓ ev j y)) @ ap _ (expectation_rind P _ (m y))).
  Qed.

  (** A measurable set is split by the state at time [k]. *)
  Corollary chain_partition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (k : nat) (A : Ω -> HProp) (mA : is_measurable A)
    : P A = fsum (fun x => P (A ⊓ ev k x)).
  Proof.
    pose proof (chain_expect_sets hs k (fun _ => 1) A mA) as e.
    rewrite (ap (expectation P) (path_forall _ (rind A) (fun z => Rmult_1_l (rind A z)))) in e.
    rewrite (expectation_rind P A mA) in e. refine (e @ _).
    apply fsum_ext. intros x. exact (Rmult_1_l _).
  Qed.

  (** * 3. The Markov property, one step and n steps *)

  (** Given a set of the past, the next state is [y] with the
      probability of a step to [y] averaged over the present state. *)
  Theorem chain_step_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
                 -> P (U ⊓ ev k x ⊓ ev (S k) y) = P (U ⊓ ev k x) * chain_prob t x y)
      (k : nat) (y : X) (U : Ω -> HProp) (u : F k U)
    : P (U ⊓ ev (S k) y) = fsum (fun x => P (U ⊓ ev k x) * chain_prob t x y).
  Proof.
    pose proof (filtration_sub k U u) as mU.
    pose proof (filtration_sub (S k) _ (hs (S k) y)) as my.
    refine (chain_partition hs k _ (measurable_meet _ _ mU my) @ _).
    apply fsum_ext. intros x. refine (_ @ hmk k x y U u). apply ap.
    apply path_subset; intros z [[a b] c]; exact ((a, c), b).
  Qed.

  Theorem chain_step_expect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
                 -> P (U ⊓ ev k x ⊓ ev (S k) y) = P (U ⊓ ev k x) * chain_prob t x y)
      (k : nat) (f : X -> R) (U : Ω -> HProp) (u : F k U)
    : fsum (fun y => f y * P (U ⊓ ev (S k) y)) = fsum (fun x => chain_expect t f x * P (U ⊓ ev k x)).
  Proof.
    transitivity (fsum (fun y => fsum (fun x => f y * chain_prob t x y * P (U ⊓ ev k x)))).
    { apply fsum_ext. intros y. rewrite (chain_step_sets hs hmk k y U u), fsum_mult_l.
      apply fsum_ext. intros x. cring_paths. }
    rewrite fsum_swap. apply fsum_ext. intros x.
    rewrite <- fsum_mult_r. apply (ap (fun w => w * _)).
    exact (pmf_expect_fselect (t x) f)^.
  Qed.

  Lemma chain_iter_succ_r (n : nat) (f : X -> R) (x : X)
    : chain_iter t n (chain_expect t f) x = chain_iter t (S n) f x.
  Proof.
    revert x. induction n as [| n IH]; intro x.
    - reflexivity.
    - exact (pmf_expect_ext (t x) _ _ IH).
  Qed.

  (** [n] steps on: the integral of [f(sₙ₊ₖ)] over a set of [Fₖ] is
      that of [(Pⁿ f)(sₖ)]. *)
  Theorem chain_iter_sets `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
                 -> P (U ⊓ ev k x ⊓ ev (S k) y) = P (U ⊓ ev k x) * chain_prob t x y)
      (n k : nat) (f : X -> R) (U : Ω -> HProp) (u : F k U)
    : fsum (fun y => f y * P (U ⊓ ev (n + k) y)) = fsum (fun x => chain_iter t n f x * P (U ⊓ ev k x)).
  Proof.
    revert f. induction n as [| n IH]; intro f.
    - reflexivity.
    - pose proof (filtration_le F k (n + k) (leq_add_l k n) U u) as u'.
      refine (chain_step_expect hs hmk (n + k) f U u' @ _).
      refine (IH (chain_expect t f) @ _).
      apply fsum_ext. intros x. rewrite chain_iter_succ_r. reflexivity.
  Qed.

  (** The law of [sₙ₊ₖ]: that of [sₖ] moved [n] steps. *)
  Corollary chain_law `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hs : forall k x, F k (chain_event s k x))
      (hmk : forall k x y U, F k U
                 -> P (U ⊓ ev k x ⊓ ev (S k) y) = P (U ⊓ ev k x) * chain_prob t x y)
      (n k : nat) (y : X)
    : P (ev (n + k) y) = fsum (fun x => P (ev k x) * chain_iter t n (fun z => point_ind z y) x).
  Proof.
    pose proof (chain_iter_sets hs hmk n k (fun z => point_ind z y) ⊤ (@measurable_top _ (F k) (filtration_sigma k))) as e.
    rewrite (fsum_single _ y) in e.
    - unfold point_ind in e. destruct (dec (y = y)) as [_ | ny]; [| destruct (ny idpath)].
      assert (tm : forall A : Ω -> HProp, ⊤ ⊓ A = A).
      { intros A. apply path_subset; intros z; [intros [_ a]; exact a | intros a; exact (tt, a)]. }
      rewrite tm, Rmult_1_l in e. refine (e @ _).
      apply fsum_ext. intros x. rewrite tm. exact (Rmult_comm _ _).
    - intros x nx. unfold point_ind. destruct (dec (x = y)) as [p | _]; [destruct (nx p) | cring_paths].
  Qed.

End Process.

(** * 4. Examples *)

Example chain_event_at {Ω X : Type} `{IsHSet X} (s : nat -> Ω -> X) (k : nat) (x : X) (z : Ω)
  : chain_event s k x z = Build_HProp (s k z = x)
  := idpath.

(** A step of the chain that stays put goes from [x] to [y] exactly
    when [x = y]. *)
Example chain_prob_ret `{ua : Univalence}
    (x y : nat) : chain_prob pmf_ret x y = point_ind x y * 1 + 0
  := idpath.
