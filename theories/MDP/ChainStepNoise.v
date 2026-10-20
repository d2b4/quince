(** The centred step indicator of a Markov chain. For a chain [sₖ] of
    [MDP/ChainProcess] with transition [t], the function
    [1{sₖ = x} (1{sₖ₊₁ = y} - t(x)(y))] has integral zero over every set
    of the past [Fₖ]: by the Markov property
    [P(U ∩ {sₖ = x} ∩ {sₖ₊₁ = y}) = P(U ∩ {sₖ = x}) t(x)(y)]. It is
    bounded by 1, so its product with a bounded factor known at time
    [k] is integrable. Over the finitely many transitions these
    indicators write any [f(sₖ, sₖ₊₁)] less its mean given the state:
    [f(a, b) - (P f(a, ·))(a) = Σ_{x,y} 1{a = x} (1{b = y} - t(x)(y)) f(x, y)].

    Original, following D. A. Levin, Y. Peres and E. L. Wilmer, *Markov
    Chains and Mixing Times*, section 1.1; nothing copied.

    Contents:
    1. The centred step indicator
    2. Its integral over the sets of the past
    3. Examples

    Layer: MDP.
    Dependencies: ChainProcess, FiniteSelect, PmfSelect, StationaryNorm,
    PmfExpectation, Pmf; Probability Filtration, FiniteLebesgue,
    LebesgueExpectation, ProbabilityMeasure; Measure CondExpPos,
    IndicatorReal, Integrable, MeasurableReal, Measure, Borel,
    MeasurableMap, SigmaAlgebra; Combinatorics FiniteSum, FiniteSumRing;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs,
    AbsTriangle; Hierarchy Operations, Notations, Orders, Ring,
    OrderedRing, HPropLattice, Subsets; HoTT Basics, Types,
    ExcludedMiddle, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel Measure MeasurableReal Integrable
  IndicatorReal CondExpPos.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteLebesgue Filtration.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect StationaryNorm FiniteSelect ChainProcess.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Instance issemiring_R : IsSemiRing R := issemiring_isring.

Section StepNoise.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Finite X} (t : X -> Pmf X).

  (** * 1. The centred step indicator *)

  (** [f(a, b) - (P f(a, ·))(a) = Σ_{x,y} 1{a = x} (1{b = y} - t(x)(y)) f(x, y)]. *)
  Lemma chain_center_select (f : X -> X -> R) (a b : X)
    : f a b - chain_expect t (f a) a
      = fsum (fun x => fsum (fun y => point_ind a x * (point_ind b y - chain_prob t x y) * f x y)).
  Proof.
    refine (fsum_select (fun x => f x b - chain_expect t (f x) x) a @ _).
    apply fsum_ext. intro x.
    rewrite (fsum_select (f x) b). unfold chain_expect. rewrite pmf_expect_fselect.
    rewrite <- fsum_neg, <- fsum_plus, fsum_mult_r. apply fsum_ext. intro y.
    unfold chain_prob. ring_paths.
  Qed.

  Lemma chain_prob_bounds (x y : X) : 0 ≤ chain_prob t x y /\ chain_prob t x y ≤ 1.
  Proof.
    assert (h : forall w, 0 ≤ point_ind w y /\ point_ind w y ≤ 1).
    { intro w. unfold point_ind. destruct (dec (w = y)); split; linarith. }
    split.
    - exact (pmf_expect_nonneg _ _ (fun w => fst (h w))).
    - refine (Rle_trans _ _ _ (pmf_expect_le _ _ (fun _ => 1) (fun w => snd (h w))) _).
      rewrite pmf_expect_const. exact (Rle_refl _).
  Qed.

  Context {Ω : Type} `{IsSigmaAlgebra Ω} (P : (Ω -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (Ω -> HProp) -> Type) `{!IsFiltration F} (s : nat -> Ω -> X)
    (hs : forall k x, F k (chain_event s k x)).

  Local Notation ev := (chain_event s).
  Local Notation mu := (pmeasure P).

  (** The centred indicator of the step from [x] to [y] at time [k]. *)
  Definition chain_step_ind (k : nat) (x y : X) (z : Ω) : R
    := point_ind (s k z) x * (point_ind (s (S k) z) y - chain_prob t x y).

  Lemma rind_abs_le (A : Ω -> HProp) (z : Ω) : Rabs (rind A z) ≤ 1.
  Proof.
    destruct (LEM (A z) _) as [a | na].
    - rewrite (rind_in A z a), Rabs_R1. exact (Rle_refl _).
    - rewrite (rind_out A z na), Rabs_R0. linarith.
  Qed.

  Lemma chain_step_ind_rind (k : nat) (x y : X)
    : chain_step_ind k x y = fun z => rind (ev k x) z * (rind (ev (S k) y) z - chain_prob t x y).
  Proof.
    apply path_forall. intro z. unfold chain_step_ind.
    rewrite (rind_point (s k) x z), (rind_point (s (S k)) y z). reflexivity.
  Qed.

  Lemma chain_step_ind_abs (k : nat) (x y : X) (z : Ω) : Rabs (chain_step_ind k x y z) ≤ 1.
  Proof.
    destruct (chain_prob_bounds x y) as [p0 p1]. unfold chain_step_ind, point_ind.
    apply Rabs_le; destruct (dec (s k z = x)); destruct (dec (s (S k) z = y)); linarith.
  Qed.

  Lemma chain_step_ind_measurable (k : nat) (x y : X) : IsMeasurableMap (chain_step_ind k x y).
  Proof.
    rewrite chain_step_ind_rind.
    pose proof (measurable_rind _ (chain_event_measurable F s hs k x)).
    pose proof (measurable_rind _ (chain_event_measurable F s hs (S k) y)).
    exact _.
  Qed.

  (** A bounded factor known at time [k] times the centred step indicator is integrable. *)
  Lemma integrable_step_factor (k : nat) (x y : X) (W : Ω -> R) (mW : @IsMeasurableMap Ω R (F k) _ W)
    (c : R) (hW : forall z, Rabs (W z) ≤ c)
    : IsIntegrable mu (fun z => chain_step_ind k x y z * W z).
  Proof.
    pose proof (measurable_of_sub (F k) (filtration_sub k) W mW).
    pose proof (chain_step_ind_measurable k x y).
    refine (integrable_bounded P _ c (fun z => _)).
    rewrite Rabs_mult. pose proof (Rabs_pos (W z)). pose proof (Rabs_pos (chain_step_ind k x y z)).
    pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (W z)) (chain_step_ind_abs k x y z)) as h.
    rewrite Rmult_1_l in h. exact (Rle_trans _ _ _ h (hW z)).
  Qed.

  (** * 2. Its integral over the sets of the past *)

  Context (hmk : forall k x y U, F k U
           -> P (U ⊓ ev k x ⊓ ev (S k) y) = P (U ⊓ ev k x) * chain_prob t x y).

  (** By the Markov property the centred step indicator has integral
      zero over every set of [F k]. *)
  Lemma chain_step_ind_sets (k : nat) (x y : X) (A : Ω -> HProp) (a : F k A)
    : integral mu (fun z => chain_step_ind k x y z * rind A z) = 0.
  Proof.
    pose proof (filtration_sub k A a) as mA.
    pose proof (measurable_meet A (ev k x) mA (chain_event_measurable F s hs k x)) as m1.
    pose proof (measurable_meet _ (ev (S k) y) m1 (chain_event_measurable F s hs (S k) y)) as m2.
    pose proof (integrable_prind P _ m1). pose proof (integrable_prind P _ m2).
    assert (ef : (fun z => chain_step_ind k x y z * rind A z)
                 = fun z => rind (A ⊓ ev k x ⊓ ev (S k) y) z + (- chain_prob t x y) * rind (A ⊓ ev k x) z).
    { apply path_forall. intro z. unfold chain_step_ind.
      rewrite <- (rind_meet_point s (A ⊓ ev k x) (S k) y z), <- (rind_meet_point s A k x z). ring_paths. }
    rewrite ef.
    change (expectation P (fun z => rind (A ⊓ ev k x ⊓ ev (S k) y) z
                                    + (- chain_prob t x y) * rind (A ⊓ ev k x) z) = 0).
    rewrite expectation_plus, expectation_scal, (expectation_rind P _ m1), (expectation_rind P _ m2).
    all: try exact _.
    rewrite (hmk k x y A a). ring_paths.
  Qed.

End StepNoise.

(** * 3. Examples *)

(** The centred step indicator unfolds to the two point indicators. *)
Example chain_step_ind_at `{Univalence} {X : Type} `{Finite X} (t : X -> Pmf X) {Ω : Type}
  (s : nat -> Ω -> X) (x y : X) (z : Ω)
  : chain_step_ind t s 0 x y z = point_ind (s 0%nat z) x * (point_ind (s 1%nat z) y - chain_prob t x y)
  := idpath.
