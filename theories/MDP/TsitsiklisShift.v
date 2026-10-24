(** Tsitsiklis's lemma 1 started late. Without the bounds [αₙ, βₙ ≤ 1],
    when the partial sums of [αₙ²] and of [βₙ²] converge uniformly
    almost surely, their terms are at most [1] almost surely from some
    [N] on ([Measure/UniformAE]). From [N] the process is that of lemma
    1 for the shifted filtration [F_{n+N}], with its noise, step sizes
    and bounds shifted; its start [W_N] is measurable over [F_N], the
    sums of [α_{n+N}] still diverge and those of [β_{n+N}²] stay below
    the bound on [Σ βₙ²]. So [W_{n+N} → 0], hence [Wₙ → 0], almost
    surely. Examples: the successor step of the shifted filtration.

    Re-proved from FormalML QLearn/Tsitsiklis
    ([lemma1_alpha_beta_shift]; lines 984-1108 read; the module names no
    author; IBM's FormalML project).
    Changes: the limits of the partial sums any functions, not
    [Lim_seq]; the bound on [Σ βₙ²] on its partial sums; the
    conditional second moment below [Bₙ] as in
    [MDP/TsitsiklisTruncation], with [sup Bₙ] finite almost surely
    rather than below [|b|]; the unused hypothesis [Σ βₙ = ∞] dropped;
    [N] the sum rather than the maximum of the two indices.

    Contents:
    1. Shifted filtrations and sums
    2. Tsitsiklis's lemma 1 started late

    Layer: MDP.
    Dependencies: TsitsiklisTruncation, TsitsiklisLemma1, DvoretzkyL2;
    Probability Filtration, LebesgueExpectation, ProbabilityMeasure;
    Measure UniformAE, CondExpPos, CondExpL2, L2Hilbert, LpSpace,
    LpIntegrable, AlmostEverywhere, MeasurableReal, ExtendedSeries,
    ExtendedReal, Measure, Borel, MeasurableMap, SigmaAlgebra; Analysis
    SquareSums, HarmonicSeries, ProductDivergent, Sequences; Numbers
    Linarith; Reals Axioms, Derived,
    Inequalities; Hierarchy Operations, Notations,
    Orders, RangeSum; HoTT Basics, Types, Truncations,
  ExcludedMiddle, Hierarchy/Projective, Quotient, Spaces.Nat.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences ProductDivergent HarmonicSeries SquareSums.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries Measure
  MeasurableReal AlmostEverywhere LpIntegrable LpSpace L2Hilbert CondExpL2 CondExpPos UniformAE.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 TsitsiklisLemma1 TsitsiklisTruncation.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Shifted filtrations and sums *)

Section ShiftFiltration.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.

  (** [S n + N] computes to [S (n + N)], so the shift keeps the successor step. *)
  Global Instance isfiltration_shift (N : nat) : IsFiltration (fun n => F (n + N)%nat)
    := {| filtration_sigma n := filtration_sigma (n + N)%nat ;
          filtration_sub n := filtration_sub (n + N)%nat ;
          filtration_succ n := filtration_succ (n + N)%nat |}.

  (** Its successor step at [n] is that of [F] at [n + N]. *)
  Example isfiltration_shift_succ (N n : nat) (U : X -> HProp) (h : F (n + N)%nat U)
    : filtration_succ (F := fun m => F (m + N)%nat) n U h = filtration_succ (n + N)%nat U h
    := idpath.
End ShiftFiltration.

(** The sum of [M] terms from [N] on is at most the sum of the first [N + M]. *)
Lemma sum_range_tail_le (g : nat -> R) (hg : forall k, 0 ≤ g k) (N M : nat)
  : sum_range (fun k => g (k + N)%nat) M ≤ sum_range g (N + M).
Proof.
  rewrite sum_range_add.
  pose proof (sum_range_nonneg g N (fun i _ => hg i)) as p.
  pose proof (fold_range_ext plus zero (fun k => g (k + N)%nat) (fun i => g (N + i)%nat) M
                (fun i _ => ap g (nat_add_comm i N))) as e.
  change (sum_range (fun k => g (k + N)%nat) M = sum_range (fun i => g (N + i)%nat) M) in e.
  rewrite e. linarith.
Qed.

Lemma cv_infty_shift_r `{Funext} (f : nat -> R) (N : nat)
  : cv_infty (sum_range f) -> cv_infty (sum_range (fun n => f (n + N)%nat)).
Proof.
  intros h. refine (transport (fun g => cv_infty (sum_range g)) _ (cv_infty_shift f N h)).
  exact (path_forall _ _ (fun k => ap f (nat_add_comm N k))).
Qed.

(** * 2. Tsitsiklis's lemma 1 started late *)

Section Shift.
  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (W w alpha beta B : nat -> X -> R) `{hw : forall n, IsLp (pmeasure P) 2 (w n)}
    (m0 : @IsMeasurableMap X R (F 0%nat) _ (W 0%nat))
    (mw : forall n, @IsMeasurableMap X R (F (S n)) _ (w n))
    (ma : IsAdapted F alpha) (mb : IsAdapted F beta) (mB : IsAdapted F B)
    (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
    (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
    (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (w n)) = zero_l2 (pmeasure P))
    (hv : forall n, {g : X -> ennreal
                     & prod (is_cond_exp_pos (pmeasure P) (F n) (fun x => of_real (w n x * w n x)) g)
                         (ae (pmeasure P) (fun x => g x ≤ of_real (B n x)))})
    (hB : ae (pmeasure P) (fun x => merely {b : R & forall n, B n x ≤ b}))
    (ha : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => alpha n x))))
    (hrec : forall n x, W (S n) x = (1 - alpha n x) * W n x + w n x * beta n x).

  Theorem tsitsiklis_lemma1_shift (La Lb : X -> R)
    (hLa : uniform_ae_cv (pmeasure P) (fun n x => sum_range (fun k => alpha k x * alpha k x) n) La)
    (hLb : uniform_ae_cv (pmeasure P) (fun n x => sum_range (fun k => beta k x * beta k x) n) Lb)
    (A : R) (hA : ae (pmeasure P) (fun x => forall N, sum_range (fun n => beta n x * beta n x) N ≤ A))
    : ae (pmeasure P) (fun x => Un_cv (fun n => W n x) 0).
  Proof.
    destruct (uniform_ae_sum_square_le_one (pmeasure P) alpha ha0 La hLa) as [Na hNa].
    destruct (uniform_ae_sum_square_le_one (pmeasure P) beta hb0 Lb hLb) as [Nb hNb].
    set (N := (Na + Nb)%nat).
    pose proof (recursion_adapted F W alpha beta w m0 ma mb mw hrec N) as mN.
    refine (ae_mono (pmeasure P) _ _ (fun x v => Un_cv_unshift (fun n => W n x) 0 N v) _).
    refine (tsitsiklis_lemma1_random P (fun n => F (n + N)%nat) (fun n => W (n + N)%nat)
              (fun n => w (n + N)%nat) (fun n => alpha (n + N)%nat) (fun n => beta (n + N)%nat)
              (fun n => B (n + N)%nat) (hw := fun n => hw (n + N)%nat) mN (fun n => mw (n + N)%nat)
              (fun n => ma (n + N)%nat) (fun n => mb (n + N)%nat) (fun n => mB (n + N)%nat)
              (fun n => ha0 (n + N)%nat)
              (fun n => hNa (n + N)%nat (leq_trans (leq_add_r Na Nb) (leq_add_l N n)))
              (fun n => hb0 (n + N)%nat)
              (fun n => hNb (n + N)%nat (leq_trans (leq_add_l Nb Na) (leq_add_l N n)))
              (fun n => hce (n + N)%nat) (fun n => hv (n + N)%nat) _ _ (fun n => hrec (n + N)%nat) A _).
    - exact (ae_mono (pmeasure P) _ _ (fun x => Trunc_functor (-1) (fun (v : {b : R & forall n, B n x ≤ b}) =>
                                                              (v.1; fun n => v.2 (n + N)%nat))) hB).
    - exact (ae_mono (pmeasure P) _ _ (fun x v => cv_infty_shift_r _ N v) ha).
    - refine (ae_mono (pmeasure P) _ _ (fun x v M => _) hA).
      exact (Rle_trans _ _ _ (sum_range_tail_le (fun k => beta k x * beta k x) (fun k => Rle_0_sqr _) N M)
               (v (N + M)%nat)).
  Qed.
End Shift.
