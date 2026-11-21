(** Dvoretzky's theorem, almost surely, for the process defined by its
    recursion. From [X₀] measurable over [F₀] and noise [Yₙ] measurable
    over [Fₙ₊₁], the process [Xₙ₊₁ = Tₙ + Yₙ] is built rather than
    assumed, and its adaptedness derived. Two forms of [Tₙ]: a random
    map [Tₙ (r, ω)] jointly measurable for the product of the Borel
    σ-algebra and [Fₙ], evaluated at [Xₙ]; and a random map of the history
    [X₀, ..., Xₙ], kept as the sequence frozen after [n] and measurable
    for the σ-algebra on sequences ([Measure/SequenceSigma]). In both,
    [Tₙ] at the process is measurable over [Fₙ] because the pair of the
    process and [ω] is, and the θ-centred theorem ([MDP/DvoretzkyExtended])
    applies with random bounds or with constant ones. Examples: the
    process and the history at zero, the history after one step.

    Of the Theorem of Dvoretzky, Third Berkeley Symposium, 1956, p. 40,
    this is the conclusion (2.9), not the mean-square conclusion (2.8);
    the random maps of [Xₙ] are his Generalization 5, p. 49, with
    (2.7) given the filtration; the bound on [Tₙ] is assumed along the
    process only, not for all arguments as in his (2.4).

    Re-proved from FormalML QLearn/Dvoretzky ([DS_X],
    [Dvoretzky_DS_extended_simpl], [Dvoretzky_DS_extended_vector_almost],
    [Dvoretzky_DS_extended1], [DS_X1], [Dvoretzky_DS_extended_simple1],
    [DS_Xn_v], [DS_Xnd_v], [DS_Xdn_v_rv], [DS_Tdn_adapted],
    [Dvoretzky_DS_simple_vec], [Dvoretzky_DS_extended_alt_almost] to
    [Dvoretzky_DS_extended_alt_simple_vec_theta],
    [Dvoretzky_DS_simple_vec_theta],
    [Dvoretzky_DS_extended_simple_vec_theta]; lines 2529-3291 read;
    Koundinya Vajjha, Avraham Shinnar, Barry Trager, Vasily Pestun,
    Nathan Fulton; IBM's FormalML project).
    Changes: the noise measurable over [Fₙ₊₁] and [X₀] over [F₀] in
    place of the process assumed adapted, the adaptedness derived; the
    history a sequence frozen after [n], measurable for the σ-algebra
    the coordinates generate, in place of a vector in [Rⁿ⁺¹] with its
    Borel σ-algebra; the maps of the history random, the deterministic
    ones and the random variables [Tₙ] of [DS_X] being instances, the
    latter through [snd]; every form θ-centred, the
    centred-at-zero ones the instance [θ = 0]; the scaled forms
    ([Dvoretzky_DS_extended_alt]) are [dvoretzky_scaled_ae] of
    [MDP/DvoretzkyExtended].

    Contents:
    1. Random maps of the current value
    2. Random maps of the history
    3. Examples

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/Dvoretzky (`DS_X`, `DS_X1`,
    `DS_Xn_v`, `DS_Xnd_v`, `DS_Xdn_v_rv`, `DS_Tdn_adapted`,
    `Dvoretzky_DS_extended_simpl` to `Dvoretzky_DS_extended_simple_vec_theta`,
    lines 2529-3291 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886;
    4167 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum Projective.
From Quince.Reals Require Import Axioms Abs MinMax.
From Quince.Analysis Require Import Sequences Series ProductDivergent.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel
  MeasurableReal AlmostEverywhere LpIntegrable L2Inner L2Hilbert CondExpL2
  ProductSigma SequenceSigma.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation Filtration.
From Quince.MDP Require Import DvoretzkyL2 DvoretzkyExtended.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** The process [Xₙ₊₁ = Tₙ (Xₙ, ω) + Yₙ] from [X₀]. *)
Fixpoint ds_process {X : Type} (X0 : X -> R) (T : nat -> R * X -> R) (Y : nat -> X -> R) (n : nat)
  : X -> R
  := match n with
     | O => X0
     | S m => fun x => T m (ds_process X0 T Y m x, x) + Y m x
     end.

(** The history up to [n], the sequence [X₀, ..., Xₙ, Xₙ, ...], with
    [Xₙ₊₁ = Tₙ (X₀, ..., Xₙ, ω) + Yₙ]. *)
Fixpoint ds_history {X : Type} (X0 : X -> R) (T : nat -> (nat -> R) * X -> R) (Y : nat -> X -> R)
  (n : nat) : X -> nat -> R
  := match n with
     | O => fun x _ => X0 x
     | S m => fun x k => if dec (k <= m)%nat then ds_history X0 T Y m x k
                       else T m (ds_history X0 T Y m x, x) + Y m x
     end.

Section Setting.
  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R)
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F}.
  Context (theta : R) (X0 : X -> R) (Ys : nat -> X -> R) (l : R).

  (** A map measurable over [Fₙ] stays measurable over [Fₙ₊₁]. *)
  Local Notation up n f := (measurable_filtration_le F n (S n) (leq_succ_r (leq_refl n)) _ f).

  (** * 1. Random maps of the current value *)

  Section Current.
    Context (T : nat -> R * X -> R).

    Local Notation Xs := (ds_process X0 T Ys).

    Lemma ds_step_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
        (mT : forall n, @IsMeasurableMap (R * X) R (@measurable_prod R X _ (F n)) _ (T n))
        (n : nat) (mX : @IsMeasurableMap X R (F n) _ (Xs n))
      : @IsMeasurableMap X R (F n) _ (fun x => T n (Xs n x, x)).
    Proof.
      pose proof (@measurable_pair X R X (F n) _ _ (F n) _ _ (Xs n) idmap mX
                    (measurable_idmap (H := F n))) as p.
      exact (@measurable_compose X (R * X) R (F n) measurable_prod _ _ (T n) p (mT n)).
    Qed.

    Lemma ds_adapted `{lem : ExcludedMiddle} `{ua : Univalence}
        (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (mT : forall n, @IsMeasurableMap (R * X) R (@measurable_prod R X _ (F n)) _ (T n))
        : IsAdapted F Xs.
    Proof.
      intros n. induction n as [| n IH]; [exact m0 |].
      exact (measurable_real_plus (H := F (S n)) _ _
               (IsMeasurableMap0 := up n (ds_step_measurable mT n IH)) (IsMeasurableMap1 := mY n)).
    Qed.

    Theorem dvoretzky_simple_ae `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
        (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
        (mT : forall n, @IsMeasurableMap (R * X) R (@measurable_prod R X _ (F n)) _ (T n))
        (alpha beta gamma : nat -> X -> R)
      (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hc0 : forall n, ae (pmeasure P) (fun x => 0 ≤ gamma n x))
      (hT : forall n, ae (pmeasure P) (fun x => Rabs (T n (Xs n x, x) - theta)
              ≤ Rmax (alpha n x) ((1 + beta n x) * Rabs (Xs n x - theta) - gamma n x)))
      (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
      (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
      (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
      : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
    Proof.
      exact (dvoretzky_theta_ae P F theta Xs (fun n x => T n (Xs n x, x)) Ys (fun n x => idpath)
               l (ds_adapted m0 mY mT) (fun n => (ds_step_measurable mT) n (ds_adapted m0 mY mT n)) hce hs
               alpha beta gamma ha0 hb0 hc0 hT ha hb hc).
    Qed.

    Corollary dvoretzky_simple `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
        (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
        (mT : forall n, @IsMeasurableMap (R * X) R (@measurable_prod R X _ (F n)) _ (T n))
        (alpha beta gamma : nat -> R)
      (ha0 : forall n, 0 ≤ alpha n) (hb0 : forall n, 0 ≤ beta n) (hc0 : forall n, 0 ≤ gamma n)
      (hT : forall n x, Rabs (T n (Xs n x, x) - theta)
              ≤ Rmax (alpha n) ((1 + beta n) * Rabs (Xs n x - theta) - gamma n))
      (ha : Un_cv alpha 0) (lb : R) (hb : infinite_sum beta lb) (hc : cv_infty (sum_range gamma))
      : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
    Proof.
      exact (dvoretzky_theta P F theta Xs (fun n x => T n (Xs n x, x)) Ys (fun n x => idpath)
               l (ds_adapted m0 mY mT) (fun n => (ds_step_measurable mT) n (ds_adapted m0 mY mT n)) hce hs
               alpha beta gamma ha0 hb0 hc0 hT ha lb hb hc).
    Qed.
  End Current.

  (** * 2. Random maps of the history *)

  Section History.
    Context (T : nat -> (nat -> R) * X -> R).

    Local Notation Hs := (ds_history X0 T Ys).

    (** The process: the last entry of the history. *)
    Local Notation Xs := (fun n x => Hs n x n).

    Lemma history_step_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
        (mT : forall n, @IsMeasurableMap ((nat -> R) * X) R
                        (@measurable_prod (nat -> R) X measurable_seq (F n)) _ (T n))
        (n : nat)
      (mH : forall k, @IsMeasurableMap X R (F n) _ (fun x => Hs n x k))
      : @IsMeasurableMap X R (F n) _ (fun x => T n (Hs n x, x)).
    Proof.
      pose proof (@measurable_into_seq R _ X (F n) _ (Hs n) mH) as mh.
      pose proof (@measurable_pair X (nat -> R) X (F n) _ measurable_seq (F n) _ _ _ idmap mh
                    (measurable_idmap (H := F n))) as p.
      exact (@measurable_compose X _ R (F n) measurable_prod _ _ (T n) p (mT n)).
    Qed.

    Lemma history_measurable `{lem : ExcludedMiddle} `{ua : Univalence}
        (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (mT : forall n, @IsMeasurableMap ((nat -> R) * X) R
                        (@measurable_prod (nat -> R) X measurable_seq (F n)) _ (T n))
        (n k : nat) : @IsMeasurableMap X R (F n) _ (fun x => Hs n x k).
    Proof.
      revert k. induction n as [| n IH]; intros k; [exact m0 |].
      cbn. destruct (dec (k <= n)%nat) as [c | c]; [exact (up n (IH k)) |].
      exact (measurable_real_plus (H := F (S n)) _ _
               (IsMeasurableMap0 := up n (history_step_measurable mT n IH))
               (IsMeasurableMap1 := mY n)).
    Qed.

    Lemma history_succ (n : nat) (x : X) : Xs (S n) x = T n (Hs n x, x) + Ys n x.
    Proof.
      cbn. destruct (dec (S n <= n)%nat) as [c | c]; [destruct (lt_irrefl _ c) | reflexivity].
    Qed.

    Theorem dvoretzky_history_ae `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
        (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
        (mT : forall n, @IsMeasurableMap ((nat -> R) * X) R
                        (@measurable_prod (nat -> R) X measurable_seq (F n)) _ (T n))
        (alpha beta gamma : nat -> X -> R)
      (ha0 : forall n, ae (pmeasure P) (fun x => 0 ≤ alpha n x))
      (hb0 : forall n, ae (pmeasure P) (fun x => 0 ≤ beta n x))
      (hc0 : forall n, ae (pmeasure P) (fun x => 0 ≤ gamma n x))
      (hT : forall n, ae (pmeasure P) (fun x => Rabs (T n (Hs n x, x) - theta)
              ≤ Rmax (alpha n x) ((1 + beta n x) * Rabs (Xs n x - theta) - gamma n x)))
      (ha : ae (pmeasure P) (fun x => Un_cv (fun n => alpha n x) 0))
      (hb : ae (pmeasure P) (fun x => {lb : R & infinite_sum (fun n => beta n x) lb}))
      (hc : ae (pmeasure P) (fun x => cv_infty (sum_range (fun n => gamma n x))))
      : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
    Proof.
      exact (dvoretzky_theta_ae P F theta Xs (fun n x => T n (Hs n x, x)) Ys
               history_succ
               l (fun n => (history_measurable m0 mY mT) n n) (fun n => (history_step_measurable mT) n (history_measurable m0 mY mT n)) hce hs
               alpha beta gamma ha0 hb0 hc0 hT ha hb hc).
    Qed.

    Corollary dvoretzky_history `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
        `{hY : forall n, IsLp (pmeasure P) 2 (Ys n)} (m0 : @IsMeasurableMap X R (F 0) _ X0)
        (mY : forall n, @IsMeasurableMap X R (F (S n)) _ (Ys n))
        (hce : forall n, cond_exp (pmeasure P) (F n) (filtration_sigma n) (filtration_sub n)
                       (l2_class (pmeasure P) (Ys n)) = zero_l2 (pmeasure P))
        (hs : infinite_sum (fun n => l2_inner (pmeasure P) (Ys n) (Ys n)) l)
        (mT : forall n, @IsMeasurableMap ((nat -> R) * X) R
                        (@measurable_prod (nat -> R) X measurable_seq (F n)) _ (T n))
        (alpha beta gamma : nat -> R)
      (ha0 : forall n, 0 ≤ alpha n) (hb0 : forall n, 0 ≤ beta n) (hc0 : forall n, 0 ≤ gamma n)
      (hT : forall n x, Rabs (T n (Hs n x, x) - theta)
              ≤ Rmax (alpha n) ((1 + beta n) * Rabs (Xs n x - theta) - gamma n))
      (ha : Un_cv alpha 0) (lb : R) (hb : infinite_sum beta lb) (hc : cv_infty (sum_range gamma))
      : ae (pmeasure P) (fun x => Un_cv (fun n => Xs n x) theta).
    Proof.
      exact (dvoretzky_theta P F theta Xs (fun n x => T n (Hs n x, x)) Ys
               history_succ
               l (fun n => (history_measurable m0 mY mT) n n) (fun n => (history_step_measurable mT) n (history_measurable m0 mY mT n)) hce hs
               alpha beta gamma ha0 hb0 hc0 hT ha lb hb hc).
    Qed.
  End History.
End Setting.

(** * 3. Examples *)

Example ds_process_zero {X : Type} (X0 : X -> R) (T : nat -> R * X -> R) (Y : nat -> X -> R)
  : ds_process X0 T Y 0 = X0 := idpath.

Example ds_history_zero {X : Type} (X0 : X -> R) (T : nat -> (nat -> R) * X -> R)
  (Y : nat -> X -> R) (x : X) (k : nat)
  : ds_history X0 T Y 0 x k = X0 x := idpath.

(** After one step the history holds [X₀] at zero and [X₁] from one on. *)
Example ds_history_one {X : Type} (X0 : X -> R) (T : nat -> (nat -> R) * X -> R)
  (Y : nat -> X -> R) (x : X)
  : (ds_history X0 T Y 1 x 0 = X0 x)
    * (ds_history X0 T Y 1 x 2 = T 0 (fun _ => X0 x, x) + Y 0 x)
  := (idpath, idpath).
