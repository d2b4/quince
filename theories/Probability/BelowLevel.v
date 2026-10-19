(** Events that an adapted process stays at most a level, and
    indicators. [below B k t] holds where [B₀, ..., Bₜ] are at most [k];
    it is defined by recursion on [t], is in [Fₜ] when [B] is adapted to
    [F], gives [Bₜ ≤ k], and holds for every [t] where every [Bₙ] is at
    most [k]. The indicator of a meet is the product of the indicators,
    and the real indicator is its own square and at most [1]. Examples:
    the event at [0].

    Re-proved from FormalML QLearn/Tsitsiklis (the events [tau_coll]
    and [tau_int] and the indicators [IB] inside [lemma1_alpha_beta];
    lines 162-300 read; the module names no author; IBM's FormalML
    project).
    Changes: the event by recursion on [t] rather than as an
    intersection of a collection indexed by [j ≤ t]; the bound [≤ k]
    rather than [< k].

    Contents:
    1. The events
    2. Indicators
    3. Examples

    Layer: Probability.
    Dependencies: Filtration; Measure IndicatorReal, SimpleIntegral,
    MeasurableReal, ExtendedReal, Borel, MeasurableMap, SigmaAlgebra;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities, Abs;
    Hierarchy Operations, Notations, Orders, OrderedRing, HPropLattice,
    Subsets; HoTT Basics, Types, Truncations, ExcludedMiddle.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal MeasurableReal
  SimpleIntegral IndicatorReal.
From Quince.Probability Require Import Filtration.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. The events *)

(** [B₀ x, ..., Bₜ x] are at most [k]. *)
Fixpoint below {X : Type} (B : nat -> X -> R) (k : R) (t : nat) : X -> HProp
  := match t with
     | O => preimage (B O) (ray_le k)
     | S t => below B k t ⊓ preimage (B (S t)) (ray_le k)
     end.

Lemma below_le {X : Type} (B : nat -> X -> R) (k : R) (t : nat) (x : X) (h : below B k t x) : B t x ≤ k.
Proof. destruct t as [| t]; [exact h | exact (snd h)]. Qed.

Lemma below_all {X : Type} (B : nat -> X -> R) (k : R) (x : X) (h : forall n, B n x ≤ k) (t : nat)
  : below B k t x.
Proof. induction t as [| t IH]; [exact (h O) | exact (IH, h (S t))]. Qed.

Section Events.
  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (F : nat -> (X -> HProp) -> Type) `{!IsFiltration F} (B : nat -> X -> R) (mB : IsAdapted F B).

  Lemma below_mem (k : R) (t : nat) : F t (below B k t).
  Proof.
    induction t as [| t IH].
    - exact (measurable_real_le (H1 := F O) (B O) (IsMeasurableMap0 := mB O) k).
    - exact (@measurable_meet X (F (S t)) _ _ _ _ _ (filtration_succ t _ IH)
               (measurable_real_le (H1 := F (S t)) (B (S t)) (IsMeasurableMap0 := mB (S t)) k)).
  Qed.

  (** * 2. Indicators *)

  Lemma indicator_meet (A C : X -> HProp) (x : X) : indicator A x * indicator C x = indicator (A ⊓ C) x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (indicator_in A x a), ennreal_mult_one_l. destruct (LEM (C x) _) as [c | nc].
      + rewrite (indicator_in C x c). exact (indicator_in (A ⊓ C) x (a, c))^.
      + rewrite (indicator_out C x nc). exact (indicator_out (A ⊓ C) x (fun w => nc (snd w)))^.
    - rewrite (indicator_out A x na), ennreal_mult_zero_l.
      exact (indicator_out (A ⊓ C) x (fun w => na (fst w)))^.
  Qed.

  Lemma rind_abs (A : X -> HProp) (x : X) : Rabs (rind A x) ≤ 1.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (rind_in A x a), (Rabs_pos_eq (1 : R) ltac:(linarith)). exact (Rle_refl _).
    - rewrite (rind_out A x na), (Rabs_pos_eq (0 : R) (Rle_refl _)). linarith.
  Qed.

  Lemma rind_square (A : X -> HProp) (x : X) : rind A x * rind A x = rind A x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (rind_in A x a). ring_paths.
    - rewrite (rind_out A x na). ring_paths.
  Qed.
End Events.

(** * 3. Examples *)

Example below_zero {X : Type} (B : nat -> X -> R) (k : R) (x : X)
  : below B k O x = Build_HProp (B O x ≤ k) := idpath.

Example below_succ {X : Type} (B : nat -> X -> R) (k : R) (t : nat)
  : below B k (S t) = below B k t ⊓ preimage (B (S t)) (ray_le k) := idpath.
