(** One term of an independent sequence against the others. Let [f] be
    an independent sequence of random variables and [i < n]. The
    indices below [n] but [i] are a selection that leaves [i] out
    ([all_but]), so by IndependentSelection the σ-algebra their events
    generate is independent of [f i]. Every [f k] with [k < n],
    [k ≠ i] is measurable for that σ-algebra, so is the sum of those
    terms, and a function of that sum is independent of a function of
    [f i] ([leave_out_sum_independent]), and the expectation of their
    product is the product of the expectations
    ([expectation_leave_out_product]). For a bounded continuous [u],
    that gives [E [u (S) f i] = E u (S) E (f i)] and
    [E [u (S) (f i)²] = E u (S) E (f i)²], with [S] the sum without
    [f i] ([leave_out_moments]).

    As in IndependentSelection, the generated σ-algebra is read below
    the σ-algebra of [X], and Dynkin's theorem at every universe needs
    [HasTrChoice 0 nat]. Each measurability proof of a map [R → R] is
    built where it is used, by [borel_continuous_R] for a continuous
    one: one proof shared between the independence and an
    integrability fixes universes that the two cannot both meet.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), for the statements:
    [leave_out_sum_independent] is the case of Theorem 2.1.10 (p. 47)
    with two groups, the terms below [n] but [i], taken through [h k],
    summed and then through [u], and the term [f i] through [v];
    [expectation_leave_out_product] adds the integrable case of the
    product formula of Theorem 2.1.12 (p. 48); [leave_out_moments] is
    its case [v y = y] and [v y = y²] for a bounded continuous [u]. The
    grouping goes through Theorem 2.1.9 and the π-λ argument of the
    proof of Theorem 2.1.7 (p. 46), in IndependentSelection.

    Contents:
    1. All indices but one
    2. The sum of the other terms
    3. Moments of the left-out term
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Abs.
From Quince.Analysis Require Import Continuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal
  SigmaGenerated Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSelection
  Independence IndependentProduct IndependentSelection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. All indices but one *)

(** All indices but [i]. *)
Definition all_but (i : nat) : nat -> Bool := sel_drop (fun _ => true) i.

(** The sum of [f k x] over [k < n], [k ≠ i]. *)
Definition leave_out_sum {X : Type} (f : nat -> X -> R) (n i : nat) (x : X) : R
  := sum_range (fun k => if all_but i k then f k x else 0) n.

(** A sum is the leave-out sum plus the left-out term. *)
Lemma leave_out_split `{ua : Univalence} (g : nat -> R) (n i : nat) (lt : (i < n)%nat)
  : sum_range g n = sum_range (fun k => if all_but i k then g k else 0) n + g i.
Proof.
  induction n as [| n IH]; [destruct (not_lt_zero_r _ lt) |].
  change (sum_range g n + g n
          = sum_range (fun k => if all_but i k then g k else 0) n
            + (if all_but i n then g n else 0) + g i).
  destruct (dec (i = n)) as [e | ne].
  - destruct e. unfold all_but at 2, sel_drop.
    destruct (dec (i = i)) as [_ | q]; [| destruct (q idpath)].
    assert (e : sum_range (fun k => if all_but i k then g k else 0) i = sum_range g i).
    { exact (fold_range_ext _ _ (fun k => if all_but i k then g k else 0) g i
               (fun k l => ap (fun b : Bool => if b then g k else 0)
                             (sel_drop_ne _ i k (fun q => lt_irrefl k
                                (transport (fun w => (k < w)%nat) q^ l))))). }
    rewrite e. cring_paths.
  - assert (l : (i < n)%nat).
    { destruct (leq_succ_dichotomy lt) as [p | l]; [| exact l].
      destruct (ne (ap nat_pred p)). }
    rewrite (IH l). change (all_but i n) with (sel_drop (fun _ => true) i n).
    rewrite (sel_drop_ne _ i n (fun q => ne q^)). cring_paths.
Qed.

Section LeaveOut.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) (f : nat -> X -> R)
    (n i : nat).

  Lemma all_but_i : all_but i i = false.
  Proof. unfold all_but, sel_drop. destruct (dec (i = i)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

  Lemma all_but_ne (k : nat) (ne : k <> i) : all_but i k = true.
  Proof. exact (sel_drop_ne _ i k ne). Qed.

  Lemma leaves_out_all_but : LeavesOut (all_but i) n i.
  Proof. exact (leaves_out_false _ n i all_but_i). Qed.

  (** * 2. The sum of the other terms *)

  (** The terms pass through measurable maps [h k]: composing [f k]
      with a map measurable between
      two universes of Borel sets keeps the generated σ-algebra below
      the σ-algebra of [X], which [independent_product] needs. *)
  Context (h : nat -> R -> R).

  Definition leave_out_hsum (x : X) : R
    := sum_range (fun k => if all_but i k then h k (f k x) else 0) n.

  Lemma measurable_leave_out_hsum `{lem : ExcludedMiddle} `{ua : Univalence}
      (hh : forall k, IsMeasurableMap (h k)) (m : nat) (le : (m <= n)%nat)
    : @IsMeasurableMap X R (measurable_generated (select_event f (all_but i) n)) _
        (fun x => sum_range (fun k => if all_but i k then h k (f k x) else 0) m).
  Proof.
    pose proof (issigmaalgebra_generated (select_event f (all_but i) n)) as sG.
    induction m as [| m IH].
    - exact (@measurable_real_const X _ sG _ _ 0).
    - assert (lm : (m < n)%nat) by exact le.
      assert (mt : @IsMeasurableMap X R (measurable_generated (select_event f (all_but i) n)) _
                     (fun x => if all_but i m then h m (f m x) else 0)).
      { destruct (dec (m = i)) as [e | ne].
        - destruct e^. rewrite all_but_i. exact (@measurable_real_const X _ sG _ _ 0).
        - rewrite (all_but_ne m ne).
          exact (@measurable_compose X R R _ _ _ (f m) (h m) (measurable_select_term f (all_but i) n m lm (all_but_ne m ne))
                   (hh m)). }
      exact (@measurable_real_plus X _ sG _ _ _ _
               (IH (leq_trans (leq_succ_r (leq_refl m)) le)) mt).
  Qed.

  (** A function [u] of the other terms and a function [v] of [X i]
      are independent. The measurability of [u] comes from the caller,
      as that of [h] does: a proof built here (through rays, for a
      continuous [u]) fixes universes that [independent_product] cannot
      then meet. *)
  Theorem leave_out_sum_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hi : IndependentRVSeq P f) (hh : forall k, IsMeasurableMap (h k))
      (u v : R -> R) (mu : IsMeasurableMap u)
    `{!IsMeasurableMap v}
    : IndependentRV P (fun x => u (leave_out_hsum x)) (fun x => v (f i x)).
  Proof.
    intros A B mA mB.
    exact (generated_select_independent P f hm hi (all_but i) n i leaves_out_all_but
             (preimage v B) (IsMeasurableMap0 B mB)
             (preimage (fun x => u (leave_out_hsum x)) A)
             (@measurable_compose X R R _ _ _ leave_out_hsum u
                (measurable_leave_out_hsum hh n (leq_refl n)) mu A mA)).
  Qed.

  (** So the expectation of their product is the product of the
      expectations. *)
  Theorem expectation_leave_out_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (hm : forall k, IsMeasurableMap (f k))
      (hi : IndependentRVSeq P f) (hh : forall k, IsMeasurableMap (h k))
      (u v : R -> R) (mu : IsMeasurableMap u)
    `{!IsMeasurableMap v}
    (iu : IsIntegrable (pmeasure P) (fun x => u (leave_out_hsum x)))
    (iv : IsIntegrable (pmeasure P) (fun x => v (f i x)))
    : expectation P (fun x => u (leave_out_hsum x) * v (f i x))
      = expectation P (fun x => u (leave_out_hsum x)) * expectation P (fun x => v (f i x)).
  Proof.
    exact (snd (independent_product P _ _ (leave_out_sum_independent hm hi hh u v mu))).
  Qed.

End LeaveOut.

(** * 3. Moments of the left-out term *)

Section Moments.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R).

  (** For a bounded continuous [u], [E [u (Sᵢ) Xᵢ] = E u (Sᵢ) E Xᵢ]
      and [E [u (Sᵢ) Xᵢ²] = E u (Sᵢ) E Xᵢ²], where [Sᵢ] is the sum
      without [X i]. *)
  Lemma leave_out_moments `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (n i : nat) (u : R -> R)
    (cu : forall y, continuity_pt u y) (B : R) (hb : forall y, Rabs (u y) ≤ B)
    (hint1 : IsIntegrable (pmeasure P) (f i))
    (hint2 : IsIntegrable (pmeasure P) (fun x => f i x * f i x))
    : (expectation P (fun x => u (leave_out_sum f n i x) * f i x)
       = expectation P (fun x => u (leave_out_sum f n i x)) * expectation P (f i))
      * (expectation P (fun x => u (leave_out_sum f n i x) * (f i x * f i x))
         = expectation P (fun x => u (leave_out_sum f n i x))
           * expectation P (fun x => f i x * f i x)).
  Proof.
    (* Every measurability proof is built where it is used, each at
       its own universes; a shared one fixes universes that the
       independence and the integrability cannot both meet. *)
    simple refine (let e0 := expectation_leave_out_product P f n i (fun _ y => y) hm hi
                               (fun _ => borel_continuous_R (fun y => y)) u (fun y => y)
                               (borel_continuous_R u (IsContinuous0 := iscontinuous_of_pt u cu))
                               (IsMeasurableMap0 := borel_continuous_R (fun y => y)) _ hint1 in _).
    1,2: exact (iscontinuous_of_pt _ continuity_pt_id).
    1: refine (integrable_bounded P _ (IsMeasurableMap0 := measurable_real_continuous _ u
                 (IsContinuous0 := iscontinuous_of_pt u cu)
                 (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)) B (fun x => hb _));
       cbn beta; destruct (all_but i k);
         [exact (measurable_compose (f k) (fun y => y)
                   (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                      (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
         | exact (measurable_compose (f k) (fun _ => 0)
                   (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                      (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))].
    simple refine (let e1 := expectation_leave_out_product P f n i (fun _ y => y) hm hi
                               (fun _ => borel_continuous_R (fun y => y)) u (fun y => y * y)
                               (borel_continuous_R u (IsContinuous0 := iscontinuous_of_pt u cu))
                               (IsMeasurableMap0 := measurable_real_mult (fun y => y) (fun y => y))
                               _ hint2 in _).
    1: exact (iscontinuous_of_pt _ continuity_pt_id).
    1: refine (integrable_bounded P _ (IsMeasurableMap0 := measurable_real_continuous _ u
                 (IsContinuous0 := iscontinuous_of_pt u cu)
                 (IsMeasurableMap0 := measurable_sum_range _ (fun k => _) n)) B (fun x => hb _));
       cbn beta; destruct (all_but i k);
         [exact (measurable_compose (f k) (fun y => y)
                   (IsMeasurableMap1 := borel_continuous_R (fun y => y)
                      (IsContinuous0 := iscontinuous_of_pt _ continuity_pt_id)))
         | exact (measurable_compose (f k) (fun _ => 0)
                   (IsMeasurableMap1 := borel_continuous_R (fun _ => 0)
                      (IsContinuous0 := iscontinuous_of_pt _ (continuity_pt_const 0))))].
    exact (e0, e1).
  Qed.

End Moments.

(** * 4. Examples *)

Example all_but_at : all_but 2 2 = false := idpath.

Example leave_out_sum_two {X : Type} (f : nat -> X -> R) (x : X)
  : leave_out_sum f 2 0 x = 0 + 0 + f 1%nat x
  := idpath.
