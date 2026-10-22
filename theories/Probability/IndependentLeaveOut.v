(** One term of an independent sequence against the others. Let [f] be
    an independent sequence of random variables and [i < n]. The
    intersections of [f k⁻¹(A k)] over [k < n], [k ≠ i], form a
    π-system, and on it the finite measures [U ↦ P (U ∩ W)] and
    [U ↦ P W · P U] agree for every [W = f i⁻¹(B)], by mutual
    independence with the index [i] dropped
    ([leave_out_independent]); so they agree on the σ-algebra it
    generates ([generated_leave_out_independent]). Every [f k] with
    [k < n], [k ≠ i] is measurable for that σ-algebra, so is the sum of
    those terms, and a function of that sum is independent of a
    function of [f i] ([leave_out_sum_independent]), and the expectation
    of their product is the product of the expectations
    ([expectation_leave_out_product]). For [E (f i) = 0] and
    [E (f i)² = 1] and a bounded continuous [u], that gives
    [E [u (S) f i] = 0] and [E [u (S) (f i)²] = E u (S)], with [S] the
    sum without [f i] ([leave_out_moments]).

    As in IndependentBlock, which this file follows with a block of
    indices before [n] instead of the indices below [n], the generated
    σ-algebra is read below the σ-algebra of [X], and Dynkin's theorem
    at every universe needs [HasTrChoice 0 nat]. Each measurability
    proof of a map [R → R] is built where it is used, by
    [borel_continuous_R] for a continuous one: one proof shared
    between the independence and an integrability fixes universes that
    the two cannot both meet.

    Original; Durrett, *Probability: Theory and Examples*, Theorem 2.1.7
    (the π-λ route to grouping independent variables), for the
    statement.

    Contents:
    1. The events of the other terms
    2. They are independent of the left-out term
    3. The sum of the other terms
    4. Moments of the left-out term
    5. Examples

    Layer: Probability.
    Dependencies: Independence, FiniteSelection, IndependentComplements,
    IndependentProduct, IndependentBlock, LebesgueExpectation,
    ProbabilityMeasure; Measure Integrable, MeasureUnique,
    SigmaGenerated, PiLambda, FiniteMeasure, MeasurableReal,
    MeasurableMap, Borel, SigmaAlgebra; Analysis Continuity; Reals
    Axioms, Ring; Hierarchy
    Operations, Notations, HPropLattice, Subsets, RangeSum; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.Core, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core Projective.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets RangeSum.
From Quince.Reals Require Import Axioms Ring Abs.
From Quince.Analysis Require Import Continuity.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal
  FiniteMeasure PiLambda SigmaGenerated MeasureUnique.
From Quince.Measure Require Import Integrable.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSelection
  Independence IndependentComplements IndependentProduct IndependentBlock.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The events of the other terms *)

(** All indices but [i]. *)
Definition all_but (i : nat) : nat -> Bool := sel_drop (fun _ => true) i.

(** The events [∩ f k⁻¹(A k)] over [k < n], [k ≠ i], for Borel [A]. *)
Definition leave_out_event {X : Type} (f : nat -> X -> R) (n i : nat) (U : X -> HProp) : Type
  := {A : nat -> R -> HProp & ((forall k, is_measurable (A k))
        * (U = sel_inter (fun k => preimage (f k) (A k)) (all_but i) n))%type}.

(** The sum of [f k x] over [k < n], [k ≠ i]. *)
Definition leave_out_sum {X : Type} (f : nat -> X -> R) (n i : nat) (x : X) : R
  := sum_range (fun k => if all_but i k then f k x else 0) n.

(** A sum is the leave-out sum plus the left-out term. *)
Lemma leave_out_split (g : nat -> R) (n i : nat) (lt : (i < n)%nat)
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
    rewrite e. ring_paths.
  - assert (l : (i < n)%nat).
    { destruct (leq_succ_dichotomy lt) as [p | l]; [| exact l].
      destruct (ne (ap nat_pred p)). }
    rewrite (IH l). change (all_but i n) with (sel_drop (fun _ => true) i n).
    rewrite (sel_drop_ne _ i n (fun q => ne q^)). ring_paths.
Qed.

Section LeaveOut.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentRVSeq P f)
    (n i : nat) (lt : (i < n)%nat).

  Lemma all_but_i : all_but i i = false.
  Proof. unfold all_but, sel_drop. destruct (dec (i = i)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

  Lemma all_but_ne (k : nat) (ne : k <> i) : all_but i k = true.
  Proof. exact (sel_drop_ne _ i k ne). Qed.

  Global Instance ispisystem_leave_out : IsPiSystem (leave_out_event f n i).
  Proof.
    intros U V [A [mA eU]] [B [mB eV]].
    refine ((fun k => A k ⊓ B k); ((fun k => measurable_meet _ _ (mA k) (mB k)), _)).
    rewrite eU, eV. exact (sel_inter_meet _ _ _ n).
  Qed.

  Lemma measurable_leave_out (U : X -> HProp) (b : leave_out_event f n i U) : is_measurable U.
  Proof.
    destruct b as [A [mA e]]. rewrite e.
    exact (measurable_sel_inter _ (fun k => hm k _ (mA k)) _ n).
  Qed.

  (** * 2. They are independent of the left-out term *)

  Lemma leave_out_independent (B : R -> HProp) (mB : is_measurable B)
    (U : X -> HProp) (b : leave_out_event f n i U)
    : P (U ⊓ preimage (f i) B) = P (preimage (f i) B) * P U.
  Proof.
    destruct b as [A [mA e]].
    set (A' := seq_update A i B).
    assert (mA' : forall k, is_measurable (A' k)).
    { intros k. unfold A', seq_update. destruct (dec (k = i)); [exact mB | exact (mA k)]. }
    assert (agree : forall k, (k < n)%nat -> all_but i k = true
                    -> preimage (f k) (A' k) = preimage (f k) (A k)).
    { intros k _ t. unfold A'. rewrite update_ne; [reflexivity |].
      intros q. rewrite q, all_but_i in t. exact (false_ne_true t). }
    pose proof (hi A' mA' (fun _ => true) n) as M1.
    pose proof (hi A mA (all_but i) n) as M0.
    rewrite (sel_inter_drop _ (fun _ => true) i n idpath lt) in M1.
    rewrite (sel_prod_drop _ (fun _ => true) i n idpath lt) in M1.
    change (sel_drop (fun _ => true) i) with (all_but i) in M1.
    rewrite (sel_inter_congr _ _ (all_but i) n agree) in M1.
    rewrite (sel_prod_congr _ (fun k => P (preimage (f k) (A k))) (all_but i) n
               (fun k l t => ap P (agree k l t))) in M1.
    rewrite <- M0, <- e in M1. unfold A' in M1. rewrite update_eq in M1.
    rewrite M1. apply Rmult_comm.
  Qed.

  Theorem generated_leave_out_independent (B : R -> HProp) (mB : is_measurable B)
    (U : X -> HProp) (g : measurable_generated (leave_out_event f n i) U)
    : P (U ⊓ preimage (f i) B) = P U * P (preimage (f i) B).
  Proof.
    set (W := preimage (f i) B).
    assert (mW : is_measurable W) by exact (hm i B mB).
    assert (pW : 0 ≤ P W) by exact (measure_nonneg W mW).
    pose proof (isfinitemeasure_restrict W mW P) as i1.
    pose proof (isfinitemeasure_scal (P W) pW P) as i2.
    assert (htop : P (⊤ ⊓ W) = P W * P ⊤).
    { rewrite probability_top.
      assert (t : ⊤ ⊓ W = W) by (apply path_subset; intros x u; [exact (snd u) | exact (tt, u)]).
      rewrite t. ring_paths. }
    pose proof (measure_unique_choice (fun U => P (U ⊓ W)) (fun U => P W * P U)
                  (leave_out_event f n i) measurable_leave_out
                  (fun V b => leave_out_independent B mB V b) htop U g) as q.
    cbv beta in q. rewrite q. apply Rmult_comm.
  Qed.

  (** * 3. The sum of the other terms *)

  Lemma measurable_leave_out_term (k : nat) (lk : (k < n)%nat) (ne : k <> i)
    : @IsMeasurableMap X R (measurable_generated (leave_out_event f n i)) _ (f k).
  Proof.
    intros A mA. apply generated_base.
    set (A' := seq_update (fun _ : nat => ⊤) k A).
    refine (A'; (_, _)).
    - intros j. unfold A', seq_update. destruct (dec (j = k)); [exact mA | exact measurable_top].
    - apply path_subset; intros x a.
      + apply (snd (sel_inter_iff _ _ n x)). intros j _ _. unfold A', seq_update.
        destruct (dec (j = k)) as [q | q]; [destruct q; exact a | exact tt].
      + pose proof (fst (sel_inter_iff _ _ n x) a k lk (all_but_ne k ne)) as w. cbn in w.
        unfold A' in w. rewrite update_eq in w. exact w.
  Qed.

  (** The terms pass through measurable maps [h k], as in
      IndependentBlock: composing [f k] with a map measurable between
      two universes of Borel sets keeps the generated σ-algebra below
      the σ-algebra of [X], which [independent_product] needs. *)
  Context (h : nat -> R -> R) (hh : forall k, IsMeasurableMap (h k)).

  Definition leave_out_hsum (x : X) : R
    := sum_range (fun k => if all_but i k then h k (f k x) else 0) n.

  Lemma measurable_leave_out_hsum (m : nat) (le : (m <= n)%nat)
    : @IsMeasurableMap X R (measurable_generated (leave_out_event f n i)) _
        (fun x => sum_range (fun k => if all_but i k then h k (f k x) else 0) m).
  Proof.
    pose proof (issigmaalgebra_generated (leave_out_event f n i)) as sG.
    induction m as [| m IH].
    - exact (@measurable_real_const _ _ X _ sG 0).
    - assert (lm : (m < n)%nat) by exact le.
      assert (mt : @IsMeasurableMap X R (measurable_generated (leave_out_event f n i)) _
                     (fun x => if all_but i m then h m (f m x) else 0)).
      { destruct (dec (m = i)) as [e | ne].
        - destruct e^. rewrite all_but_i. exact (@measurable_real_const _ _ X _ sG 0).
        - rewrite (all_but_ne m ne).
          exact (@measurable_compose X R R _ _ _ (f m) (h m) (measurable_leave_out_term m lm ne)
                   (hh m)). }
      exact (@measurable_real_plus _ _ X _ sG _ _
               (IH (leq_trans (leq_succ_r (leq_refl m)) le)) mt).
  Qed.

  (** A function [u] of the other terms and a function [v] of [X i]
      are independent. The measurability of [u] comes from the caller,
      as that of [h] does: a proof built here (through rays, for a
      continuous [u]) fixes universes that [independent_product] cannot
      then meet. *)
  Theorem leave_out_sum_independent (u v : R -> R) (mu : IsMeasurableMap u)
    `{!IsMeasurableMap v}
    : IndependentRV P (fun x => u (leave_out_hsum x)) (fun x => v (f i x)).
  Proof.
    intros A B mA mB.
    exact (generated_leave_out_independent (preimage v B) (IsMeasurableMap0 B mB)
             (preimage (fun x => u (leave_out_hsum x)) A)
             (@measurable_compose X R R _ _ _ leave_out_hsum u
                (measurable_leave_out_hsum n (leq_refl n)) mu A mA)).
  Qed.

  (** So the expectation of their product is the product of the
      expectations. *)
  Theorem expectation_leave_out_product (u v : R -> R) (mu : IsMeasurableMap u)
    `{!IsMeasurableMap v}
    (iu : IsIntegrable (pmeasure P) (fun x => u (leave_out_hsum x)))
    (iv : IsIntegrable (pmeasure P) (fun x => v (f i x)))
    : expectation P (fun x => u (leave_out_hsum x) * v (f i x))
      = expectation P (fun x => u (leave_out_hsum x)) * expectation P (fun x => v (f i x)).
  Proof.
    exact (snd (independent_product P _ _ (leave_out_sum_independent u v mu))).
  Qed.

End LeaveOut.

(** * 4. Moments of the left-out term *)

Section Moments.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}.

  (** For a bounded continuous [u], [E [u (Sᵢ) Xᵢ] = 0] and
      [E [u (Sᵢ) Xᵢ²] = E u (Sᵢ)], where [Sᵢ] is the sum without
      [X i]. *)
  Lemma leave_out_moments (f : nat -> X -> R) (hm : forall k, IsMeasurableMap (f k))
    (hi : IndependentRVSeq P f) (n i : nat) (lt : (i < n)%nat) (u : R -> R)
    (cu : forall y, continuity_pt u y) (B : R) (hb : forall y, Rabs (u y) ≤ B)
    (hint1 : IsIntegrable (pmeasure P) (f i))
    (hint2 : IsIntegrable (pmeasure P) (fun x => f i x * f i x))
    (hmean : expectation P (f i) = 0) (hvar : expectation P (fun x => f i x * f i x) = 1)
    : (expectation P (fun x => u (leave_out_sum f n i x) * f i x) = 0)
      * (expectation P (fun x => u (leave_out_sum f n i x) * (f i x * f i x))
         = expectation P (fun x => u (leave_out_sum f n i x))).
  Proof.
    (* Every measurability proof is built where it is used, each at
       its own universes; a shared one fixes universes that the
       independence and the integrability cannot both meet. *)
    simple refine (let e0 := expectation_leave_out_product P f hm hi n i lt (fun _ y => y)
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
    simple refine (let e1 := expectation_leave_out_product P f hm hi n i lt (fun _ y => y)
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
    split.
    - refine (e0 @ _). change (expectation P (fun x => u (leave_out_sum f n i x))
                                 * expectation P (f i) = 0).
      rewrite hmean. ring_paths.
    - refine (e1 @ _).
      change (expectation P (fun x => u (leave_out_sum f n i x))
              * expectation P (fun x => f i x * f i x)
              = expectation P (fun x => u (leave_out_sum f n i x))).
      rewrite hvar. ring_paths.
  Qed.

End Moments.

(** * 5. Examples *)

Example all_but_at : all_but 2 2 = false := idpath.

Example leave_out_sum_two {X : Type} (f : nat -> X -> R) (x : X)
  : leave_out_sum f 2 0 x = 0 + 0 + f 1%nat x
  := idpath.
