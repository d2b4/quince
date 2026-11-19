(** Independence of a selection of terms of an independent sequence
    from a term it leaves out, for the σ-algebra the selection
    generates. Let [f] be an independent sequence of variables in a
    measurable space [Z] (real random variables are the case [Z := R]),
    [s] a selection of indices and [j] an index that [s] takes below
    [n] (it holds when [s j = false], or [n ≤ j]: [LeavesOut]). The
    intersections of [f k⁻¹(A k)] over [k < n] with [s k = true] and
    measurable [A k] form a π-system, and on it the finite measures
    [U ↦ P (U ∩ W)] and [U ↦ P W · P U] agree for every
    [W = f j⁻¹(B)], by mutual independence
    ([select_independent]); so they agree on the σ-algebra it generates
    ([Measure/MeasureUnique], [generated_select_independent]), for which
    every selected [f k] with [k < n] is measurable
    ([measurable_select_term]). A block [k < n] against the next term
    [f n] is the selection of every index ([generated_block_independent]);
    one term against the others is IndependentLeaveOut.

    The generated σ-algebra is read below the σ-algebra of [X] here:
    independence is taken at a universe of Borel sets below the one
    [X]'s measurable maps use, while measurability for the generated
    σ-algebra extends from rays to Borel sets only at a universe above
    it. Dynkin's theorem at every universe ([measure_unique_choice])
    needs countable choice for sets, so this file takes
    [HasTrChoice 0 nat] as a section hypothesis. Expectations of
    products need none of this (IndependentBlock).

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of January 11, 2019), Theorem 2.1.9 (p. 47), for the
    statement, in its case of two groups, the selected terms below [n]
    and the single term [f j], whose events [f j⁻¹(B)] for measurable
    [B] are taken directly, as they form [σ(f j)]; by the π-λ
    argument of the proof of Theorem 2.1.7 (p. 46), on the π-system of
    the selected intersections, for one π-system against one fixed
    event. [measurable_select_term] is the step [fᵢ(...) ∈ Gᵢ] of the
    proof of Theorem 2.1.10 (p. 47).

    Contents:
    1. Selections that leave an index out
    2. The selected events
    3. They are independent of the left-out term
    4. Measurability for the selection's σ-algebra
    5. Blocks

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations BoundedLattice HPropLattice Subsets RangeSum
  Projective Update CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Integrable
  FiniteMeasure PiLambda SigmaGenerated MeasureUnique.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSelection
  Independence.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Selections that leave an index out *)

(** No index [k < n] that [s] selects is [j]. *)
Definition LeavesOut (s : nat -> Bool) (n j : nat) : Type
  := forall k, (k < n)%nat -> s k = true -> k <> j.

Lemma leaves_out_false (s : nat -> Bool) (n j : nat) (e : s j = false) : LeavesOut s n j.
Proof. intros k _ t q. destruct q. exact (false_ne_true (e^ @ t)). Qed.

Lemma leaves_out_ge (s : nat -> Bool) (n j : nat) (le : (n <= j)%nat) : LeavesOut s n j.
Proof. intros k lt _ q. destruct q. exact (lt_irrefl k (leq_trans lt le)). Qed.

(** The indices [k < n] that [s] selects, and [j]. *)
Definition sel_with (s : nat -> Bool) (n j : nat) : nat -> Bool
  := fun k => match dec (k = j) with
              | inl _ => true
              | inr _ => if dec (k < n)%nat then s k else false
              end.

Lemma sel_with_at (s : nat -> Bool) (n j : nat) : sel_with s n j j = true.
Proof. unfold sel_with. destruct (dec (j = j)) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

(** With [j] left out again, it selects the events [s] does below [n]. *)
Lemma sel_with_drop `{ua : Univalence} {X : Type} (U : nat -> X -> HProp) (s : nat -> Bool)
  (n j N : nat) (hj : LeavesOut s n j) (le : (n <= N)%nat)
  : sel_inter U (sel_drop (sel_with s n j) j) N = sel_inter U s n.
Proof.
  apply path_subset; intros x a.
  - apply (snd (sel_inter_iff U s n x)). intros k lt t.
    apply (fst (sel_inter_iff U _ N x) a k (leq_trans lt le)).
    rewrite (sel_drop_ne _ j k (hj k lt t)). unfold sel_with.
    destruct (dec (k = j)) as [q | _]; [destruct (hj k lt t q) |].
    destruct (dec (k < n)%nat) as [_ | c]; [exact t | destruct (c lt)].
  - apply (snd (sel_inter_iff U _ N x)). intros k _ t.
    unfold sel_drop, sel_with in t. destruct (dec (k = j)) as [_ | _]; [destruct (false_ne_true t) |].
    destruct (dec (k < n)%nat) as [lt | _]; [| destruct (false_ne_true t)].
    exact (fst (sel_inter_iff U s n x) a k lt t).
Qed.

Example sel_with_example : sel_with (fun _ => true) 2 5 3 = false := idpath.

(** * 2. The selected events *)

(** The events [∩ f k⁻¹(A k)] over [k < n] with [s k = true], for measurable [A]. *)
Definition select_event {X Z : Type} `{Measurable Z} (f : nat -> X -> Z) (s : nat -> Bool)
  (n : nat) (U : X -> HProp) : Type
  := {A : nat -> Z -> HProp & ((forall k, is_measurable (A k))
        * (U = sel_inter (fun k => preimage (f k) (A k)) s n))%type}.

Example select_event_zero {X Z : Type} `{IsSigmaAlgebra Z} (f : nat -> X -> Z)
  (s : nat -> Bool)
  : select_event f s 0 ⊤
  := ((fun _ => ⊤); ((fun _ => measurable_top), idpath)).

Section Selection.

  Global Instance ispisystem_select `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Z : Type} {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (f : nat -> X -> Z)
      (s : nat -> Bool) (n : nat) : IsPiSystem (select_event f s n).
  Proof.
    intros U V [A [mA eU]] [B [mB eV]].
    refine ((fun k => A k ⊓ B k); ((fun k => measurable_meet _ _ (mA k) (mB k)), _)).
    rewrite eU, eV. exact (sel_inter_meet _ _ _ n).
  Qed.

  Lemma measurable_select_event `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} {Z : Type} {H1 : Measurable Z}
      (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k)) (s : nat -> Bool) (n : nat)
      (U : X -> HProp) (b : select_event f s n U) : is_measurable U.
  Proof.
    destruct b as [A [mA e]]. rewrite e.
    exact (measurable_sel_inter _ (fun k => hm k _ (mA k)) _ n).
  Qed.

  (** * 3. They are independent of the left-out term *)

  Lemma select_independent `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) {Z : Type} {H1 : Measurable Z} (f : nat -> X -> Z)
      (hi : IndependentSeq P f) (s : nat -> Bool) (n : nat)
      (j : nat) (hj : LeavesOut s n j) (B : Z -> HProp)
    (mB : is_measurable B) (U : X -> HProp) (b : select_event f s n U)
    : P (U ⊓ preimage (f j) B) = P (preimage (f j) B) * P U.
  Proof.
    destruct b as [A [mA e]].
    set (A' := update A j B).
    assert (mA' : forall k, is_measurable (A' k)).
    { intros k. unfold A', update. destruct (dec_paths j k) as [q | _]; [destruct q; exact mB | exact (mA k)]. }
    assert (lj : (j < n + S j)%nat) by exact (leq_add_l (S j) n).
    assert (agree : forall k, (k < n + S j)%nat -> sel_drop (sel_with s n j) j k = true
                    -> preimage (f k) (A' k) = preimage (f k) (A k)).
    { intros k _ t. unfold A'. rewrite update_other; [reflexivity |].
      intros q. rewrite <- q in t. unfold sel_drop in t.
      destruct (dec (j = j)) as [_ | c]; [exact (false_ne_true t) | exact (c idpath)]. }
    pose proof (hi A' mA' (sel_with s n j) (n + S j)%nat) as M1.
    pose proof (hi A mA (sel_drop (sel_with s n j) j) (n + S j)%nat) as M0.
    rewrite (sel_inter_drop _ _ j _ (sel_with_at s n j) lj) in M1.
    rewrite (sel_prod_drop _ _ j _ (sel_with_at s n j) lj) in M1.
    rewrite (sel_inter_congr _ _ _ _ agree) in M1.
    rewrite (sel_prod_congr _ (fun k => P (preimage (f k) (A k))) _ _
               (fun k l t => ap P (agree k l t))) in M1.
    rewrite <- M0 in M1.
    rewrite (sel_with_drop _ s n j _ hj (leq_add_r n (S j))), <- e in M1.
    unfold A' in M1. rewrite update_same in M1.
    rewrite M1. apply Rmult_comm.
  Qed.

  Theorem generated_select_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} {Z : Type}
      {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (f : nat -> X -> Z)
      (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f) (s : nat -> Bool) (n : nat)
      (j : nat) (hj : LeavesOut s n j) (B : Z -> HProp)
    (mB : is_measurable B) (U : X -> HProp) (g : measurable_generated (select_event f s n) U)
    : P (U ⊓ preimage (f j) B) = P U * P (preimage (f j) B).
  Proof.
    set (W := preimage (f j) B).
    assert (mW : is_measurable W) by exact (hm j B mB).
    assert (pW : 0 ≤ P W) by exact (measure_nonneg W mW).
    pose proof (isfinitemeasure_restrict W mW P) as i1.
    pose proof (isfinitemeasure_scal (P W) pW P) as i2.
    assert (htop : P (⊤ ⊓ W) = P W * P ⊤).
    { rewrite probability_top.
      rewrite meet_top_l. cring_paths. }
    pose proof (measure_unique_choice (fun U => P (U ⊓ W)) (fun U => P W * P U)
                  (select_event f s n) (measurable_select_event f hm s n)
                  (fun V b => (select_independent P f hi s n) j hj B mB V b) htop U g) as q.
    cbv beta in q. rewrite q. apply Rmult_comm.
  Qed.

  (** * 4. Measurability for the selection's σ-algebra *)

  Lemma measurable_select_term `{ua : Univalence}
      {X : Type} {Z : Type} {H1 : Measurable Z} `{H2 : !IsSigmaAlgebra Z} (f : nat -> X -> Z)
      (s : nat -> Bool) (n : nat) (k : nat) (lk : (k < n)%nat) (sk : s k = true)
    : @IsMeasurableMap X Z (measurable_generated (select_event f s n)) _ (f k).
  Proof.
    intros A mA. apply generated_base.
    set (A' := update (fun _ : nat => ⊤) k A).
    refine (A'; (_, _)).
    - intros j. unfold A', update. destruct (dec_paths k j) as [q | _]; [destruct q; exact mA | exact measurable_top].
    - apply path_subset; intros x a.
      + apply (snd (sel_inter_iff _ _ n x)). intros j _ _. unfold A', update.
        destruct (dec_paths k j) as [q | q]; [destruct q; exact a | exact tt].
      + pose proof (fst (sel_inter_iff _ _ n x) a k lk sk) as w. cbn in w.
        unfold A' in w. rewrite update_same in w. exact w.
  Qed.

End Selection.

(** * 5. Blocks *)

(** The terms before [n], as a block, against [f n]. *)
Corollary generated_block_independent `{lem : ExcludedMiddle} `{ua : Univalence}
    `{HasTrChoice 0 nat}
  {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
  {Z : Type} `{IsSigmaAlgebra Z}
  (f : nat -> X -> Z) (hm : forall k, IsMeasurableMap (f k)) (hi : IndependentSeq P f)
  (n : nat) (B : Z -> HProp) (mB : is_measurable B)
  (U : X -> HProp) (g : measurable_generated (select_event f (fun _ => true) n) U)
  : P (U ⊓ preimage (f n) B) = P U * P (preimage (f n) B).
Proof.
  exact (generated_select_independent P f hm hi (fun _ => true) n n
           (leaves_out_ge _ n n (leq_refl n)) B mB U g).
Qed.
