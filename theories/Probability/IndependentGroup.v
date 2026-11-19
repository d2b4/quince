(** Measurable functions of disjoint sets of coordinates of an
    independent sequence are independent. Let [Z] be an independent
    sequence of real random variables and [c] label the indices [j < n]
    with natural numbers. For each label [i], the masked vector
    [group_vec Z c n i], whose coordinate [j] is [Z j] when [c j = i] and
    [0] otherwise, is a random vector in [Fin n -> R]; these vectors
    form an independent sequence ([independent_group_vec]), so measurable
    functions of them are independent random variables
    ([independent_group_map]).

    The events [∩ Z j⁻¹(A j)] over the [j < n] labelled [i] form a
    π-system holding [⊤] ([group_event]); chosen one for each label they
    are mutually independent ([group_event_independent]), as their
    intersection over a selection of labels is the intersection over the
    union of the labels' coordinates, and the product regroups by label
    (FibreSelection's [sel_prod_fibres]). Probability/IndependentGenerated extends this
    to the σ-algebras they generate ([group_independent]), for which
    each masked vector is measurable ([measurable_group_vec]).

    Original, following Durrett, *Probability: Theory and Examples*,
    5th edition (version of January 11, 2019), Theorems 2.1.9 and 2.1.10
    and their proofs (p. 47): the π-system of intersections over a
    block, then measurable functions of the blocks. Theorem 2.1.9 is
    proved here only for the σ-algebras of blocks of one independent
    sequence of real variables, not for any independent σ-algebras
    [F_{i,j}] (map row (d3d2b)), and 2.1.10's [fᵢ] on [R^{m(i)}] are
    measurable functions of masked vectors in [R^n]. This is the grouping
    step of the route of docs/hints/22-statistics.md to Cochran's
    theorem.

    Contents:
    1. The events of one label
    2. Independence of the labels' σ-algebras
    3. The masked vectors

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat Operations Notations Lattice BoundedLattice HPropLattice
  Subsets Update Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel PiLambda SigmaGenerated
  MeasureUnique VecSigma.
From Quince.Probability Require Import ProbabilityMeasure FiniteSelection Independence
  IndependentSample IndependentGenerated FibreSelection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The events of one label *)

(** The events [∩ Z j⁻¹(A j)] over the [j < n] labelled [i], for Borel
    [A]. *)
Definition group_event `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n i : nat)
  (U : X -> HProp) : Type
  := {A : nat -> R -> HProp & ((forall j, is_measurable (A j))
        * (U = sel_inter (fun j => preimage (Z j) (A j)) (fibre_sel c i) n))%type}.

(** With no coordinates, the one event of a label is [⊤]. *)
Example group_event_none `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (Z : nat -> X -> R)
  (c : nat -> nat) (i : nat)
  : group_event Z c 0 i ⊤
  := ((fun _ => ⊤); ((fun _ => measurable_top), idpath)).

(** The vector of the [Z j], [j < n], labelled [i], with [0] at the
    other coordinates. *)
Definition group_vec {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n i : nat) (x : X)
  : Fin n -> R
  := fun j => if dec (c (fin_to_nat j) = i) then Z (fin_to_nat j) x else 0.

Example group_vec_at {X : Type} (Z : nat -> X -> R) (x : X)
  : group_vec Z (fun _ => 0%nat) 1 0 x (inr tt) = Z 0%nat x
  := idpath.

Lemma sel_inter_top `{ua : Univalence} {X : Type} (s : nat -> Bool) (N : nat)
  : sel_inter (fun _ => (⊤ : X -> HProp)) s N = ⊤.
Proof.
  induction N as [| N IH]; [reflexivity |].
  cbn [sel_inter]. rewrite IH. destruct (s N); exact (meet_top_l _).
Qed.

Section Group.

  Global Instance ispisystem_group `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n : nat)
      (i : nat) : IsPiSystem (group_event Z c n i).
  Proof.
    intros U V [A [mA eU]] [B [mB eV]].
    refine ((fun j => A j ⊓ B j); ((fun j => measurable_meet _ _ (mA j) (mB j)), _)).
    rewrite eU, eV. exact (sel_inter_meet _ _ _ n).
  Qed.

  Lemma measurable_group_event `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (Z : nat -> X -> R)
      (mz : forall k, IsMeasurableMap (Z k)) (c : nat -> nat) (n : nat)
      (i : nat) (U : X -> HProp) (b : group_event Z c n i U)
    : is_measurable U.
  Proof.
    destruct b as [A [mA e]]. rewrite e.
    exact (measurable_sel_inter _ (fun j => mz j _ (mA j)) _ n).
  Qed.

  Lemma group_event_top `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n : nat) (i : nat) : group_event Z c n i ⊤.
  Proof.
    refine ((fun _ => ⊤); ((fun _ => measurable_top), _)).
    exact (sel_inter_top _ n)^.
  Qed.

  (** * 2. Independence of the labels' σ-algebras *)

  Lemma group_event_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (Z : nat -> X -> R) (hi : IndependentRVSeq P Z)
      (c : nat -> nat) (n : nat) (U : nat -> X -> HProp) (b : forall k, group_event Z c n k (U k))
    : MutuallyIndependent P U.
  Proof.
    intros s N.
    set (A' := fun j => (b (c j)).1 j).
    assert (mA' : forall j, is_measurable (A' j)) by exact (fun j => fst (b (c j)).2 j).
    set (V := fun j => preimage (Z j) (A' j)).
    assert (eU : forall k, U k = sel_inter V (fibre_sel c k) n).
    { intros k. refine (snd (b k).2 @ _). apply sel_inter_congr. intros j _ t.
      unfold V, A'. rewrite (fibre_sel_true c k j t). reflexivity. }
    assert (eI : sel_inter U s N = sel_inter V (label_sel c s N) n).
    { apply path_subset; intros x a.
      - apply (snd (sel_inter_iff _ _ n x)). intros j lj t. unfold label_sel in t.
        destruct (dec (c j < N)%nat) as [l | _]; [| destruct (false_ne_true t)].
        pose proof (fst (sel_inter_iff _ _ N x) a (c j) l t) as w. rewrite eU in w.
        exact (fst (sel_inter_iff _ _ n x) w j lj (fibre_sel_self c j)).
      - apply (snd (sel_inter_iff _ _ N x)). intros k l t. rewrite eU.
        apply (snd (sel_inter_iff _ _ n x)). intros j lj f.
        pose proof (fibre_sel_true c k j f) as p.
        refine (fst (sel_inter_iff _ _ n x) a j lj _). unfold label_sel. rewrite p.
        destruct (dec (k < N)%nat) as [_ | nl]; [exact t | destruct (nl l)]. }
    rewrite eI, (hi A' mA' (label_sel c s N) n), <- sel_prod_fibres.
    apply sel_prod_congr. intros k _ _. rewrite (eU k).
    exact (hi A' mA' (fibre_sel c k) n)^.
  Qed.

  Theorem group_independent `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (mz : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z) (c : nat -> nat) (n : nat)
      (U : nat -> X -> HProp)
    (g : forall k, measurable_generated (group_event Z c n k) (U k))
    : MutuallyIndependent P U.
  Proof.
    exact (mutual_generated P (group_event Z c n) (measurable_group_event Z mz c n) (group_event_top Z c n)
             (group_event_independent P Z hi c n) U g).
  Qed.

  (** * 3. The masked vectors *)

  Lemma measurable_group_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n : nat) (i : nat) (j : Fin n)
    : @IsMeasurableMap X R (measurable_generated (group_event Z c n i)) _
        (fun x => group_vec Z c n i x j).
  Proof.
    pose proof (issigmaalgebra_generated (group_event Z c n i)) as G.
    intros B mB. unfold group_vec.
    destruct (dec (c (fin_to_nat j) = i)) as [p | _].
    - apply generated_base.
      set (A := update (fun _ : nat => ⊤) (fin_to_nat j) B).
      refine (A; (_, _)).
      + intros k. unfold A, update. destruct (dec_paths (fin_to_nat j) k) as [q | _];
          [destruct q; exact mB | exact measurable_top].
      + apply path_subset; intros x a.
        * apply (snd (sel_inter_iff _ _ n x)). intros k _ _. unfold A, update.
          destruct (dec_paths (fin_to_nat j) k) as [q | q]; [destruct q; exact a | exact tt].
        * pose proof (fst (sel_inter_iff _ _ n x) a (fin_to_nat j) (is_bounded_fin_to_nat j)
                        (transport (fun w => fibre_sel c w _ = true) p (fibre_sel_self c _))) as w.
          cbn in w. unfold A in w. rewrite update_same in w. exact w.
    - destruct (LEM (B 0) _) as [b | nb].
      + refine (transport (measurable_generated (group_event Z c n i)) _ (@measurable_top _ _ G)).
        apply path_subset; intros x _; [exact b | exact tt].
      + refine (transport (measurable_generated (group_event Z c n i)) _ (@measurable_bot _ _ G)).
        apply path_subset; intros x a; [destruct a | exact (nb a)].
  Qed.

  Lemma measurable_group_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (Z : nat -> X -> R) (c : nat -> nat) (n : nat) (i : nat)
    : @IsMeasurableMap X (Fin n -> R) (measurable_generated (group_event Z c n i)) _
        (group_vec Z c n i).
  Proof.
    exact (@measurable_into_vec _ _ X _ (issigmaalgebra_generated _) n _
             (measurable_group_coord Z c n i)).
  Qed.

  (** The masked vectors are independent. *)
  Theorem independent_group_vec `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (mz : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z) (c : nat -> nat) (n : nat)
      : IndependentSeq P (group_vec Z c n).
  Proof.
    intros A mA. apply (group_independent P Z mz hi c n). intros k. exact (measurable_group_vec Z c n k (A k) (mA k)).
  Qed.

  (** Measurable functions of the masked vectors are independent. *)
  Corollary independent_group_map `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : !HasTrChoice 0 nat} {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X}
      (P : (X -> HProp) -> R) `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Z : nat -> X -> R)
      (mz : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z) (c : nat -> nat) (n : nat)
      (g : nat -> (Fin n -> R) -> R)
    (mg : forall k, IsMeasurableMap (g k))
    : IndependentRVSeq P (fun k x => g k (group_vec Z c n k x)).
  Proof.
    intros A mA. exact (independent_group_vec P Z mz hi c n (fun k => preimage (g k) (A k)) (fun k => mg k _ (mA k))).
  Qed.

End Group.
