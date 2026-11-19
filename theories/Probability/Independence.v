(** Independence of events and of random variables. Two events are
    independent when [P (U ⊓ V) = P U P V]; a sequence is mutually
    independent when every finite selection of
    Probability/FiniteSelection multiplies, every finite set of indices
    being one. Random variables are independent when the preimages of
    Borel sets are, and functions of independent random variables are
    independent. A sequence of variables in any measurable space [Z]
    is independent in the same way ([IndependentSeq]); a real sequence
    ([IndependentRVSeq]) is its case [Z := R] with the Borel sets. Mutual independence gives pairwise independence,
    and under Univalence and [ExcludedMiddle] the complement of one of
    two independent events is independent of the other.

    Original; Durrett, *Probability: Theory and Examples*, section 2.1,
    for the definitions and statements.

    Contents:
    1. Independent events
    2. Independent random variables

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Lattice BoundedLattice HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel FiniteMeasure MeasureMonotone.
From Quince.Probability Require Import FiniteSelection ProbabilityMeasure RandomVariable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** * 1. Independent events *)

Definition IndependentEvents {X : Type} (P : (X -> HProp) -> R) (U V : X -> HProp) : Type
  := P (U ⊓ V) = P U * P V.

Definition MutuallyIndependent {X : Type} (P : (X -> HProp) -> R) (U : nat -> X -> HProp)
  : Type
  := forall (s : nat -> Bool) (N : nat), P (sel_inter U s N) = sel_prod (fun k => P (U k)) s N.

Example independentevents_at {X : Type} (P : (X -> HProp) -> R) (U V : X -> HProp)
  : IndependentEvents P U V = (P (U ⊓ V) = P U * P V)
  := idpath.

Example mutuallyindependent_at {X : Type} (P : (X -> HProp) -> R) (U : nat -> X -> HProp)
  : MutuallyIndependent P U
    = forall s N, P (sel_inter U s N) = sel_prod (fun k => P (U k)) s N
  := idpath.

Section Events.

  Lemma independent_sym `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (U V : X -> HProp) (h : IndependentEvents P U V)
    : IndependentEvents P V U.
  Proof. unfold IndependentEvents in *. rewrite meet_comm, h. cring_paths. Qed.

  Theorem independent_compl `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {H : Measurable X} `{H0 : !IsSigmaAlgebra X} (P : (X -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P}
      (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (h : IndependentEvents P U V)
    : IndependentEvents P (complement U) V.
  Proof.
    unfold IndependentEvents in *.
    (* [P V = P (V ⊓ U) + P (V ⊓ Uᶜ)] *)
    pose proof (measure_split P U V mU mV) as sp.
    rewrite (meet_comm V U), h, (meet_comm V (complement U)) in sp.
    rewrite (prob_compl P U mU).
    refine (_ @ ap (fun w => w - P U * P V) sp^ @ _); cring_paths.
  Qed.

  Theorem mutual_pairwise `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R)
      (U : nat -> X -> HProp) (h : MutuallyIndependent P U) (i j : nat)
    (ne : i <> j)
    : IndependentEvents P (U i) (U j).
  Proof.
    (* the selection of [i] and [j] below [N = i + j + 1] *)
    set (s := fun m => match dec (m = i) with
                       | inl _ => true
                       | inr _ => match dec (m = j) with inl _ => true | inr _ => false end end).
    set (N := S (i + j)).
    assert (li : (i < N)%nat) by exact (leq_succ (leq_add_r i j)).
    assert (lj : (j < N)%nat) by exact (leq_succ (leq_add_l j i)).
    assert (si : s i = true).
    { unfold s. destruct (dec (i = i)) as [_ | n]; [reflexivity | destruct (n idpath)]. }
    assert (sj : sel_drop s i j = true).
    { rewrite (sel_drop_ne s i j (fun e => ne e^)). unfold s.
      destruct (dec (j = i)) as [e | _]; [destruct (ne e^) |].
      destruct (dec (j = j)) as [_ | n]; [reflexivity | destruct (n idpath)]. }
    assert (s0 : forall m, (m < N)%nat -> sel_drop (sel_drop s i) j m = false).
    { intros m _. unfold sel_drop. destruct (dec (m = j)) as [_ | nj]; [reflexivity |].
      destruct (dec (m = i)) as [_ | ni]; [reflexivity |]. unfold s.
      destruct (dec (m = i)) as [e | _]; [destruct (ni e) |].
      destruct (dec (m = j)) as [e | _]; [destruct (nj e) | reflexivity]. }
    pose proof (h s N) as hs.
    rewrite (sel_inter_drop U s i N si li), (sel_inter_drop U _ j N sj lj),
      (sel_inter_none U _ N s0) in hs.
    rewrite (sel_prod_drop _ s i N si li), (sel_prod_drop _ _ j N sj lj),
      (sel_prod_none _ _ N s0) in hs.
    unfold IndependentEvents. refine (ap P _ @ hs @ _).
    - rewrite meet_top_l. apply meet_comm.
    - cring_paths.
  Qed.

End Events.

(** * 2. Independent random variables *)

Definition IndependentRV `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (f g : X -> R) : Type
  := forall A B : R -> HProp, is_measurable A -> is_measurable B
     -> IndependentEvents P (preimage f A) (preimage g B).

(** A sequence of variables in a measurable space [Z]. *)
Definition IndependentSeq {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (f : nat -> X -> Z) : Type
  := forall A : nat -> Z -> HProp, (forall k, is_measurable (A k))
     -> MutuallyIndependent P (fun k => preimage (f k) (A k)).

Example independentseq_at {X Z : Type} `{Measurable Z} (P : (X -> HProp) -> R)
  (f : nat -> X -> Z)
  : IndependentSeq P f
    = forall A, (forall k, is_measurable (A k))
      -> MutuallyIndependent P (fun k => preimage (f k) (A k))
  := idpath.

Definition IndependentRVSeq `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (f : nat -> X -> R) : Type
  := IndependentSeq P f.

Example independentrv_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (f g : X -> R)
  : IndependentRV P f g
    = forall A B, is_measurable A -> is_measurable B
      -> IndependentEvents P (preimage f A) (preimage g B)
  := idpath.

Example independentrvseq_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (P : (X -> HProp) -> R) (f : nat -> X -> R)
  : IndependentRVSeq P f
    = forall A, (forall k, is_measurable (A k))
      -> MutuallyIndependent P (fun k => preimage (f k) (A k))
  := idpath.

Section RandomVariables.

  Theorem independent_seq_pair `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (f : nat -> X -> R) (h : IndependentRVSeq P f) (i j : nat)
    (ne : i <> j)
    : IndependentRV P (f i) (f j).
  Proof.
    intros A B mA mB.
    set (C := fun k => match dec (k = i) with inl _ => A | inr _ => B end).
    assert (mC : forall k, is_measurable (C k)).
    { intro k. unfold C. destruct (dec (k = i)); assumption. }
    pose proof (mutual_pairwise P _ (h C mC) i j ne) as q.
    assert (ci : C i = A).
    { unfold C. destruct (dec (i = i)) as [_ | n]; [reflexivity | destruct (n idpath)]. }
    assert (cj : C j = B).
    { unfold C. destruct (dec (j = i)) as [e | _]; [destruct (ne e^) | reflexivity]. }
    cbv beta in q. rewrite ci, cj in q. exact q.
  Qed.

  Corollary independent_rays `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (f g : X -> R) (h : IndependentRV P f g) (s t : R)
    : P (fun x => Build_HProp (f x ≤ s) ⊓ Build_HProp (g x ≤ t))
      = P (fun x => Build_HProp (f x ≤ s)) * P (fun x => Build_HProp (g x ≤ t)).
  Proof. exact (h (ray_le s) (ray_le t) (borel_ray_le s) (borel_ray_le t)). Qed.

  (** Functions of an independent sequence are independent. *)
  Lemma independent_seq_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (P : (X -> HProp) -> R) (f : nat -> X -> R) (hi : IndependentRVSeq P f)
    (h : nat -> R -> R) (hh : forall k, IsMeasurableMap (h k))
    : IndependentRVSeq P (fun k x => h k (f k x)).
  Proof. intros A mA. exact (hi (fun k => preimage (h k) (A k)) (fun k => hh k _ (mA k))). Qed.

End RandomVariables.
