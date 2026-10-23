(** Hall's condition for a finite family of finite sets. The family is
    [t : Fin m -> Fin k -> Bool], the set [t i] for each index [i]. The
    neighbourhood of a set [A] of indices is the union of the [t i] for
    [i] in [A]; Hall's condition asks that it be no smaller than [A],
    for every [A]. A system of distinct representatives picks a member
    of each [t i], different for different [i]; it gives Hall's
    condition, since it maps [A] injectively into its neighbourhood.
    Whether Hall's condition holds is decided by trying every [A].
    The converse, Hall's theorem, is in [Hall].

    Original; the statements follow Mathlib's
    [Combinatorics.Hall.Finite]
    ([Finset.all_card_le_biUnion_card_iff_existsInjective']), at the
    commit recorded in docs/sources/ledger/Mathlib.md. Mathlib's sets
    are [Finset]s and its neighbourhoods [Finset.biUnion]; here both are
    maps to [Bool] over [Fin].

    Contents:
    1. Neighbourhoods and Hall's condition
    2. A system of distinct representatives gives Hall's condition
    3. Deciding Hall's condition

    Layer: Combinatorics.
    Dependencies: FinSubsets, GraphWalks, GraphDelete, SimpleGraph,
    ListSum, FiniteSum, Hierarchy Operations, Notations, Monoid; HoTT
    Basics, Types, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FiniteSum SimpleGraph
  GraphDelete GraphWalks FinSubsets.

(** The natural numbers as the carrier of the sums, as in
    [SimpleGraph]; Numbers/Nat registers them globally, one layer up. *)
#[local] Instance plus_nat_hall_condition : Plus nat := nat_add.
#[local] Instance zero_nat_hall_condition : Zero nat := O.
#[local] Instance iscommutativemonoid_nat_hall_condition
  : IsCommutativeMonoid (A := nat) plus zero.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact nat_add_assoc.
    + exact nat_add_zero_l.
    + exact nat_add_zero_r.
  - exact nat_add_comm.
Qed.

Local Open Scope nat_scope.

(** * 1. Neighbourhoods and Hall's condition *)

Definition nbhd {m k : nat} (t : Fin m -> Fin k -> Bool) (A : Fin m -> Bool)
  (y : Fin k) : Bool
  := fin_any m (fun i => andb (A i) (t i y)).

(** Two indices, the first with the set [{0, 1}], the second [{0}]. *)
Definition hall_ex (i : Fin 2) (y : Fin 2) : Bool
  := match fin_to_nat i, fin_to_nat y with
     | 0, _ => true
     | _, 0 => true
     | _, _ => false
     end.

Example nbhd_hall_ex
  : subset_size (nbhd hall_ex (fun i => fin_eqb i fin_last)) = 1 := idpath.

Definition HallCondition {m k : nat} (t : Fin m -> Fin k -> Bool) : Type
  := forall A, subset_size A <= subset_size (nbhd t A).

(** A member of each set, different for different indices. *)
Definition SDR {m k : nat} (t : Fin m -> Fin k -> Bool) : Type
  := {f : Fin m -> Fin k
      & ((forall i, t i (f i) = true) * (forall i j, f i = f j -> i = j))%type}.

Lemma nbhd_ext {m k : nat} (t : Fin m -> Fin k -> Bool) (A B : Fin m -> Bool)
  (h : forall i, A i = B i) (y : Fin k) : nbhd t A y = nbhd t B y.
Proof. apply fin_any_ext. intro i. rewrite (h i). reflexivity. Qed.

(** * 2. A system of distinct representatives gives Hall's condition *)

(** The image of [A] under [f]. *)
Definition fin_image {m k : nat} (f : Fin m -> Fin k) (A : Fin m -> Bool)
  (y : Fin k) : Bool
  := fin_any m (fun i => andb (A i) (fin_eqb y (f i))).

Lemma subset_size_image (m : nat) {k : nat} (f : Fin m -> Fin k)
  (inj : forall i j, f i = f j -> i = j) (A : Fin m -> Bool)
  : subset_size A = subset_size (fin_image f A).
Proof.
Proof.
  induction m as [| m IH]; [exact (sum_fin_zero k)^ |].
  change (subset_size (fun i => A (inl i)) + bool_nat (A (inr tt))
          = subset_size (fin_image f A)).
  rewrite (IH (fun i => f (inl i)) (fun i j p => path_sum_inl _ (inj _ _ p))).
  assert (hz : sum_fin k (fun y => bool_nat (andb (A (inr tt)) (fin_eqb y (f (inr tt)))))
               = bool_nat (A (inr tt))).
  { destruct (A (inr tt)); [exact (sum_fin_point _) | exact (sum_fin_zero k)]. }
  rewrite <- hz. unfold subset_size at 1.
  refine ((sum_fin_plus k _ _)^ @ sum_fin_ext k _ _ _). intro y.
  unfold fin_image; rewrite fin_any_succ; cbn.
  pose proof (fin_any_witness m (fun i => andb (A (inl i)) (fin_eqb y (f (inl i))))) as w.
  destruct (fin_any m (fun i => andb (A (inl i)) (fin_eqb y (f (inl i)))));
    [| reflexivity].
  destruct (w idpath) as [i hi]. unfold fin_eqb in hi |- *.
  destruct (dec (y = f (inr tt))) as [q | q]; [| destruct (A (inr tt)); reflexivity].
  destruct (dec (y = f (inl i))) as [r | r];
    [| destruct (A (inl i)); elim (false_ne_true hi)].
  elim (inl_ne_inr _ _ (inj _ _ (r^ @ q))).
Qed.

Theorem hall_of_sdr {m k : nat} (t : Fin m -> Fin k -> Bool) (s : SDR t)
  : HallCondition t.
Proof.
  destruct s as [f [mem inj]]. intro A.
  rewrite (subset_size_image m f inj A). apply subset_size_le.
  intros y h. destruct (fin_any_witness m _ h) as [i hi].
  apply (fin_any_intro m _ i). unfold fin_eqb in hi.
  destruct (A i); [| elim (false_ne_true hi)].
  destruct (dec (y = f i)) as [p | _]; [| elim (false_ne_true hi)].
  rewrite p. exact (mem i).
Qed.

(** * 3. Deciding Hall's condition *)

(** Hall's condition, or a set of indices with a smaller neighbourhood. *)
Definition decide_hall {m k : nat} (t : Fin m -> Fin k -> Bool)
  : HallCondition t + {A : Fin m -> Bool & subset_size (nbhd t A) < subset_size A}.
Proof.
  assert (e : forall A B : Fin m -> Bool, (forall x, A x = B x)
              -> subset_size (nbhd t A) < subset_size A
              -> subset_size (nbhd t B) < subset_size B).
  { intros A B h l.
    rewrite <- (subset_size_ext _ _ h), <- (subset_size_ext _ _ (nbhd_ext t A B h)).
    exact l. }
  destruct (search_subsets m (fun A => subset_size (nbhd t A) < subset_size A)
              (fun A => _) e) as [s | z].
  - exact (inr s).
  - left. intro A. exact (fst geq_iff_not_lt (z A)).
Defined. (* data: the set found *)

Example decide_hall_ex
  : match decide_hall hall_ex with inl _ => true | inr _ => false end = true
  := idpath.
