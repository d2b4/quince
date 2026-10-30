(** Decision trees and the counting lower bound: a binary tree with a
    query at each node and an answer at each leaf, evaluated on an
    input by following the query's Boolean answer. If evaluation is
    injective on a finite input type [X] and every input is answered
    within [k] queries, then [|X| ≤ 2^k]; and some input needs at least
    [log₂ |X|] queries.

    Original, following Morin, *Open Data Structures (in Java)*,
    edition 0.1G, section 11.1.4, Theorem 11.5, p. 237 (the comparison
    tree has at least [n!] leaves, and a binary tree with [k] leaves
    has height at least [log k]). Statements only; the proofs are
    original: each input goes to its path, a function [Fin k -> Bool],
    and the pigeonhole principle [leq_inj_finite] with [fcard_arrow]
    bounds [|X|].

    Contents:
    1. Decision trees, evaluation and depth
    2. Paths
    3. The counting bound
    4. The worst case

    Layer: Complexity.
    Dependencies: Combinatorics FiniteType, FiniteClosure,
    FiniteInjSurj, FiniteSumTypes, Counting; Hierarchy Fin; HoTT Basics,
    Types, Truncations.Core, Universes.HSet, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType FiniteClosure
  FiniteInjSurj FiniteSumTypes Counting.

Local Open Scope nat_scope.

(** * 1. Decision trees, evaluation and depth *)

(** A tree whose nodes ask a query from [Q] and whose leaves give an
    answer from [L]. *)
Inductive DTree (Q L : Type) : Type :=
| dleaf : L -> DTree Q L
| dnode : Q -> DTree Q L -> DTree Q L -> DTree Q L.

Arguments dleaf {Q L} _.
Arguments dnode {Q L} _ _ _.

Section Eval.
  Context {Q L X : Type} (ans : Q -> X -> Bool).

  (** The answer reached on [x]: [true] goes left, [false] right. *)
  Fixpoint deval (t : DTree Q L) (x : X) : L
    := match t with
       | dleaf l => l
       | dnode q t1 t2 => if ans q x then deval t1 x else deval t2 x
       end.

  (** The number of queries asked on [x]. *)
  Fixpoint ddepth (t : DTree Q L) (x : X) : nat
    := match t with
       | dleaf _ => O
       | dnode q t1 t2 => S (if ans q x then ddepth t1 x else ddepth t2 x)
       end.

  (** The height of the tree, the most queries any input can need. *)
  Fixpoint dheight (t : DTree Q L) : nat
    := match t with
       | dleaf _ => O
       | dnode _ t1 t2 => S (nat_max (dheight t1) (dheight t2))
       end.

  Lemma ddepth_le_dheight (t : DTree Q L) (x : X) : ddepth t x <= dheight t.
  Proof.
    induction t as [l | q t1 IH1 t2 IH2]; cbn.
    - exact _.
    - apply leq_succ.
      destruct (ans q x).
      + exact (leq_trans IH1 (leq_nat_max_l _ _)).
      + exact (leq_trans IH2 (leq_nat_max_r _ _)).
  Qed.

  (** * 2. Paths *)

  (** The answers to the first [k] queries on [x], the newest
      coordinate [inr tt] holding the root's answer; past a leaf every
      coordinate is [false]. *)
  Fixpoint dpath (t : DTree Q L) (k : nat) (x : X) : Fin k -> Bool
    := match t, k with
       | dleaf _, _ => fun _ => false
       | dnode _ _ _, O => fun i => Empty_rec i
       | dnode q t1 t2, S k' => fun i =>
           match i with
           | inr _ => ans q x
           | inl j => if ans q x then dpath t1 k' x j else dpath t2 k' x j
           end
       end.

  (** Two inputs answered within [k] queries along the same path reach
      the same leaf. *)
  Lemma dpath_deval (t : DTree Q L) (k : nat) (x y : X)
    (hx : ddepth t x <= k) (hy : ddepth t y <= k)
    (h : forall i, dpath t k x i = dpath t k y i)
    : deval t x = deval t y.
  Proof.
    revert k hx hy h.
    induction t as [l | q t1 IH1 t2 IH2]; intros k hx hy h; cbn.
    - reflexivity.
    - destruct k as [|k].
      + destruct (not_lt_zero_r _ hx).
      + pose proof (h (inr tt)) as hq; cbn in hq.
        pose proof (fun j => h (inl j)) as hj; cbn in hj, hx, hy.
        destruct (ans q x), (ans q y).
        * exact (IH1 k (leq_pred' hx) (leq_pred' hy) hj).
        * destruct (false_ne_true hq^).
        * destruct (false_ne_true hq).
        * exact (IH2 k (leq_pred' hx) (leq_pred' hy) hj).
  Qed.
End Eval.

(** * 3. The counting bound *)

(** If evaluation tells the inputs apart and none needs more than [k]
    queries, there are at most [2^k] inputs. *)
Theorem dtree_count `{Funext} {Q L X : Type} `{Finite X}
  (ans : Q -> X -> Bool) (t : DTree Q L)
  (inj : forall x y : X, deval ans t x = deval ans t y -> x = y)
  (k : nat) (hk : forall x, ddepth ans t x <= k)
  : fcard X <= nat_pow 2 k.
Proof.
  assert (e : IsEmbedding (dpath ans t k)).
  { apply isembedding_isinj_hset.
    intros x y p.
    apply inj, (dpath_deval ans t k x y (hk x) (hk y)).
    exact (apD10 p). }
  pose proof (leq_inj_finite (dpath ans t k) e) as hle.
  rewrite fcard_arrow, fcard_bool, fcard_fin in hle.
  exact hle.
Qed.

(** * 4. The worst case *)

(** A function on a nonempty [Fin] into [nat] attains its maximum. *)
Lemma fin_argmax_nat (m : nat) (g : Fin (S m) -> nat)
  : {k : Fin (S m) & forall j, g j <= g k}.
Proof.
  induction m as [|m IH].
  - exists (inr tt). intros [[]|[]]. exact _.
  - destruct (IH (g o inl)) as [k hk].
    destruct (leq_dichotomy (g (inl k)) (g (inr tt))) as [hle | hlt].
    + exists (inr tt). intros [j|[]].
      * exact (leq_trans (hk j) hle).
      * exact _.
    + exists (inl k). intros [j|[]].
      * exact (hk j).
      * exact (leq_lt hlt).
Defined. (* data: the maximiser, which fin_argmax_nat_example computes *)

(** On a finite inhabited type, a function into [nat] merely attains
    its maximum. *)
Lemma finite_argmax_nat {X : Type} `{Finite X} (g : X -> nat) (x0 : merely X)
  : merely {x : X & forall y, g y <= g x}.
Proof.
  pose proof (merely_equiv_fin X) as e0.
  strip_truncations.
  apply tr.
  revert e0.
  generalize (fcard X).
  intros [|m] e.
  - destruct (e x0).
  - destruct (fin_argmax_nat m (g o e^-1)) as [k hk].
    exists (e^-1 k).
    intro y.
    pose proof (hk (e y)) as hy; cbn in hy.
    rewrite eissect in hy. exact hy.
Qed.

(** Some input needs at least [log₂ |X|] queries. *)
Corollary dtree_worst `{Funext} {Q L X : Type} `{Finite X}
  (ans : Q -> X -> Bool) (t : DTree Q L)
  (inj : forall x y : X, deval ans t x = deval ans t y -> x = y)
  (x0 : merely X)
  : merely {x : X & fcard X <= nat_pow 2 (ddepth ans t x)}.
Proof.
  pose proof (finite_argmax_nat (ddepth ans t) x0) as m.
  strip_truncations.
  apply tr.
  destruct m as [x hx].
  exact (x; dtree_count ans t inj (ddepth ans t x) hx).
Qed.

(** The tree that sorts two inputs by one query. *)
Example ddepth_example
  : ddepth (fun (_ : Unit) (b : Bool) => b) (dnode tt (dleaf 0) (dleaf 1)) false
    = 1
  := idpath.

Example deval_example
  : deval (fun (_ : Unit) (b : Bool) => b) (dnode tt (dleaf 0) (dleaf 1)) false
    = 1
  := idpath.

Example dheight_example
  : dheight (L := nat) (dnode tt (dleaf 0) (dnode tt (dleaf 1) (dleaf 2))) = 2
  := idpath.

Example dpath_example
  : dpath (fun (_ : Unit) (b : Bool) => b) (dnode tt (dleaf 0) (dleaf 1)) 1 true
      (inr tt)
    = true
  := idpath.

Example fin_argmax_nat_example
  : (fin_argmax_nat 2 (fun i => fin_to_nat i)).1 = inr tt
  := idpath.
