(** Vertices on a walk, splitting and splicing walks. A vertex the
    walk crosses to is on it, and a walk of [G] reaches every vertex on
    it. A vertex on the walk splits it into a part ending there and the
    rest; a closed walk at that vertex spliced in between keeps the
    walk's ends and adds its crossings to the walk's.

    Original; the statements follow Mathlib's
    [Combinatorics.SimpleGraph.Walk.Decomp] ([takeUntil], [dropUntil]) and
    [Combinatorics.SimpleGraph.Trails], at the commit recorded in
    docs/sources/ledger/Mathlib.md.

    Contents:
    1. Vertices on a walk
    2. Splitting and splicing

    Layer: Combinatorics.
    Dependencies: GraphWalks, GraphReach, GraphPaths, SimpleGraph,
    GraphDelete; HoTT Basics, Types, Spaces.Nat, Hierarchy/FinSets,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import GraphPaths SimpleGraph GraphDelete
  GraphReach GraphWalks.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Vertices on a walk *)

Fixpoint on_walk {n : nat} (u : Fin n) (l : list (Fin n)) (x : Fin n) : Bool
  := match l with
     | nil => fin_eqb x u
     | b :: l => orb (fin_eqb x u) (on_walk b l x)
     end.

Example on_walk_path3
  : (on_walk (n := 3) fin_zero (fsucc fin_zero :: nil) (fsucc fin_zero),
     on_walk (n := 3) fin_zero (fsucc fin_zero :: nil) fin_last) = (true, false)
  := idpath.

Lemma on_walk_start {n : nat} (u : Fin n) (l : list (Fin n))
  : on_walk u l u = true.
Proof. destruct l; cbn; rewrite fin_eqb_refl; reflexivity. Qed.

(** A vertex the walk crosses to is on it. *)
Lemma crossings_on_walk {n : nat} (u : Fin n) (l : list (Fin n)) (i j : Fin n)
  (c : crossings u l i j <> 0) : on_walk u l j = true.
Proof.
  revert u c; induction l as [| b l IH]; intros u c; [elim (c idpath) |].
  cbn in c |- *.
  pose proof (is_pair_true u b i j) as t. destruct (is_pair u b i j).
  - destruct (t idpath) as [[_ q] | [_ q]]; destruct q.
    + rewrite (on_walk_start j l). destruct (fin_eqb j u); reflexivity.
    + rewrite fin_eqb_refl. reflexivity.
  - rewrite (IH b c). destruct (fin_eqb j u); reflexivity.
Qed.

(** A walk of [G] reaches every vertex on it. *)
Definition gpaths_on_walk {n : nat} (G : SimpleGraph n) (u : Fin n)
  (l : list (Fin n)) (w : IsWalk G u l) (x : Fin n) (h : on_walk u l x = true)
  : gpaths (fun i j => adj G i j = true) u x.
Proof.
  revert u w h; induction l as [| b l IH]; intros u w h.
  - cbn in h; unfold fin_eqb in h. destruct (dec (x = u)) as [p | _].
    + destruct p. exact (gnil x).
    + elim (false_ne_true h).
  - destruct w as [e w]. cbn in h; unfold fin_eqb in h.
    destruct (dec (x = u)) as [p | _].
    + destruct p. exact (gnil x).
    + exact (gcons e (IH b w h)).
Defined. (* data: the walk's prefix *)

(** * 2. Splitting and splicing *)

(** A vertex on the walk splits it at a place where it is reached. *)
Definition split_walk {n : nat} (u : Fin n) (l : list (Fin n)) (x : Fin n)
  (h : on_walk u l x = true)
  : {l1 : list (Fin n) & {l2 : list (Fin n)
      & ((l = l1 ++ l2) * (walk_end u l1 = x))%type}}.
Proof.
  revert u h; induction l as [| b l IH]; intros u h;
    cbn in h; unfold fin_eqb in h; destruct (dec (x = u)) as [p | _].
  - exact (nil; nil; (idpath, p^)).
  - elim (false_ne_true h).
  - exact (nil; b :: l; (idpath, p^)).
  - destruct (IH b h) as [l1 [l2 [q r]]].
    exact (b :: l1; l2; (ap (cons b) q, r)).
Defined. (* data: the two parts *)

(** Splicing a closed walk at [x] into a walk at a place where it
    reaches [x] keeps its ends and adds the crossings. *)
Lemma splice_walk {n : nat} (u x : Fin n) (l1 l2 c : list (Fin n))
  (p : walk_end u l1 = x) (q : walk_end x c = x)
  : (walk_end u (l1 ++ (c ++ l2)) = walk_end u (l1 ++ l2))
    * (forall i j, crossings u (l1 ++ (c ++ l2)) i j
         = crossings u (l1 ++ l2) i j + crossings x c i j).
Proof.
  split.
  - rewrite !walk_end_app, p, q. reflexivity.
  - intros i j. rewrite !crossings_app, p, q.
    rewrite (nat_add_comm (crossings x c i j) _).
    exact (nat_add_assoc _ _ _).
Qed.
