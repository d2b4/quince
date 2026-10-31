(** Synthetic computability. A predicate is decided by a function into
    [Bool] ([decider]), semi-decided by a test [X -> nat -> Bool] that
    merely succeeds at some stage ([semi_decider]), and enumerated by a
    function [nat -> option X] ([enumerator]); on [nat] the last two
    coincide ([semi_decider_of_enumerator],
    [enumerator_of_semi_decider]). A reduction carries a decider back
    ([decider_reduction]). A partial function is step-indexed,
    [X -> nat -> option Y], and deterministic; a total one gives a
    function ([pf_total_fun]), run to the least stage at which it
    returns, which [minimal_n] finds from an [hexists].

    No classical axiom may be assumed beside these notions: excluded
    middle in Coq-HoTT decides every [HProp], and so every
    semi-decidable predicate. [Logic/FormalSystem] builds on this file.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: Definitions 1, 3 and 4, Facts 2 and
    5, pp. 30:4-30:5.

    Contents:
    1. Deciders, semi-deciders and enumerators
    2. Partial functions

    Layer: Logic.
    Dependencies: Combinatorics BoundedSearch; Hierarchy DiagonalSum;
    HoTT Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import DiagonalSum.
From Quince.Combinatorics Require Import BoundedSearch.

Local Open Scope nat_scope.

(** * 1. Deciders, semi-deciders and enumerators *)

Definition decider {X : Type} (P : X -> Type) (d : X -> Bool) : Type
  := forall x, P x <-> d x = true.

Definition semi_decider {X : Type} (P : X -> Type) (f : X -> nat -> Bool) : Type
  := forall x, P x <-> hexists (fun k => f x k = true).

Definition enumerator {X : Type} (P : X -> Type) (e : nat -> option X) : Type
  := forall x, P x <-> hexists (fun n => e n = Some x).

Lemma some_inj {A : Type} {a b : A} (p : Some a = Some b) : a = b.
Proof.
  exact (ap (fun u => match u with Some c => c | None => a end) p).
Qed.

Lemma none_ne_some {A : Type} {a : A} (p : None = Some a) : Empty.
Proof.
  exact (transport (fun u => match u with Some _ => Empty | None => Unit end) p tt).
Qed.

Example decider_is_zero
  : decider (fun n : nat => n = 0) (fun n => match n with 0 => true | S _ => false end).
Proof.
  intros [|n]; split; intro h.
  - reflexivity.
  - reflexivity.
  - destruct (neq_nat_zero_succ _ h^).
  - destruct (false_ne_true h).
Qed.

(** Fact 2: on [nat], a semi-decider tests the pair [diag_pair n] of
    the [n]-th stage, and an enumerator is tested for equality. *)

Definition enum_of_semi (f : nat -> nat -> Bool) : nat -> option nat
  := fun n => if f (fst (diag_pair n)) (snd (diag_pair n)) then Some (fst (diag_pair n))
              else None.

Definition semi_of_enum (e : nat -> option nat) : nat -> nat -> Bool
  := fun x n => match e n with
                | Some y => if dec_paths y x then true else false
                | None => false
                end.

(** The even numbers, semi-decided at the stage that is half of them,
    enumerated: stage [diag_index (4, 2)] gives [4]. *)
Example enum_of_semi_four
  : enum_of_semi (fun x k => if dec_paths x (k + k) then true else false)
      (diag_index (4, 2)) = Some 4 := idpath.

Example semi_of_enum_four
  : semi_of_enum (fun n => Some (n + n)) 4 2 = true := idpath.

Lemma enumerator_of_semi_decider (P : nat -> Type) (f : nat -> nat -> Bool)
  (hf : semi_decider P f) : enumerator P (enum_of_semi f).
Proof.
  intro x; split.
  - intro px. refine (Trunc_functor (-1) _ (fst (hf x) px)). intros [k hk].
    exists (diag_index (x, k)). unfold enum_of_semi.
    rewrite (diag_pair_surjective x k). cbn [fst snd]. rewrite hk. reflexivity.
  - intro h. apply (snd (hf x)). revert h. refine (Trunc_functor (-1) _). intros [n hn].
    unfold enum_of_semi in hn. revert hn.
    recall (f (fst (diag_pair n)) (snd (diag_pair n))) as b eqn:E. rewrite E.
    destruct b; intro hn.
    + exists (snd (diag_pair n)). exact (transport (fun y => f y _ = true) (some_inj hn) E).
    + destruct (none_ne_some hn).
Qed.

Lemma semi_decider_of_enumerator (P : nat -> Type) (e : nat -> option nat)
  (he : enumerator P e) : semi_decider P (semi_of_enum e).
Proof.
  intro x; split.
  - intro px. refine (Trunc_functor (-1) _ (fst (he x) px)). intros [n hn].
    exists n. unfold semi_of_enum. rewrite hn.
    destruct (dec_paths x x) as [_ | ne]; [reflexivity | destruct (ne idpath)].
  - intro h. apply (snd (he x)). revert h. refine (Trunc_functor (-1) _). intros [n hn].
    exists n. unfold semi_of_enum in hn. destruct (e n) as [y |].
    + destruct (dec_paths y x) as [p | _].
      * exact (ap Some p).
      * destruct (false_ne_true hn).
    + destruct (false_ne_true hn).
Qed.

(** Definition 4 and Fact 5: reductions carry deciders and
    semi-deciders back. *)

Definition reduction {X Y : Type} (P : X -> Type) (Q : Y -> Type) (r : X -> Y) : Type
  := forall x, P x <-> Q (r x).

Lemma decider_reduction {X Y : Type} (P : X -> Type) (Q : Y -> Type) (r : X -> Y)
  (hr : reduction P Q r) (d : Y -> Bool) (hd : decider Q d) : decider P (fun x => d (r x)).
Proof.
  intro x. exact (iff_compose (hr x) (hd (r x))).
Qed.

Lemma semi_decider_reduction {X Y : Type} (P : X -> Type) (Q : Y -> Type) (r : X -> Y)
  (hr : reduction P Q r) (f : Y -> nat -> Bool) (hf : semi_decider Q f)
  : semi_decider P (fun x => f (r x)).
Proof.
  intro x. exact (iff_compose (hr x) (hf (r x))).
Qed.

(** * 2. Partial functions *)

Definition pfun (X Y : Type) : Type := X -> nat -> option Y.

Definition pf_deterministic {X Y : Type} (f : pfun X Y) : Type
  := forall x k k' y y', f x k = Some y -> f x k' = Some y' -> y = y'.

Definition pf_returns {X Y : Type} (f : pfun X Y) (x : X) (y : Y) : HProp
  := hexists (fun k => f x k = Some y).

Definition pf_total {X Y : Type} (f : pfun X Y) : Type
  := forall x, hexists (fun y => pf_returns f x y).

Lemma pf_returns_unique {X Y : Type} `{IsHSet Y} (f : pfun X Y) (hf : pf_deterministic f)
  (x : X) (y y' : Y) (h : pf_returns f x y) (h' : pf_returns f x y') : y = y'.
Proof.
  strip_truncations. exact (hf x _ _ _ _ h.2 h'.2).
Qed.

Definition is_some {Y : Type} (u : option Y) : Bool
  := match u with Some _ => true | None => false end.

Definition get_some {Y : Type} (u : option Y) : is_some u = true -> Y
  := match u with
     | Some y => fun _ => y
     | None => fun h => Empty_rec (false_ne_true h)
     end.

Lemma get_some_spec {Y : Type} (u : option Y) (h : is_some u = true) : u = Some (get_some u h).
Proof.
  destruct u as [y |]; [reflexivity | destruct (false_ne_true h)].
Qed.

(** A total partial function merely returns at some stage, and is run
    to the least one. *)
Definition pf_total_stage {X Y : Type} (f : pfun X Y) (ht : pf_total f) (x : X)
  : hexists (fun k => is_some (f x k) = true).
Proof.
  refine (Trunc_rec _ (ht x)). intros [y hy]. revert hy. refine (Trunc_functor (-1) _).
  intros [k hk]. exists k. rewrite hk. reflexivity.
Defined. (* computes: [pf_total_fun_succ] reduces through it *)

Definition pf_total_fun {X Y : Type} (f : pfun X Y) (ht : pf_total f) (x : X) : Y
  := get_some _ (minimal_n (fun k => is_some (f x k) = true) (fun k => _)
                   (pf_total_stage f ht x)).2.

Lemma pf_total_fun_spec {X Y : Type} (f : pfun X Y) (ht : pf_total f) (x : X)
  : pf_returns f x (pf_total_fun f ht x).
Proof.
  unfold pf_total_fun. apply tr. exact (_; get_some_spec _ _).
Qed.

(** The successor, returned from stage [1] on, run at [2]: the search
    passes stage [0]. *)
Definition pf_succ_late : pfun nat nat
  := fun n k => match k with 0 => None | S _ => Some (S n) end.

Example pf_total_fun_succ
  : pf_total_fun pf_succ_late (fun n => tr (S n; tr (1; idpath))) 2 = 3 := idpath.
