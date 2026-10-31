(** FRACTRAN: a program is a list of fractions [p/q]; from state [x]
    the first fraction with [q ∣ p·x] moves to [y] with [q·y = p·x]
    ([fr_step]), and the program stops at [x] when no fraction applies
    ([fr_stop]), which is [q ∤ p·x] for every fraction
    ([fr_stop_cons_iff]). [Q] halts from [s] when it reaches, in
    finitely many steps, a state where it stops ([fr_halts]). One step
    is a proposition ([ishprop_fr_step]), and a regular program, no
    denominator [0], is deterministic ([fr_step_det]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 6.2, p. 35:18, after Conway, "FRACTRAN: a
    simple universal programming language for arithmetic" (1987), as
    the paper cites it; the paper's two rules are the two summands of
    [fr_step].

    Contents:
    1. One step
    2. Regular programs are deterministic
    3. Stopping and halting

    Layer: Logic.
    Dependencies: Hierarchy List; Combinatorics GraphPaths, NatDivides,
    NatDivModLaws; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import GraphPaths NatDivides NatDivModLaws.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. One step *)

(** [Q] moves from [x] to [y]: the first fraction [p/q] of [Q] with
    [q ∣ p·x] has [q·y = p·x]. *)
Fixpoint fr_step (Q : list (nat * nat)) (x y : nat) : Type
  := match Q with
     | nil => Empty
     | (p, q) :: Q => (q * y = p * x) + ((~ (q | p * x)) * fr_step Q x y)
     end.

(** [[5/7; 2/1]] moves from [7] to [5]. *)
Example fr_step_example : fr_step ((5, 7) :: (2, 1) :: nil) 7 5 := inl idpath.

Lemma fr_divides {p q x y : nat} (e : q * y = p * x) : (q | p * x).
Proof.
  exact (y; nat_mul_comm y q @ e).
Defined. (* data: the quotient is the witness *)

Section Step.

  Context `{Funext}.

  Instance ishprop_fr_step (Q : list (nat * nat)) (x y : nat) : IsHProp (fr_step Q x y).
  Proof.
    induction Q as [| [p q] Q IH]; cbn [fr_step]; [exact _ |].
    refine (ishprop_sum _ _ _). intros e [n _]. exact (n (fr_divides e)).
  Defined. (* data: an instance *)

End Step.

(** * 2. Regular programs are deterministic *)

(** No denominator is [0]. *)
Fixpoint fr_regular (Q : list (nat * nat)) : Type
  := match Q with
     | nil => Unit
     | (p, q) :: Q => (0 < q) * fr_regular Q
     end.

Example fr_regular_example : fr_regular ((5, 7) :: (2, 1) :: nil) := (_, (_, tt)).

Theorem fr_step_det (Q : list (nat * nat)) (hQ : fr_regular Q) (x y z : nat)
  (s : fr_step Q x y) (t : fr_step Q x z)
  : y = z.
Proof.
  induction Q as [| [p q] Q IH]; [destruct s |].
  destruct hQ as [hq hQ], s as [e | [n s]], t as [e' | [n' t]].
  - exact (isinj_nat_mul_l q hq _ _ (e @ e'^)).
  - destruct (n' (fr_divides e)).
  - destruct (n (fr_divides e')).
  - exact (IH hQ s t).
Qed.

(** * 3. Stopping and halting *)

(** [Q] stops at [x]: no fraction applies. *)
Definition fr_stop (Q : list (nat * nat)) (x : nat) : Type
  := forall y, ~ fr_step Q x y.

Lemma fr_stop_nil (x : nat) : fr_stop nil x.
Proof.
  intros y s. exact s.
Qed.

Lemma fr_stop_cons_iff (p q : nat) (Q : list (nat * nat)) (x : nat)
  : fr_stop ((p, q) :: Q) x <-> (~ (q | p * x)) * fr_stop Q x.
Proof.
  split.
  - intro h. refine (_, fun y s => h y (inr (_, s))).
    + intros [k e]. exact (h k (inl (nat_mul_comm q k @ e))).
    + intros [k e]. exact (h k (inl (nat_mul_comm q k @ e))).
  - intros [n h] y [e | [_ s]].
    + exact (n (fr_divides e)).
    + exact (h y s).
Qed.

(** [[1/2]] stops at [1]. *)
Example fr_stop_example : fr_stop ((1, 2) :: nil) 1.
Proof.
  refine (snd (fr_stop_cons_iff 1 2 nil 1) (_, fr_stop_nil 1)).
  intros [[| k] e]; cbn in e; [exact (neq_nat_zero_succ _ e) |].
  exact (neq_nat_zero_succ _ (path_nat_succ _ _ e)^).
Qed.

(** [Q] halts from [s]: it reaches a state where it stops. *)
Definition fr_halts (Q : list (nat * nat)) (s : nat) : Type
  := hexists (fun x => prod (merely (gpaths (fr_step Q) s x)) (fr_stop Q x)).

(** [[1/2]] halts from [4], through [2] to [1]. *)
Example fr_halts_example : fr_halts ((1, 2) :: nil) 4
  := tr (1; (tr (@gcons _ (fr_step ((1, 2) :: nil)) 4 2 1 (inl idpath)
                   (@gcons _ (fr_step ((1, 2) :: nil)) 2 1 1 (inl idpath) (gnil 1))),
             fr_stop_example)).
