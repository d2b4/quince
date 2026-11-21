(** Climbing up to a natural number. The inductive family
    [increasing_geq n m] climbs from [m] up to [n] one step at a time,
    so a structural recursion on it runs upwards from [m], where one on
    [leq] runs downwards; every [m <= n] gives a climb and back
    ([increasing_geq_n_0], [increasing_geq_minus], [leq_equivalent]).
    Also a transparent copy of a proof of [n <= m] ([leq_wrapper]), and
    a symmetric reflexive relation that holds for every [n < m] holding
    everywhere ([symmetric_rel_total_order]).

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Nat.Arithmetic, lines 173–223 and 253–287; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); its proofs are upstream's, over the
    kernel's Spaces.Nat.Core and Numbers/NatArithmetic.

    Contents:
    1. Climbing up to [n]: [increasing_geq]
    2. Transparent inequalities and total relations

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Nat.Arithmetic (lines 173–223,
    253–287: increasing_geq and its schemes, increasing_geq_S_n,
    increasing_geq_n_0, increasing_geq_minus, leq_equivalent, leq_wrapper,
    symmetric_rel_total_order); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 75 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Numbers Require Import NatArithmetic.

Local Set Universe Minimization ToSet.

Local Close Scope trunc_scope.
Local Open Scope nat_scope.

(** * 1. Climbing up to [n]: [increasing_geq] *)

(** This inductive type is defined because it lets you loop from [i = 0] up to [i = n] by structural induction on a proof of [increasing_geq n 0]. With the existing [leq] type and the inductive structure of [n], it is easier and more natural to loop downwards from [i = n] to [i = 0], but harder to find the least natural number in the interval $[0,n]$ satisfying a given property. *)

Local Unset Elimination Schemes.

Inductive increasing_geq (n : nat) : nat -> Type0 :=
| increasing_geq_n : increasing_geq n n
| increasing_geq_S (m : nat) : increasing_geq n m.+1 ->
                               increasing_geq n m.

Scheme increasing_geq_ind := Induction for increasing_geq Sort Type.
Scheme increasing_geq_rec := Minimality for increasing_geq Sort Type.
Definition increasing_geq_rect := increasing_geq_rec.

Local Set Elimination Schemes.

(** Climbing from [1] to [3] takes two steps. *)
Example increasing_geq_3_1 : increasing_geq 3 1
  := increasing_geq_S 3 1 (increasing_geq_S 3 2 (increasing_geq_n 3)).

(** Recursion on the climb counts its steps. *)
Example increasing_geq_rect_steps
  : increasing_geq_rect 3 (fun _ => nat) 0 (fun _ _ k => k.+1) 1 increasing_geq_3_1 = 2
  := idpath.

Proposition increasing_geq_S_n (n m : nat)
  : increasing_geq n m -> increasing_geq n.+1 m.+1.
Proof.
  intro a.
  induction a.
  - constructor.
  - by constructor.
Defined. (* data: a climb *)

Proposition increasing_geq_n_0 (n : nat) : increasing_geq n 0.
Proof.
  simple_induction n n IHn.
  - constructor.
  - induction IHn.
    + constructor; by constructor.
    + constructor; by assumption.
Defined. (* data: a climb *)

Lemma increasing_geq_minus (n k : nat)
  : increasing_geq n (n - k).
Proof.
  simple_induction k k IHk.
  - destruct (symmetric_paths _ _ (nat_sub_zero_r n)); constructor.
  - destruct (@leq_dichotomy n k) as [l | g].
    + destruct (equiv_nat_sub_leq _)^ in IHk.
      apply leq_succ_r in l.
      destruct (equiv_nat_sub_leq _)^. exact IHk.
    + change k.+1 with (1 + k). destruct (nat_add_comm k 1).
      destruct (symmetric_paths _ _ (nat_sub_r_add n k 1)).
      destruct (symmetric_paths _ _ (@predeqminus1 (n - k))).
      apply increasing_geq_S.
      unfold ">", "<" in *.
      apply equiv_lt_lt_sub in g.
      by (destruct (symmetric_paths _ _ (nat_succ_pred (n - k) _))).
Defined. (* data: a climb *)

Proposition leq_equivalent (n m : nat)
  : n <= m <-> increasing_geq m n.
Proof.
  split.
  - intro ineq. induction ineq.
    + constructor.
    + apply increasing_geq_S_n in IHineq; constructor; assumption.
  - intro a.
    induction a.
    + constructor.
    + exact (leq_succ_l _).
Defined. (* data: climbs and inequalities *)

(** * 2. Transparent inequalities and total relations *)

(** This tautology accepts a (potentially opaqued or QED'ed) proof of [n <= m], and returns a transparent proof which can be computed with (i.e., one can loop from n to m) *)
Definition leq_wrapper {n m : nat} : n <= m -> n <= m.
Proof.
  intro ineq.
  destruct (@leq_dichotomy n m) as [l | g].
  - exact l.
  - contradiction (lt_irrefl m (lt_lt_leq_trans g ineq)).
Defined. (* computes: [leq_wrapper_computes] *)

Proposition symmetric_rel_total_order (R : nat -> nat -> Type)
            {p : Symmetric R} {p' : Reflexive R}
  : (forall n m : nat, n < m -> R n m) -> (forall n m : nat, R n m).
Proof.
  intros A n m.
  destruct (@leq_dichotomy m n) as [m_leq_n | m_gt_n].
  - apply symmetry. destruct m_leq_n.
    + apply reflexivity.
    + apply A. apply leq_succ. assumption.
  - apply A, m_gt_n.
Defined. (* data: [R] is any type family *)

(** The transparent copy computes, here to [leq_succ_r (leq_refl 2)]. *)
Example leq_wrapper_computes : @leq_wrapper 2 3 _ = leq_succ_r (leq_refl 2)
  := idpath.
