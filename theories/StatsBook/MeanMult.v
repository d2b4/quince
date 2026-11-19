(** (Non-)Multiplicativity of the expected value.
    StatProofBook P55 (mean-mult), whose theorem is
    Part 1: If X, Y independent, then E[XY] = E[X]*E[Y].
    Part 2: For dependent X, Y it can fail.
    This file models no variable and proves nothing of part 1.
    [mean_nonmult_example] proves the arithmetic that ends part 2's
    counterexample, 1/2 <> 1/4, as: no x has x * 2 = 1 and x = x * x;
    the dependent Bernoulli variables are not modelled.

    Source: StatProofBook P55 (mean-mult), "(Non-)Multiplicativity of
    the expected value", Joram Soch, 2020-02-17,
    https://statproofbook.github.io/P/mean-mult.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the last arithmetic of the stated theorem's part 2; nothing of part 1);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Part 2: Counterexample with dependent Bernoulli RVs.
    Joint: P(0,0)=1/2, P(0,1)=0, P(1,0)=0, P(1,1)=1/2.
    E[XY] = 1/2, but E[X]*E[Y] = 1/4.
    In HoTT: 1/2 <> 1/2 * (1/2), i.e., these are not equal.
    Reformulated without division to avoid field side conditions:
    if x * 2 = 1 and x = x * x, then 1 = 0. *)
Theorem mean_nonmult_example : forall x : R,
  x * 2 = 1 ->
  x = x * x ->
  Empty.
Proof.
  intros x H1 H2.
  (* From H2: x = x*x, multiply both sides by 2:
     x*2 = x*x*2. By H1: 1 = x*x*2.
     From H2 again: x*x = x*x*x*... but simpler:
     x*2 = 1, x = x*x, so x*(x*2) = x*1, i.e., x*x*2 = x.
     But x*x = x, so x*2 = 1 but also x*x*2 = x*2 = 1,
     and x*x*2 = x (from x*x = x and *2). Wait, let me be precise. *)
  (* From H1: x*2 = 1. From H2: x = x*x.
     So x*x*2 = x*2 = 1 [using H2 on lhs].
     But x*x*2 = (x*x)*2 = x*2 [nope, that's the same].
     Actually: x*2 = 1 and x = x*x.
     Then 1 = x*2 = (x*x)*2 [by H2^] = x*(x*2) [by ring] = x*1 [by H1] = x.
     So x = 1. But x*2 = 1 means 1*2 = 1, so 2 = 1, so 1 = 0. *)
  apply R1_neq_R0.
  (* Step 1: 1 = x *)
  assert (H1x : (1 : R) = x).
  { transitivity (x * 2).  (* 1 = x*2 by H1^ *)
    - exact H1^.
    - transitivity (x * x * 2).  (* x*2 = x*x*2 by ap (_*2) H2^ *)
      + exact (ap (fun w => w * 2) H2).
      + transitivity (x * (x * 2)).  (* x*x*2 = x*(x*2) by ring *)
        * cring_paths.
        * transitivity (x * 1).  (* x*(x*2) = x*1 by ap (x*_) H1 *)
          { exact (ap (fun w => x * w) H1). }
          { cring_paths. }  (* x*1 = x *) }
  (* Step 2: 2 = 1 *)
  assert (H2eq1 : (2 : R) = 1).
  { transitivity (x * 2).
    - transitivity (1 * 2).
      + cring_paths.
      + exact (ap (fun w => w * 2) H1x).
    - exact H1. }
  (* Step 3: 1 = 0 from 2 = 1 *)
  transitivity (2 + neg (1 : R)).
  - cring_paths.
  - transitivity (1 + neg (1 : R)).
    + exact (ap (fun w => w + neg (1 : R)) H2eq1).
    + cring_paths.
Qed.

End Classical.
