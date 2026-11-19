(** Non-negativity of the Kullback-Leibler divergence (Gibbs'
    inequality), from ln x <= x - 1 and the normalisation of both mass
    functions, for mass functions on {0, ..., n} with positive values:
    the instance of StatsBook/EntZero's [kl_nonneg0], which allows zero
    masses. StatProofBook P117 (kl-nonneg), whose theorem also says
    KL[P || Q] = 0 iff P = Q; that equality case is EntZero's
    [kl_zero_iff], not proved here.

    Source: StatProofBook P117 (kl-nonneg), "Non-negativity of the Kullback-Leibler divergence", Joram Soch, 2020-05-31,
    https://statproofbook.github.io/P/kl-nonneg.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the first part of the stated theorem);
    see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Sum.
From Quince.StatsBook Require Import StatsLibEntropy EntZero.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Theorem kl_nonneg (p q : nat -> R) (n : nat)
  : (forall i, (i <= n)%nat -> 0 < p i) -> (forall i, (i <= n)%nat -> 0 < q i)
    -> sum_f_R0 p n = 1 -> sum_f_R0 q n = 1 -> 0 ≤ KL_disc p q n.
Proof.
  intros Hp Hq.
  exact (kl_nonneg0 p q n (fun i Hi => Rlt_le_incl _ _ (Hp i Hi))
           (fun i Hi => Rlt_le_incl _ _ (Hq i Hi)) (fun i Hi _ => Hq i Hi)).
Qed.

End Classical.
