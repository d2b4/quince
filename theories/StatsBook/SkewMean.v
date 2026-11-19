(** Partition of skewness into expected values.
    StatProofBook P407 (skew-mean), whose theorem is
    Skew(X) = (E[X^3] - 3*mu*sigma^2 - mu^3) / sigma^3 for a random
    variable X. This file models no variable: the moments are real
    numbers, and E[(X - mu)^3] expanded by linearity of E, with
    E[X^2] = sigma^2 + mu^2, is the definition [skew_centered]; what is
    proved is the final rearrangement.

    Source: StatProofBook P407 (skew-mean), "Partition of skewness into
    expected values", Thomas J. Faulkenberry, 2023-04-20,
    https://statproofbook.github.io/P/skew-mean.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem in terms of moments); see the LICENSE file in this directory and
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

(** Centered skewness after expanding (X-mu)^3 and applying linearity:
    E[X^3] - 3*E[X^2]*mu + 3*E[X]*mu^2 - mu^3,
    factoring E[X^2] = sigma^2 + mu^2.  *)
Definition skew_centered (E_X3 E_X sigma : R) : R :=
  (E_X3 - 3 * (sigma * sigma + E_X * E_X) * E_X +
   3 * E_X * E_X * E_X - E_X * E_X * E_X) / (sigma * sigma * sigma).

Definition skew_partition (E_X3 E_X sigma : R) : R :=
  (E_X3 - 3 * E_X * sigma * sigma - E_X * E_X * E_X) / (sigma * sigma * sigma).

Theorem skew_mean : forall E_X3 E_X sigma : R,
  skew_centered E_X3 E_X sigma = skew_partition E_X3 E_X sigma.
Proof.
  intros. unfold skew_centered, skew_partition.
  apply (ap (fun x => x / (sigma * sigma * sigma))). cring_paths.
Qed.

End Classical.
