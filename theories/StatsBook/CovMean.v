(** Partition of covariance into expected values.
    StatProofBook P118 (cov-mean).
    Cov(X,Y) = E[XY] - E[X] * E[Y].
    The last step of the page's proof, for real moments: the centred
    definition E[(X-mu_X)(Y-mu_Y)] after the product is expanded and
    linearity applied, E[XY] - E[Y]E[X] - E[X]E[Y] + E[X]E[Y]
    ([cov_centered]), is E[XY] - E[X]E[Y]; the expansion and linearity
    are taken as given.

    Source: StatProofBook P118 (cov-mean), "Partition of covariance into
    expected values", Joram Soch, 2020-06-02,
    https://statproofbook.github.io/P/cov-mean.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    a step of the stated theorem's proof); see the LICENSE file in this directory and
    docs/sources/licenses/StatProofBook.md. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.StatsBook Require Import StatsLibCov.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** Centered definition of covariance after expanding (X-mu)(Y-nu)
    and applying linearity of E:
    E[(X-E[X])(Y-E[Y])] = E[XY] - E[Y]*E[X] - E[X]*E[Y] + E[X]*E[Y]. *)
Definition cov_centered (E_XY E_X E_Y : R) : R :=
  E_XY - E_Y * E_X - E_X * E_Y + E_X * E_Y.

Theorem cov_mean : forall E_XY E_X E_Y : R,
  cov_centered E_XY E_X E_Y = cov E_XY E_X E_Y.
Proof.
  intros ? ? ?. unfold cov_centered, cov. cring_paths.
Qed.

End Classical.
