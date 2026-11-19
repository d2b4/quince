(** Symmetry of the covariance.
    StatProofBook P353 (cov-symm).
    Cov(X,Y) = Cov(Y,X), with the moments as real numbers and Cov in
    its partition form E[XY] - E[X]E[Y] ([StatsLibCov]'s [cov]), not
    the page's centred definition.

    Source: StatProofBook P353 (cov-symm), "Symmetry of the covariance",
    Joram Soch, 2022-09-26, https://statproofbook.github.io/P/cov-symm.
    Layer: StatsBook.
    License: CC BY-SA 4.0. This file is an adaptation (a formal proof of
    the stated theorem); see the LICENSE file in this directory and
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

(** Cov(X,Y) = Cov(Y,X) since E[XY] = E[YX] and multiplication commutes. *)
Theorem cov_symm : forall E_XY E_X E_Y : R,
  cov E_XY E_X E_Y = cov E_XY E_Y E_X.
Proof.
  intros ? ? ?. unfold cov. cring_paths.
Qed.

End Classical.
