(** Open sets of [Rⁿ]. Vectors are section 9's [fvec n] over the
    axiomatic reals. A set is open when each of its points is the
    centre of a ball [|k|² < r] inside it, with the squared norm
    [|k|² = dot k k] used throughout [Analysis/], so that no square
    root is needed. Topology/EuclideanCompact proves these the open
    sets of the Euclidean metric ([isopenvec_iff_open]). Examples: the
    predicate unfolds to its statement; the whole space is open.

    Original; moved from Analysis/FrechetDerivative on 2026-10-28.

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** [U] is open when each of its points is the centre of a ball
    [dot k k < r] inside [U]. *)
Definition IsOpenVec {n : nat} (U : fvec (R := R) n -> HProp) : Type
  := forall y, U y -> merely {r : R & prod (0 < r) (forall k, dot k k < r -> U (y + k))}.

Example isopenvec_at {n : nat} (U : fvec (R := R) n -> HProp)
  : IsOpenVec U
    = forall y, U y -> merely {r : R & prod (0 < r) (forall k, dot k k < r -> U (y + k))}
  := idpath.

(** The whole space is open. *)
Lemma isopenvec_full {n : nat} : IsOpenVec (n := n) (fun _ => Build_HProp Unit).
Proof. intros y _. apply tr. exists 1. exact (Rlt_0_1, fun _ _ => tt). Qed.

End Classical.
