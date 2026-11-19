(** Dense subsets of a metric space. A subset is dense ([IsDense]) when
    every open ball meets it, and a sequence is dense ([IsDenseSeq]) when
    every ball holds one of its terms; then its terms form a dense subset
    ([dense_seq_image]). A subset has empty interior ([empty_interior])
    when no open ball lies inside it. These are the statements
    [Topology/Baire] reads and a separable space names, without the
    Baire category theorem.

    Original, following Axler, Measure, Integration & Real Analysis,
    Springer GTM 282 (2020), section 6E, for the statements. Split from
    [Topology/Baire].

    Contents:
    1. Dense subsets, dense sequences and empty interiors
    2. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Metric.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Dense.

  Context {X : Type} (d : X -> X -> R).

  (** * 1. Dense subsets, dense sequences and empty interiors *)

  (** Every open ball meets [G]. *)
  Definition IsDense (G : X -> HProp) : Type
    := forall (x : X) (e : R), 0 < e -> merely {y : X & (ball d x e y * G y)%type}.

  (** Every open ball holds a term of [e]; the space is then separable. *)
  Definition IsDenseSeq (e : nat -> X) : Type
    := forall (x : X) (eps : R), 0 < eps -> merely {k : nat & d x (e k) < eps}.

  (** The terms of a dense sequence form a dense subset. *)
  Definition dense_seq_image (e : nat -> X) (he : IsDenseSeq e)
    : IsDense (fun y => Build_HProp (merely {k : nat & e k = y}))
    := fun x eps p => Trunc_functor (-1) (fun kh => (e kh.1; (kh.2, tr (kh.1; idpath)))) (he x eps p).

  (** No open ball lies inside [F]. *)
  Definition empty_interior (F : X -> HProp) : Type
    := forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F.

End Dense.

(** * 2. Examples *)

Example isdense_at {X : Type} (d : X -> X -> R) (G : X -> HProp)
  : IsDense d G = forall (x : X) (e : R), 0 < e -> merely {y : X & (ball d x e y * G y)%type}
  := idpath.

Example isdenseseq_at {X : Type} (d : X -> X -> R) (e : nat -> X)
  : IsDenseSeq d e = forall (x : X) (eps : R), 0 < eps -> merely {k : nat & d x (e k) < eps}
  := idpath.

Example empty_interior_at {X : Type} (d : X -> X -> R) (F : X -> HProp)
  : empty_interior d F = forall (x : X) (e : R), 0 < e -> ~ subset (ball d x e) F
  := idpath.

(** The whole space is dense: each ball holds its center. *)
Example isdense_top {X : Type} (d : X -> X -> R) `{!IsMetric d} : IsDense d (⊤ : X -> HProp).
Proof. intros x e he. exact (tr (x; (ball_center d x e he, tt))). Qed.

End Classical.
