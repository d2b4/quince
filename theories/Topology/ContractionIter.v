(** A map one of whose iterates is a contraction has a unique fixed point. If [f^m] contracts
    a complete metric space, its fixed point [x] is fixed by [f] as well: [f x] is another fixed
    point of [f^m], since [f^m (f x) = f (f^m x)]. Every fixed point of [f] is one of [f^m], so
    [f] has at most one, and having one is a proposition.

    Written here, following G. Teschl, *Ordinary Differential Equations and Dynamical
    Systems*, the author's preliminary version of the AMS book (preface dated April 2012),
    section 2.3, Problem 2.10, p. 42 (Weissinger's Theorem 2.4, p. 39, is the form with
    [Σ θₘ < ∞]).

    Contents:
    1. Fixed points of a map and of its iterate
    2. Existence and uniqueness
    3. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import Metric CompleteMetric Contraction.

Local Open Scope hierarchy_scope.

Section IterContraction.

  Context {X : Type} (d : X -> X -> R) `{!IsMetric d} (f : X -> X) (m : nat) (k : R)
    (hc : IsContraction d k (fun x => nat_iter m f x)).

  (** * 1. Fixed points of a map and of its iterate *)

  Lemma nat_iter_fixed (x : X) (hx : f x = x) (j : nat) : nat_iter j f x = x.
  Proof.
    induction j as [| j IH].
    - reflexivity.
    - exact (ap f IH @ hx).
  Qed.

  (** [f] maps a fixed point of [f^m] to another. *)
  Lemma nat_iter_fixed_step (x : X) (hx : nat_iter m f x = x)
    : nat_iter m f (f x) = f x.
  Proof. exact ((nat_iter_succ_r m f x)^ @ ap f hx). Qed.

  (** * 2. Existence and uniqueness *)

  Lemma fixed_point_unique_iter `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : X) (hx : f x = x) (hy : f y = y) : x = y.
  Proof.
    exact (fixed_point_unique d k (fun x => nat_iter m f x) x y
             (nat_iter_fixed x hx m) (nat_iter_fixed y hy m)).
  Qed.

  Global Instance ishprop_fixed_point_iter `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsHProp {x : X & f x = x}.
  Proof.
    pose proof (ishset_metric d). apply hprop_allpath. intros [x hx] [y hy].
    apply path_sigma_hprop. exact (fixed_point_unique_iter x y hx hy).
  Qed.

  (** Teschl's Problem 2.10. *)
  Theorem banach_fixed_point_iter `{lem : ExcludedMiddle} `{ua : Univalence} `{!IsComplete d}
      (h : merely X) : {x : X & f x = x}.
  Proof.
    destruct (banach_fixed_point d k (fun x => nat_iter m f x) h) as [x hx].
    exists x.
    exact (fixed_point_unique d k (fun x => nat_iter m f x) (f x) x
             (nat_iter_fixed_step x hx) hx).
  Qed.

End IterContraction.

(** * 3. Examples *)

(** [f^0] is the identity. *)
Example nat_iter_zero {X : Type} (f : X -> X) (x : X) : nat_iter 0%nat f x = x := idpath.

(** [f^2 (x) = f (f x)]. *)
Example nat_iter_two {X : Type} (f : X -> X) (x : X) : nat_iter 2%nat f x = f (f x) := idpath.
