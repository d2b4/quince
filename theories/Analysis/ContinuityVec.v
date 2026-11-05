(** Continuity at a point of maps [Rⁿ → Rᵐ], in the form
    Analysis/FrechetDerivative's [continuous_at_vec] gives it, with the
    squared norm [dot]: it looks only near the point, constants are
    continuous, and sums of maps continuous at a point are continuous
    there, by [dot (u + v) (u + v) ≤ 2 dot u u + 2 dot v v]
    (Analysis/VectorBounds).

    Original.

    Layer: Analysis.
    Dependencies: FrechetDerivative, VectorBounds; Reals Axioms,
    Derived, Ring, Order, Inequalities, MinMax; Numbers Linarith;
    Algebra FreeModule; LinearAlgebra DotProduct; Hierarchy
    Operations, Notations, Orders, FinSets; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import VectorBounds FrechetDerivative.

Local Open Scope hierarchy_scope.

Section ContinuityVec.

  Context `{Funext}.

  (** Continuity at [x] is local: maps equal on a ball around [x]
      are continuous at [x] together. *)
  Lemma continuous_at_vec_local {n m : nat} (F G : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (r : R) (pr : 0 < r)
    (h : forall k, dot k k < r -> F (x + k) = G (x + k))
    : continuous_at_vec F x -> continuous_at_vec G x.
  Proof.
    intros cF.
    assert (e0 : F x = G x).
    { assert (z : x + 0 = x)
        by (apply path_forall; intro i; change (x i + 0 = x i :> R); ring_paths).
      rewrite <- z. apply h. rewrite (dot_zero_l 0). exact pr. }
    intros eps pe. pose proof (cF eps pe) as hd. strip_truncations.
    destruct hd as [d [pd hd]].
    apply tr; exists (Rmin d r); split.
    - exact (Rmin_pos _ _ pd pr).
    - intros k hk.
      rewrite <- e0, <- (h k (Rlt_le_trans _ _ _ hk (Rmin_r d r))).
      exact (hd k (Rlt_le_trans _ _ _ hk (Rmin_l d r))).
  Qed.

  (** Constants are continuous. *)
  Lemma continuous_at_vec_const {n m : nat} (c : fvec (R := R) m) (x : fvec (R := R) n)
    : continuous_at_vec (fun _ => c) x.
  Proof.
    intros eps pe. apply tr; exists 1; split; [exact Rlt_0_1|]. intros h _.
    assert (e : c - c = 0)
      by (apply path_forall; intro i; change (c i - c i = 0 :> R); ring_paths).
    rewrite e, (dot_zero_l 0). exact pe.
  Qed.

  (** Sums of maps continuous at [x] are continuous at [x], by
      [dot (u + v) (u + v) ≤ 2 dot u u + 2 dot v v]. *)
  Lemma continuous_at_vec_plus {n m : nat} (F G : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (cF : continuous_at_vec F x) (cG : continuous_at_vec G x)
    : continuous_at_vec (fun z => F z + G z) x.
  Proof.
    intros eps pe. assert (p4 : 0 < eps / 4) by linarith.
    pose proof (cF _ p4) as hF; pose proof (cG _ p4) as hG. strip_truncations.
    destruct hF as [d1 [p1 h1]], hG as [d2 [p2 h2]].
    apply tr; exists (Rmin d1 d2); split; [exact (Rmin_pos _ _ p1 p2)|].
    intros h hh.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as a.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b.
    assert (e : F (x + h) + G (x + h) - (F x + G x)
                = (F (x + h) - F x) + (G (x + h) - G x)).
    { apply path_forall; intro i.
      change (F (x + h) i + G (x + h) i - (F x i + G x i)
              = (F (x + h) i - F x i) + (G (x + h) i - G x i) :> R).
      ring_paths. }
    rewrite e. pose proof (dot_plus_le (F (x + h) - F x) (G (x + h) - G x)) as q.
    linarith.
  Qed.

End ContinuityVec.
