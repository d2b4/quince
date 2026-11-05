(** Joint continuity through a point of [R]ⁿ. A finite sum of jointly
    continuous functions of two real variables is jointly continuous
    ([cont2_sum_fin]); a function on [R]ⁿ continuous at [Φ (s0, t0)],
    composed with a path [Φ] whose coordinates are jointly continuous
    at [(s0, t0)], is jointly continuous there ([cont2_compose_vec]):
    the squared distance [Σᵢ (Φᵢ (s, t) - Φᵢ (s0, t0))²] is itself
    jointly continuous and vanishes at [(s0, t0)]. With one variable
    held fixed this gives continuity along a path
    ([continuity_pt_compose_vec]).

    Original; these are the joint continuity statements that
    differentiation under the integral sign
    (Analysis/ParamDerivative) needs for integrands built from maps on
    [R]ⁿ.

    Contents:
    1. Sums and slices
    2. Composition through [R]ⁿ

    Layer: Analysis.
    Dependencies: FrechetDerivative, ContinuityVec, ParamContinuity,
    JointContinuity, Continuity, ProductDivergent; LinearAlgebra
    DotProduct; Combinatorics ListSum; Algebra Module, FreeModule;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Dist;
    Hierarchy FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Continuity FrechetDerivative ContinuityVec ParamContinuity
  JointContinuity ProductDivergent.

Local Open Scope hierarchy_scope.

(** * 1. Sums and slices *)

Lemma cont2_sum_fin (n : nat) (F : Fin n -> R -> R -> R) (s0 t0 : R)
  (hF : forall i, cont2_at (F i) s0 t0)
  : cont2_at (fun s t => sum_fin n (fun i => F i s t)) s0 t0.
Proof.
  induction n as [| n IH].
  - exact (cont2_const 0 s0 t0).
  - exact (cont2_plus _ _ s0 t0 (IH (fun k => F (inl k)) (fun k => hF (inl k))) (hF (inr tt))).
Qed.

(** Holding the first variable at [s0] leaves a function continuous at [t0]. *)
Lemma cont2_slice_snd (f : R -> R -> R) (s0 t0 : R) (hf : cont2_at f s0 t0)
  : continuity_pt (f s0) t0.
Proof.
  apply continuity_pt_of_full. intros eps he.
  refine (Trunc_functor (-1) _ (hf eps he)). intros [r [pr hr]].
  exists r. exact (pr, fun t ht => hr s0 t (Rlt_rewrite_l (Rdist_eq s0)^ pr) ht).
Qed.

Example cont2_slice_snd_const (k s0 t0 : R) : continuity_pt (fun _ => k) t0
  := cont2_slice_snd (fun _ _ => k) s0 t0 (cont2_const k s0 t0).

(** * 2. Composition through [R]ⁿ *)

Section ComposeVec.

  Context `{Funext}.

  Lemma cont2_compose_vec {n : nat} (h : fvec (R := R) n -> R) (Phi : R -> R -> fvec (R := R) n)
    (s0 t0 : R) (hPhi : forall i, cont2_at (fun s t => Phi s t i) s0 t0)
    (hh : continuous_at_vec (fun z (_ : Fin 1) => h z) (Phi s0 t0))
    : cont2_at (fun s t => h (Phi s t)) s0 t0.
  Proof.
    intros eps he.
    pose proof (Rmult_lt_0_compat _ _ he he) as he2.
    refine (Trunc_rec _ (hh _ he2)). intros [d [pd hd]].
    set (D := fun s t => sum_fin n (fun i => (Phi s t i - Phi s0 t0 i) * (Phi s t i - Phi s0 t0 i))).
    assert (cD : cont2_at D s0 t0).
    { apply cont2_sum_fin; intro i.
      apply cont2_mult; apply cont2_plus; try exact (hPhi i); exact (cont2_const _ s0 t0). }
    refine (near2_mono _ _ _ _ _ (cD d pd)). intros s t hst.
    assert (D0 : D s0 t0 = 0) by (apply sum_fin_vanish; intro i; ring_paths).
    rewrite D0, Rdist_0_r in hst.
    set (v := Phi s t - Phi s0 t0).
    assert (ev : Phi s t = Phi s0 t0 + v)
      by (apply path_forall; intro i;
          change (Phi s t i = Phi s0 t0 i + (Phi s t i - Phi s0 t0 i)); ring_paths).
    pose proof (hd v (Rle_lt_trans _ _ _ (Rle_abs _) hst)) as hv.
    change (dot (fun _ : Fin 1 => h (Phi s0 t0 + v) - h (Phi s0 t0))
              (fun _ => h (Phi s0 t0 + v) - h (Phi s0 t0)) < eps * eps) in hv.
    rewrite dot_fin1 in hv.
    rewrite ev. exact (abs_lt_of_sqr_lt _ _ he hv).
  Qed.

  (** Along a path [phi] continuous at [t0], coordinate by coordinate. *)
  Lemma continuity_pt_compose_vec {n : nat} (h : fvec (R := R) n -> R)
    (phi : R -> fvec (R := R) n) (t0 : R) (hphi : forall i, continuity_pt (fun t => phi t i) t0)
    (hh : continuous_at_vec (fun z (_ : Fin 1) => h z) (phi t0))
    : continuity_pt (fun t => h (phi t)) t0.
  Proof.
    refine (cont2_slice_snd (fun _ t => h (phi t)) t0 t0
              (cont2_compose_vec h (fun _ t => phi t) t0 t0 _ hh)).
    intro i. exact (cont2_comp (fun t => phi t i) (fun _ t => t) t0 t0 (cont2_snd t0 t0) (hphi i)).
  Qed.

End ComposeVec.
