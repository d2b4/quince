(** The primitive of a continuous function: under [ExcludedMiddle], for
    [f] continuous at every point, [primitive f hc a x] is the integral
    of [f] from [a] to [x], with a minus sign when [x < a]. Each
    increment [primitive v - primitive u] for [u ≤ v] is the integral
    over [[u, v]], by Chasles' relation in the three positions of [a],
    so by Analysis/IntegralDerivative the primitive has derivative
    [f x] at every [x]: the first form of the fundamental theorem of
    calculus.

    Original. The statements follow Rocq Stdlib's RiemannInt.v
    ([primitive], [RiemannInt_P9], [RiemannInt_P28], rocq-stdlib 9.1.0),
    with continuity on all of [R] in place of an interval; nothing is
    copied.

    Contents:
    1. The integral over a point
    2. The primitive and its increments
    3. The derivative of the primitive

    Layer: Analysis.
    Dependencies: Reals Axioms, Derived, Ring, Order, Inequalities; Analysis
    Continuity, Derivatives, ExtremeValue, DarbouxSums, Integral,
    IntegralContinuous, IntegralAdditive, IntegralDerivative; Hierarchy
    Operations and Notations; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Analysis Require Import Continuity Derivatives ExtremeValue DarbouxSums Integral.
From Quince.Analysis Require Import IntegralContinuous IntegralAdditive IntegralDerivative.
Local Open Scope hierarchy_scope.

(** * 1. The integral over a point *)

Lemma RiemannInt_degenerate (f : R -> R) (a : R) (pr : Riemann_integrable f a a)
  : RiemannInt f a a pr = 0.
Proof.
  refine (RiemannInt_unique f a a 0 pr (_, _)).
  - intros s hs. exact (lower_le_upper f a a s 0 hs (upper_nil a)).
  - intros S hS. exact (upper_sum_nonneg_degenerate f a S hS).
Qed.

Section Primitive.

  Context `{ExcludedMiddle} (f : R -> R) (hc : forall x, continuity_pt f x).

  (** * 2. The primitive and its increments *)

  Definition cont_integrable (u v : R) (uv : u ≤ v) : Riemann_integrable f u v
    := continuity_implies_RiemannInt f u v uv (fun x _ _ => hc x).

  Definition primitive (a x : R) : R
    := match Rle_lt_dec a x with
       | inl ax => RiemannInt f a x (cont_integrable a x ax)
       | inr xa => - RiemannInt f x a (cont_integrable x a (Rlt_le_incl _ _ xa))
       end.

  Lemma primitive_le (a x : R) (ax : a ≤ x) (pr : Riemann_integrable f a x)
    : primitive a x = RiemannInt f a x pr.
  Proof.
    unfold primitive. destruct (Rle_lt_dec a x) as [p | p].
    - exact (RiemannInt_P_indep f a x _ _).
    - exact (Empty_rec (Rlt_not_le _ _ p ax)).
  Qed.

  Lemma primitive_lt (a x : R) (xa : x < a) (pr : Riemann_integrable f x a)
    : primitive a x = - RiemannInt f x a pr.
  Proof.
    unfold primitive. destruct (Rle_lt_dec a x) as [p | p].
    - exact (Empty_rec (Rlt_not_le _ _ xa p)).
    - exact (ap neg (RiemannInt_P_indep f x a _ _)).
  Qed.

  Lemma primitive_a (a : R) : primitive a a = 0.
  Proof.
    exact (primitive_le a a (Rle_refl a) (cont_integrable a a (Rle_refl a))
           @ RiemannInt_degenerate f a _).
  Qed.

  Lemma primitive_increment (a u v : R) (uv : u ≤ v) (pr : Riemann_integrable f u v)
    : primitive a v - primitive a u = RiemannInt f u v pr.
  Proof.
    destruct (Rle_lt_dec a u) as [au | ua].
    - pose proof (Rle_trans _ _ _ au uv) as av.
      rewrite (primitive_le a v av (cont_integrable a v av)),
        (primitive_le a u au (cont_integrable a u au)).
      rewrite <- (RiemannInt_Chasles f a u v (cont_integrable a u au) pr).
      ring_paths.
    - pose proof (Rlt_le_incl _ _ ua) as ua'.
      rewrite (primitive_lt a u ua (cont_integrable u a ua')).
      destruct (Rle_lt_dec a v) as [av | va].
      + rewrite (primitive_le a v av (cont_integrable a v av)),
          <- (RiemannInt_Chasles f u a v (cont_integrable u a ua') (cont_integrable a v av) pr).
        ring_paths.
      + pose proof (Rlt_le_incl _ _ va) as va'.
        rewrite (primitive_lt a v va (cont_integrable v a va')),
          <- (RiemannInt_Chasles f u v a pr (cont_integrable v a va') (cont_integrable u a ua')).
        ring_paths.
  Qed.

  (** * 3. The derivative of the primitive *)

  Theorem derivable_pt_lim_primitive (a x : R) : derivable_pt_lim (primitive a) x (f x).
  Proof.
    refine (derivable_pt_lim_of_increments (primitive a) f x 1 Rlt_0_1 _ (hc x)).
    intros u v _ uv _. exists (cont_integrable u v uv).
    exact (primitive_increment a u v uv _).
  Qed.

End Primitive.

Example primitive_const_a `{ExcludedMiddle} (c a : R)
  : primitive (fun _ => c) (fun x => continuity_pt_const c x) a a = 0
  := primitive_a _ _ a.
