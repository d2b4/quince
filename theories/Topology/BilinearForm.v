(** Bilinear forms on a real inner product space. A bilinear form [a]
    ([IsBilinear a]) is additive and homogeneous in each argument, so
    each [a u] is a linear functional; it is bounded by [m]
    ([IsBoundedForm a m]) when [|a u v| ≤ m ‖u‖ ‖v‖], and then each
    [a u] is bounded; it is coercive with constant [α > 0]
    ([IsCoercive a α]) when [α ‖v‖² ≤ a v v]. The inner product is a
    bilinear form bounded by [1] and coercive with constant [1]. For a
    coercive form, [a u = f = a u'] forces [u = u'], the uniqueness half
    of the Lax-Milgram theorem ([LaxMilgram]).

    Original; the definitions are the textbook ones (Evans, Partial
    Differential Equations, section 6.2.1), with Mathlib's
    [IsCoercive] read for the shape.

    Contents:
    1. Bilinear forms
    2. Bounded and coercive forms; solutions are unique

    Layer: Topology.
    Dependencies: InnerProduct, InnerNorm, Parallelogram,
    LinearFunctional; Algebra Module; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities, Abs; Hierarchy Operations, Notations,
    Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    OrderedSquares; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Algebra Require Import Module.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import InnerProduct InnerNorm Parallelogram LinearFunctional.

Local Open Scope hierarchy_scope.

(** * 1. Bilinear forms *)

Section Bilinear.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} `{!IsLeftModule R V}.

  Class IsBilinear (a : V -> V -> R) := {
    bilinear_plus_l : forall u v w : V, a (u + v) w = a u w + a v w ;
    bilinear_scalar_l : forall (r : R) (u w : V), a (scalar r u) w = r * a u w ;
    bilinear_plus_r : forall u v w : V, a u (v + w) = a u v + a u w ;
    bilinear_scalar_r : forall (r : R) (u w : V), a u (scalar r w) = r * a u w }.

  Context (a : V -> V -> R) `{!IsBilinear a}.

  Global Instance islinearfunctional_form_r (u : V) : IsLinearFunctional (a u).
  Proof. split; [exact (bilinear_plus_r u) | exact (fun r w => bilinear_scalar_r r u w)]. Qed.

  Lemma bilinear_minus_l (u v w : V) : a (u - v) w = a u w - a v w.
  Proof.
    rewrite bilinear_plus_l.
    rewrite <- (scalar_neg_l (R := R) one v @ ap neg (scalar_one v)).
    rewrite bilinear_scalar_l. ring_paths.
  Qed.

End Bilinear.

(** * 2. Bounded and coercive forms; solutions are unique *)

Section Forms.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition IsBoundedForm (a : V -> V -> R) (m : R) : Type
    := prod (0 ≤ m) (forall u v : V, Rabs (a u v) ≤ m * inner_norm ip u * inner_norm ip v).

  Definition IsCoercive (a : V -> V -> R) (al : R) : Type
    := prod (0 < al) (forall v : V, al * ip v v ≤ a v v).

  Global Instance isbilinear_inner : IsBilinear ip.
  Proof.
    split; [exact (inner_plus_l ip) | exact (inner_scalar_l ip) | exact (inner_plus_r ip)
            | exact (inner_scalar_r ip)].
  Qed.

  Example isboundedform_inner : IsBoundedForm ip 1.
  Proof.
    refine (Rlt_le_incl _ _ Rlt_0_1, fun u v => _).
    refine (Rle_rewrite_r (_ : inner_norm ip u * inner_norm ip v = _) (inner_abs_le_norm ip u v)).
    ring_paths.
  Qed.

  Example iscoercive_inner : IsCoercive ip 1.
  Proof.
    refine (Rlt_0_1, fun v => Rle_rewrite_l (_ : ip v v = _) (Rle_refl _)). ring_paths.
  Qed.

  Context (a : V -> V -> R) `{!IsBilinear a}.

  Lemma isbounded_form_r (m : R) (bm : IsBoundedForm a m) (u : V) : IsBounded ip (a u).
  Proof.
    refine (tr (m * inner_norm ip u; (Rmult_le_pos _ _ (fst bm) (inner_norm_nonneg ip u),
                                      fun w => snd bm u w))).
  Qed.

  Theorem lax_milgram_unique (al : R) (ca : IsCoercive a al) (f : V -> R) (u u' : V)
    (h : forall v, a u v = f v) (h' : forall v, a u' v = f v)
    : u = u'.
  Proof.
    apply (minus_cancel ip). apply (inner_self_zero ip).
    pose proof (snd ca (u - u')) as c.
    rewrite (bilinear_minus_l a), h, h' in c.
    pose proof (inner_self_nonneg ip (u - u')) as q.
    apply Rle_antisym; [| exact q].
    apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l al _ (fst ca) _).
    refine (Rle_rewrite_r (_ : - (al * ip (u - u') (u - u')) = _) _); [ring_paths |].
    assert (e : f (u - u') - f (u - u') = 0) by ring_paths. rewrite e in c. linarith.
  Qed.

End Forms.
