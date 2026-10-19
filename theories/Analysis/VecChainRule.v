(** The chain rule for maps [Rⁿ → Rᵐ → Rᵏ]. If [f] has the derivative
    [L] at [x] and [g] has the derivative [M] at [f x]
    (Analysis/FrechetDerivative), then [g ∘ f] has the derivative
    [M ∘ L] at [x]. With [k = f (x + h) - f x], the remainder of the
    composite is [r_g k + M (r_f h)]. The increment [k] is bounded,
    [|k|² ≤ C |h|²] for small [h], since [k = L h + r_f h]; so [r_g k] is
    small against [h], and [M (r_f h)] is too by Analysis/VectorBounds'
    bound [|M v|² ≤ K |v|²].

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (theorem 2-2,
    the chain rule), for the statement; Mathlib's [HasFDerivAt.comp]
    for the shape.

    Contents:
    1. The increment of a differentiable map
    2. The chain rule

    Layer: Analysis.
    Dependencies: VectorBounds, FrechetDerivative; Reals Axioms, Ring,
    Order, Inequalities, MinMax; Algebra Module, ModuleHom, FreeModule,
    Matrix, MatrixRing; LinearAlgebra DotProduct, EuclideanNorm;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares; Numbers Linarith; HoTT
    Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import VectorBounds FrechetDerivative.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section ChainRule.

  Context `{Funext}.

  (** * 1. The increment of a differentiable map *)

  Lemma remainder_split {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (h : fvec n)
    : f (x + h) - f x = remainder f x L h + L h.
  Proof.
    apply path_forall; intro i.
    change (f (x + h) i - f x i = f (x + h) i - f x i - L h i + L h i :> R). ring_paths.
  Qed.

  Theorem deriv_increment {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L)
    : merely {d : R & {C : R & prod (prod (0 < d) (0 ≤ C))
        (forall h, dot h h < d -> dot (f (x + h) - f x) (f (x + h) - f x) ≤ C * dot h h)}}.
  Proof.
    destruct hf as [lf sf].
    set (K := matrix_bound (matrix_of_hom L)).
    pose proof (matrix_bound_nonneg (matrix_of_hom L)) as pK. change (0 ≤ K) in pK.
    refine (Trunc_functor (-1) _ (sf 1 Rlt_0_1)). intros [d [pd h1]].
    exists d, (2 + 2 * K). refine ((pd, _), fun h hh => _); [linarith |].
    rewrite (remainder_split f x L h).
    pose proof (dot_plus_le (remainder f x L h) (L h)) as hp.
    pose proof (h1 h hh) as b1. rewrite Rmult_1_l in b1.
    pose proof (linear_bound L h) as b2. change (dot (L h) (L h) ≤ K * dot h h) in b2.
    assert (k' : (2 + 2 * K) * dot h h = 2 * dot h h + 2 * (K * dot h h)) by ring_paths.
    rewrite k'. linarith.
  Qed.

  (** * 2. The chain rule *)

  Lemma quarter_bound (S A B p q u v E : R) (hS : S ≤ 2 * A + 2 * B) (hA : A ≤ p) (hB : B ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : p + u ≤ E / 4) (hq : q + v ≤ E / 4)
    : S ≤ E.
  Proof.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p4.
    assert (hp' : p ≤ E / 4).
    { refine (Rle_trans _ _ _ _ hp).
      exact (Rle_rewrite_l (Rplus_0_r p) (Rplus_le_compat _ _ _ _ (Rle_refl p) hu)). }
    assert (hq' : q ≤ E / 4).
    { refine (Rle_trans _ _ _ _ hq).
      exact (Rle_rewrite_l (Rplus_0_r q) (Rplus_le_compat _ _ _ _ (Rle_refl q) hv)). }
    assert (e : 2 * (E / 4) + 2 * (E / 4) = E).
    { field_paths. exact (Rlt_Req_neq' _ p4). }
    refine (Rle_trans _ _ _ hS (Rle_rewrite_r e _)).
    pose proof (Rlt_le_incl _ _ Rlt_0_2) as p2.
    exact (Rplus_le_compat _ _ _ _ (Rmult_le_compat_l _ _ _ p2 (Rle_trans _ _ _ hA hp'))
             (Rmult_le_compat_l _ _ _ p2 (Rle_trans _ _ _ hB hq'))).
  Qed.

  Lemma remainder_compose {n m k : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (g : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
    (L : fvec (R := R) n -> fvec (R := R) m) (M : fvec (R := R) m -> fvec (R := R) k)
    `{!IsModuleHom (R := R) M} (h : fvec n)
    : remainder (fun y => g (f y)) x (fun v => M (L v)) h
      = remainder g (f x) M (f (x + h) - f x) + M (remainder f x L h).
  Proof.
    unfold remainder.
    assert (e : f x + (f (x + h) - f x) = f (x + h)).
    { apply path_forall; intro i.
      change (f x i + (f (x + h) i - f x i) = f (x + h) i :> R). ring_paths. }
    rewrite e, (modulehom_plus M (f (x + h) - f x) (- L h)), (modulehom_neg M (L h)).
    apply path_forall; intro i.
    change (g (f (x + h)) i - g (f x) i - M (L h) i
            = g (f (x + h)) i - g (f x) i - M (f (x + h) - f x) i
              + (M (f (x + h) - f x) i + - M (L h) i) :> R).
    ring_paths.
  Qed.

  Theorem deriv_compose {n m k : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (g : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
    (L : fvec (R := R) n -> fvec (R := R) m) (M : fvec (R := R) m -> fvec (R := R) k)
    (hf : HasDerivativeAt f x L) (hg : HasDerivativeAt g (f x) M)
    : HasDerivativeAt (fun y => g (f y)) x (fun v => M (L v)).
  Proof.
    pose proof (deriv_increment f x L hf) as inc.
    destruct hf as [lf sf], hg as [lg sg]. refine (_, _).
    intros eps pe.
    set (KM := matrix_bound (matrix_of_hom M)).
    pose proof (matrix_bound_nonneg (matrix_of_hom M)) as pKM. change (0 ≤ KM) in pKM.
    refine (Trunc_rec _ inc). intros [d1 [C [[pd1 pC] h1]]].
    assert (pC1 : 0 < C + 1) by linarith.
    assert (pKM1 : 0 < KM + 1) by linarith.
    pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p22.
    assert (p4 : 0 < 4).
    { assert (e4 : 2 * 2 = 4) by ring_paths. rewrite <- e4. exact p22. }
    pose proof (Rdiv_pos _ _ pe (Rmult_lt_0_compat _ _ p4 pC1)) as pe1.
    pose proof (Rdiv_pos _ _ pe (Rmult_lt_0_compat _ _ p4 pKM1)) as pe2.
    set (e1 := eps / (4 * (C + 1))) in *. set (e2 := eps / (4 * (KM + 1))) in *.
    refine (Trunc_rec _ (sg e1 pe1)). intros [d2 [pd2 h2]].
    refine (Trunc_rec _ (sf e2 pe2)). intros [d3 [pd3 h3]].
    pose proof (Rdiv_pos _ _ pd2 pC1) as pd2'.
    apply tr. exists (Rmin d1 (Rmin (d2 / (C + 1)) d3)).
    refine (Rmin_pos _ _ pd1 (Rmin_pos _ _ pd2' pd3), fun h hh => _).
    pose proof (Rlt_le_trans _ _ _ hh (Rmin_l _ _)) as hh1.
    pose proof (Rlt_le_trans _ _ _ (Rlt_le_trans _ _ _ hh (Rmin_r _ _)) (Rmin_l _ _)) as hh2.
    pose proof (Rlt_le_trans _ _ _ (Rlt_le_trans _ _ _ hh (Rmin_r _ _)) (Rmin_r _ _)) as hh3.
    rewrite (remainder_compose f g x L M h).
    set (kk := f (x + h) - f x).
    pose proof (h1 h hh1) as b1. change (dot kk kk ≤ C * dot h h) in b1.
    pose proof (dot_self_nonneg h) as b0.
    assert (kd : dot kk kk < d2).
    { pose proof (Rmult_lt_compat_l _ _ _ pC1 hh2) as q.
      assert (q1 : (C + 1) * (d2 / (C + 1)) = d2).
      { field_paths. exact (Rlt_Req_neq' _ pC1). }
      assert (q2 : (C + 1) * dot h h = C * dot h h + dot h h) by ring_paths.
      rewrite q1, q2 in q. linarith. }
    pose proof (Rle_trans _ _ _ (h2 kk kd) (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe1) b1))
      as b2.
    pose proof (Rle_trans _ _ _ (linear_bound M (remainder f x L h))
                  (Rmult_le_compat_l _ _ _ pKM (h3 h hh3))) as b3.
    assert (k1 : e1 * (C * dot h h) + e1 * dot h h ≤ eps * dot h h / 4).
    { right. unfold e1. field_paths.
      split; [exact (Rlt_Req_neq' _ p22) | exact (Rlt_Req_neq' _ pC1)]. }
    assert (k2 : KM * (e2 * dot h h) + e2 * dot h h ≤ eps * dot h h / 4).
    { right. unfold e2. field_paths.
      split; [exact (Rlt_Req_neq' _ p22) | exact (Rlt_Req_neq' _ pKM1)]. }
    exact (quarter_bound _ _ _ _ _ _ _ _
             (dot_plus_le (remainder g (f x) M kk) (M (remainder f x L h))) b2 b3
             (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe1) b0)
             (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe2) b0) k1 k2).
  Qed.

End ChainRule.
