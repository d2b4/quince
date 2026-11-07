(** Agreement of the Fréchet derivative with section 5's derivative on
    [Rⁿ]. Under the Euclidean norm [inner_norm dot], every linear map on
    [fvec n] is bounded ([isboundedlinear_hom], from Analysis/VectorBounds),
    and a remainder small against the norm is small against the squared
    norm and conversely. So [HasFDerivAt (inner_norm dot) (inner_norm dot)]
    is [HasDerivativeAt] ([fderiv_iff_deriv]): given [ε], the squared form
    asks the plain form for [√ε], and the plain form asks the squared form
    for [ε²]. The composite of two maps of section 5 then has the Fréchet
    derivative [fderiv_compose] gives ([fderiv_compose_rn]).

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), section 2.1, p. 4, for the definition it
    agrees with.

    Contents:
    1. Comparing squares
    2. Linear maps on Rⁿ are bounded
    3. The two derivatives agree

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom FreeModule MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt VectorBounds FrechetDerivative.
From Quince.Topology Require Import InnerNorm.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv FDerivChain.

Local Open Scope hierarchy_scope.

(** * 1. Comparing squares *)

Lemma le_of_sqr_le (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b.
Proof.
  pose proof (abs_le_sqrt a (b * b) h) as q.
  rewrite (Rabs_pos_eq a ha), (sqrt_square b hb) in q. exact q.
Qed.

Lemma sqr_le_compat (a b : R) (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b.
Proof.
  assert (hb : 0 ≤ b) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ ha h) as p.
  pose proof (Rmult_le_compat_l _ _ _ hb h) as q.
  assert (e : b * a = a * b) by ring_paths.
  rewrite e in q. linarith.
Qed.

Lemma sqr_lt_compat (a b : R) (ha : 0 ≤ a) (h : a < b) : a * a < b * b.
Proof.
  assert (pb : 0 < b) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ ha (Rlt_le_incl _ _ h)) as p.
  pose proof (Rmult_lt_compat_l _ _ _ pb h) as q.
  assert (e : b * a = a * b) by ring_paths.
  rewrite e in q. linarith.
Qed.

Section Agreement.

  Context `{Funext}.

  #[local] Existing Instance isinnerproduct_dot.

  Global Instance isnormed_dot {n : nat} : IsNormed (fvec (R := R) n) (inner_norm dot)
    := isnormed_inner dot.

  Lemma dot_norm_square {n : nat} (v : fvec (R := R) n)
    : inner_norm dot v * inner_norm dot v = dot v v.
  Proof.
    exact (inner_norm_square dot v).
  Qed.

  (** * 2. Linear maps on Rⁿ are bounded *)

  Lemma isboundedlinear_hom {n m : nat} (L : fvec (R := R) n -> fvec (R := R) m)
    `{!IsModuleHom (R := R) L}
    : IsBoundedLinear (K := R) (inner_norm dot) (inner_norm dot) L.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _ _ _).
    pose proof (matrix_bound_nonneg (matrix_of_hom L)) as pK.
    set (K := matrix_bound (matrix_of_hom L)) in *.
    refine (tr (sqrt K; (sqrt_pos K, fun v => _))).
    pose proof (sqrt_pos K) as ps.
    pose proof (inner_norm_nonneg dot v) as nv.
    apply le_of_sqr_le.
    - exact (inner_norm_nonneg dot _).
    - exact (Rmult_le_pos _ _ ps nv).
    - assert (e : sqrt K * inner_norm dot v * (sqrt K * inner_norm dot v)
                  = (sqrt K * sqrt K) * (inner_norm dot v * inner_norm dot v)) by ring_paths.
      rewrite e, (sqrt_sqrt K pK), !dot_norm_square.
      exact (linear_bound L v).
  Qed.

  (** * 3. The two derivatives agree *)

  Theorem fderiv_iff_deriv {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m)
    : iff (HasFDerivAt (inner_norm dot) (inner_norm dot) f x L) (HasDerivativeAt f x L).
  Proof.
    split.
    - intros [bl s]. refine (bounded_hom, fun eps pe => _).
      refine (Trunc_functor (-1) _ (s (sqrt eps) (sqrt_lt_pos eps pe))). intros [d [pd h1]].
      refine (d * d; (Rmult_lt_0_compat _ _ pd pd, fun h hh => _)).
      assert (nh : inner_norm dot h < d).
      { rewrite <- (dot_norm_square h) in hh.
        pose proof (abs_lt_of_sqr_lt _ _ pd hh) as q.
        rewrite (Rabs_pos_eq _ (inner_norm_nonneg dot h)) in q. exact q. }
      pose proof (sqr_le_compat _ _ (inner_norm_nonneg dot _) (h1 h nh)) as b.
      change (inner_norm dot (remainder f x L h) * inner_norm dot (remainder f x L h)
              ≤ sqrt eps * inner_norm dot h * (sqrt eps * inner_norm dot h)) in b.
      assert (e : sqrt eps * inner_norm dot h * (sqrt eps * inner_norm dot h)
                  = (sqrt eps * sqrt eps) * (inner_norm dot h * inner_norm dot h)) by ring_paths.
      rewrite e, (sqrt_sqrt eps (Rlt_le_incl _ _ pe)), !dot_norm_square in b.
      exact b.
    - intros [hom s]. refine (isboundedlinear_hom L, fun eps pe => _).
      refine (Trunc_functor (-1) _ (s (eps * eps) (Rmult_lt_0_compat _ _ pe pe))).
      intros [d [pd h1]].
      refine (sqrt d; (sqrt_lt_pos d pd, fun h hh => _)).
      pose proof (sqr_lt_compat _ _ (inner_norm_nonneg dot h) hh) as q.
      rewrite (sqrt_sqrt d (Rlt_le_incl _ _ pd)), dot_norm_square in q.
      pose proof (h1 h q) as b.
      change (inner_norm dot (remainder f x L h) ≤ eps * inner_norm dot h).
      apply le_of_sqr_le.
      + exact (inner_norm_nonneg dot _).
      + exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (inner_norm_nonneg dot h)).
      + assert (e : eps * inner_norm dot h * (eps * inner_norm dot h)
                    = (eps * eps) * (inner_norm dot h * inner_norm dot h)) by ring_paths.
        rewrite e, !dot_norm_square. exact b.
  Qed.

  Theorem fderiv_compose_rn {n m k : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (g : fvec (R := R) m -> fvec (R := R) k) (x : fvec n)
    (L : fvec n -> fvec m) (M : fvec m -> fvec k)
    (hf : HasDerivativeAt f x L) (hg : HasDerivativeAt g (f x) M)
    : HasFDerivAt (inner_norm dot) (inner_norm dot) (fun y => g (f y)) x (fun v => M (L v)).
  Proof.
    exact (fderiv_compose _ _ _ f g x L M (snd (fderiv_iff_deriv f x L) hf)
             (snd (fderiv_iff_deriv g (f x) M) hg)).
  Qed.

End Agreement.
