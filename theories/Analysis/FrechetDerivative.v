(** The derivative of a map [Rⁿ → Rᵐ] as a linear map. Vectors are
    section 9's [fvec n] over the axiomatic reals. A linear map [L] is
    the derivative of [f] at [x] when the remainder
    [r h = f (x + h) - f x - L h] is small against [h]: for every
    positive [ε], merely some positive [d] has [|r h|² ≤ ε |h|²]
    whenever [|h|² < d]. The norms are squared, [|v|² = dot v v], so
    that no square root is needed; since [ε] is arbitrary this is the
    usual condition [|r h| ≤ ε' |h|]. Constant maps have derivative
    zero, a linear map is its own derivative, and derivatives add and
    scale. A map with a derivative at [x] is continuous there, by
    Analysis/VectorBounds' bound [|L h|² ≤ K |h|²]. A set is open when
    each of its points is the centre of a ball [|k|² < r] inside it.
    Example: the whole space is open.

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (the
    derivative as a linear transformation, theorem 2-3), for the
    statements; Mathlib's [HasFDerivAt] for the shape.

    Contents:
    1. Remainders and the derivative
    2. Constants and linear maps
    3. Sums and scalars
    4. Continuity
    5. Open sets

    Layer: Analysis.
    Dependencies: VectorBounds; Reals Axioms, Derived, Ring, Order,
    Inequalities, MinMax; Algebra Module, ModuleHom, FreeModule, Matrix,
    MatrixRing; LinearAlgebra DotProduct, EuclideanNorm; Hierarchy
    Operations, Notations, Orders, OrderedSquares, FinSets; Numbers
    Linarith; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import VectorBounds.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Remainders and the derivative *)

Definition remainder {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m) (h : fvec n) : fvec m
  := f (x + h) - f x - L h.

Definition small_remainder {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m) : Type
  := forall eps : R, 0 < eps
     -> merely {d : R & prod (0 < d)
          (forall h, dot h h < d -> dot (remainder f x L h) (remainder f x L h) ≤ eps * dot h h)}.

Definition HasDerivativeAt {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m) : Type
  := prod (IsModuleHom (R := R) L) (small_remainder f x L).

Example remainder_at {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x h : fvec n)
  (L : fvec n -> fvec m) (i : Fin m)
  : remainder f x L h i = f (x + h) i - f x i - L h i
  := idpath.

Example small_remainder_at {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m)
  : small_remainder f x L
    = forall eps : R, 0 < eps
      -> merely {d : R & prod (0 < d)
           (forall h, dot h h < d
              -> dot (remainder f x L h) (remainder f x L h) ≤ eps * dot h h)}
  := idpath.

Example hasderivativeat_at {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
  (L : fvec n -> fvec m)
  : HasDerivativeAt f x L = prod (IsModuleHom (R := R) L) (small_remainder f x L)
  := idpath.

Section Derivative.

  Context `{Funext}.

  (** A remainder that vanishes is small. *)
  Lemma small_of_vanishing {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (z : forall h, remainder f x L h = 0)
    : small_remainder f x L.
  Proof.
    intros eps pe. apply tr. exists 1. refine (Rlt_0_1, fun h _ => _).
    rewrite (z h), dot_zero_l.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (dot_self_nonneg h)).
  Qed.

  (** * 2. Constants and linear maps *)

  Global Instance ismodulehom_zero_map {n m : nat}
    : IsModuleHom (R := R) (fun _ : fvec (R := R) n => (0 : fvec (R := R) m)).
  Proof.
    constructor.
    - intros u v. apply path_forall; intro i. change (0 = 0 + 0 :> R). ring_paths.
    - intros r v. apply path_forall; intro i. change (0 = r * 0 :> R). ring_paths.
  Qed.

  Theorem deriv_const {n m : nat} (c : fvec (R := R) m) (x : fvec (R := R) n)
    : HasDerivativeAt (fun _ => c) x (fun _ => 0).
  Proof.
    refine (_, small_of_vanishing _ _ _ (fun h => _)).
    apply path_forall; intro i. change (c i - c i - 0 = 0 :> R). ring_paths.
  Qed.

  Theorem deriv_linear {n m : nat} (L : fvec (R := R) n -> fvec (R := R) m)
    `{!IsModuleHom (R := R) L} (x : fvec n)
    : HasDerivativeAt L x L.
  Proof.
    refine (_, small_of_vanishing _ _ _ (fun h => _)).
    unfold remainder. rewrite (modulehom_plus L).
    apply path_forall; intro i. change (L x i + L h i - L x i - L h i = 0 :> R). ring_paths.
  Qed.

  (** * 3. Sums and scalars *)

  Global Instance ismodulehom_plus_map {n m : nat} (L L' : fvec (R := R) n -> fvec (R := R) m)
    `{!IsModuleHom (R := R) L} `{!IsModuleHom (R := R) L'}
    : IsModuleHom (R := R) (fun v => L v + L' v).
  Proof.
    constructor.
    - intros u v. rewrite (modulehom_plus L), (modulehom_plus L').
      apply path_forall; intro i.
      change (L u i + L v i + (L' u i + L' v i) = L u i + L' u i + (L v i + L' v i) :> R).
      ring_paths.
    - intros r v. rewrite (modulehom_scalar L), (modulehom_scalar L').
      apply path_forall; intro i.
      change (r * L v i + r * L' v i = r * (L v i + L' v i) :> R). ring_paths.
  Defined. (* data: an instance whose fields are computed with *)

  Global Instance ismodulehom_scalar_map {n m : nat} (c : R)
    (L : fvec (R := R) n -> fvec (R := R) m) `{!IsModuleHom (R := R) L}
    : IsModuleHom (R := R) (fun v => scalar c (L v)).
  Proof.
    constructor.
    - intros u v. rewrite (modulehom_plus L).
      apply path_forall; intro i.
      change (c * (L u i + L v i) = c * L u i + c * L v i :> R). ring_paths.
    - intros r v. rewrite (modulehom_scalar L).
      apply path_forall; intro i.
      change (c * (r * L v i) = r * (c * L v i) :> R). ring_paths.
  Defined. (* data: an instance whose fields are computed with *)

  Theorem deriv_plus {n m : nat} (f g : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L L' : fvec n -> fvec m) (hf : HasDerivativeAt f x L) (hg : HasDerivativeAt g x L')
    : HasDerivativeAt (fun y => f y + g y) x (fun v => L v + L' v).
  Proof.
    destruct hf as [lf sf], hg as [lg sg]. refine (_, _).
    intros eps pe.
    assert (pe4 : 0 < eps / 4) by linarith.
    refine (Trunc_rec _ (sf _ pe4)). intros [d1 [pd1 h1]].
    refine (Trunc_rec _ (sg _ pe4)). intros [d2 [pd2 h2]].
    apply tr. exists (Rmin d1 d2). refine (Rmin_pos _ _ pd1 pd2, fun h hh => _).
    assert (e : remainder (fun y => f y + g y) x (fun v => L v + L' v) h
                = remainder f x L h + remainder g x L' h).
    { apply path_forall; intro i.
      change (f (x + h) i + g (x + h) i - (f x i + g x i) - (L h i + L' h i)
              = f (x + h) i - f x i - L h i + (g (x + h) i - g x i - L' h i) :> R).
      ring_paths. }
    rewrite e.
    pose proof (dot_plus_le (remainder f x L h) (remainder g x L' h)) as hp.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as b1.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b2.
    assert (q : eps / 4 * dot h h = eps * dot h h / 4) by ring_paths.
    rewrite q in b1, b2. linarith.
  Qed.

  Theorem deriv_scal {n m : nat} (c : R) (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L)
    : HasDerivativeAt (fun y => scalar c (f y)) x (fun v => scalar c (L v)).
  Proof.
    destruct hf as [lf sf]. refine (_, _).
    intros eps pe.
    pose proof (Rle_0_sqr c) as pc.
    assert (pk : 0 < c * c + 1) by linarith.
    pose proof (Rdiv_pos _ _ pe pk) as pe'.
    refine (Trunc_functor (-1) _ (sf _ pe')). intros [d [pd h1]].
    exists d. refine (pd, fun h hh => _).
    assert (e : remainder (fun y => scalar c (f y)) x (fun v => scalar c (L v)) h
                = scalar c (remainder f x L h)).
    { apply path_forall; intro i.
      change (c * f (x + h) i - c * f x i - c * L h i
              = c * (f (x + h) i - f x i - L h i) :> R).
      ring_paths. }
    rewrite e, dot_scalar_l, dot_scalar_r.
    pose proof (Rmult_le_compat_l _ _ _ pc (h1 h hh)) as b.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe') (dot_self_nonneg h)) as b0.
    set (r := remainder f x L h) in *. set (q := eps / (c * c + 1)) in *.
    assert (k : c * c * (q * dot h h) + q * dot h h = eps * dot h h).
    { unfold q. field_paths. exact (Rlt_Req_neq' _ pk). }
    refine (Rle_rewrite_l _ (_ : c * c * dot r r ≤ eps * dot h h)); [ring_paths |].
    rewrite <- k. linarith.
  Qed.

  (** * 4. Continuity *)

  Definition continuous_at_vec {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) : Type
    := forall eps : R, 0 < eps
       -> merely {d : R & prod (0 < d)
            (forall h, dot h h < d -> dot (f (x + h) - f x) (f (x + h) - f x) < eps)}.

  Theorem deriv_continuous {n m : nat} (f : fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (L : fvec n -> fvec m) (hf : HasDerivativeAt f x L)
    : continuous_at_vec f x.
  Proof.
    destruct hf as [lf sf]. intros eps pe.
    set (K := matrix_bound (matrix_of_hom L)).
    pose proof (matrix_bound_nonneg (matrix_of_hom L)) as pK. change (0 ≤ K) in pK.
    assert (pk : 0 < 2 * K + 3) by linarith.
    pose proof (Rdiv_pos _ _ pe pk) as pq.
    refine (Trunc_functor (-1) _ (sf 1 Rlt_0_1)). intros [d [pd h1]].
    exists (Rmin d (eps / (2 * K + 3))). refine (Rmin_pos _ _ pd pq, fun h hh => _).
    assert (e : f (x + h) - f x = remainder f x L h + L h).
    { apply path_forall; intro i.
      change (f (x + h) i - f x i = f (x + h) i - f x i - L h i + L h i :> R). ring_paths. }
    rewrite e.
    pose proof (dot_plus_le (remainder f x L h) (L h)) as hp.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as b1.
    pose proof (linear_bound L h) as b2. change (dot (L h) (L h) ≤ K * dot h h) in b2.
    pose proof (dot_self_nonneg h) as b0.
    pose proof (Rmult_lt_compat_l _ _ _ pk (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b3.
    assert (k : (2 * K + 3) * (eps / (2 * K + 3)) = eps).
    { field_paths. exact (Rlt_Req_neq' _ pk). }
    assert (k' : (2 * K + 3) * dot h h = 2 * (K * dot h h) + 3 * dot h h) by ring_paths.
    rewrite k, k' in b3. rewrite Rmult_1_l in b1. linarith.
  Qed.

End Derivative.

(** * 5. Open sets *)

(** [U] is open when each of its points is the centre of a ball
    [dot k k < r] inside [U], with the squared radius used throughout
    [Analysis/]. Topology/EuclideanCompact proves these the open sets of
    the Euclidean metric. *)
Definition IsOpenVec {n : nat} (U : fvec (R := R) n -> HProp) : Type
  := forall y, U y -> merely {r : R & prod (0 < r) (forall k, dot k k < r -> U (y + k))}.

Example isopenvec_at {n : nat} (U : fvec (R := R) n -> HProp)
  : IsOpenVec U
    = forall y, U y -> merely {r : R & prod (0 < r) (forall k, dot k k < r -> U (y + k))}
  := idpath.

(** The whole space is open. *)
Lemma isopenvec_full {n : nat} : IsOpenVec (n := n) (fun _ => Build_HProp Unit).
Proof. intros y _. apply tr. exists 1. exact (Rlt_0_1, fun _ _ => tt). Qed.
