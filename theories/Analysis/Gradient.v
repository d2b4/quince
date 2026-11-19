(** The gradient of a map [Rⁿ → R]. A real-valued map [f] is read as
    the map [y ↦ (f y)] into [fvec 1], and [f] has the gradient [g] at
    [x] when the linear map [v ↦ dot g v] is its derivative there
    (Analysis/FrechetDerivative). Then the components of [g] are the
    partial derivatives of [f] (Analysis/DirectionalDerivative), so the
    gradient is unique. Constants have gradient [0], [dot a] has [a],
    [y ↦ dot y y] has [2 y], and gradients add and scale. A one-variable
    derivative [φ'(a) = l] (section 5's [derivable_pt_lim]) is the
    derivative [v ↦ l v] on [fvec 1], so by Analysis/VecChainRule the
    gradient of [φ ∘ f] at [x] is [φ'(f x) ∇f(x)].

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (theorems 2-2
    and 2-7), for the statements; Mathlib's [HasGradientAt] for the
    shape.

    Contents:
    1. Real-valued maps and the gradient
    2. The gradient is the vector of partials
    3. Constants, dot products and the squared norm
    4. Sums and scalars
    5. One-variable derivatives and the gradient of [φ ∘ f]

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders
  OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sequences Derivatives VectorBounds FrechetDerivative
  DirectionalDerivative VecChainRule.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Real-valued maps and the gradient *)

(** A real-valued map as a map into [fvec 1]. *)
Definition as_vec1 {n : nat} (f : fvec (R := R) n -> R) : fvec (R := R) n -> fvec (R := R) 1
  := fun y _ => f y.

(** The linear map [v ↦ dot g v], into [fvec 1]. *)
Definition grad_map {n : nat} (g : fvec (R := R) n) : fvec (R := R) n -> fvec (R := R) 1
  := fun v _ => dot g v.

Definition HasGradientAt {n : nat} (f : fvec (R := R) n -> R) (x g : fvec (R := R) n) : Type
  := HasDerivativeAt (as_vec1 f) x (grad_map g).

Example as_vec1_at {n : nat} (f : fvec (R := R) n -> R) (y : fvec n)
  : as_vec1 f y fin_last = f y
  := idpath.

Example grad_map_at {n : nat} (g v : fvec (R := R) n)
  : grad_map g v fin_last = dot g v
  := idpath.

Example hasgradientat_at {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
  : HasGradientAt f x g = HasDerivativeAt (as_vec1 f) x (grad_map g)
  := idpath.

(** On [fvec 1] the dot product is the product of the coordinates. *)
Lemma dot_vec1 `{ua : Univalence} (u v : fvec (R := R) 1) : dot u v = u fin_last * v fin_last.
Proof. change (0 + u fin_last * v fin_last = u fin_last * v fin_last). cring_paths. Qed.

Section Gradient.

  Context `{Funext}.

  Lemma path_vec1 (u v : fvec (R := R) 1) (e : u fin_last = v fin_last) : u = v.
  Proof.
    apply path_forall; intros [[] | []]. exact e.
  Qed.

  Global Instance ismodulehom_grad_map `{ua : Univalence} {n : nat} (g : fvec (R := R) n)
    : IsModuleHom (R := R) (grad_map g).
  Proof.
    constructor.
    - intros u v. apply path_forall; intro i. exact (dot_plus_r g u v).
    - intros r v. apply path_forall; intro i. exact (dot_scalar_r r g v).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 2. The gradient is the vector of partials *)

  Theorem grad_partial `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (f : fvec (R := R) n -> R) (x g : fvec n)
    (hf : HasGradientAt f x g) (j : Fin n)
    : partial (as_vec1 f) x j fin_last (g j).
  Proof.
    refine (transport (partial (as_vec1 f) x j fin_last) _
              (deriv_partial _ x _ hf j fin_last)).
    exact (dot_fbasis_r g j).
  Qed.

  Corollary grad_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (f : fvec (R := R) n -> R) (x g g' : fvec n)
    (hg : HasGradientAt f x g) (hg' : HasGradientAt f x g')
    : g = g'.
  Proof.
    apply path_forall; intro j.
    exact (uniqueness_limite _ 0 _ _ (grad_partial f x g hg j) (grad_partial f x g' hg' j)).
  Qed.

  (** * 3. Constants, dot products and the squared norm *)

  Theorem grad_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : R) (x : fvec (R := R) n)
    : HasGradientAt (fun _ => c) x 0.
  Proof.
    refine (_, small_of_vanishing _ _ _ (fun h => _)).
    apply path_vec1. change (c - c - dot 0 h = 0). rewrite dot_zero_l. cring_paths.
  Qed.

  Theorem grad_dot `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (a x : fvec (R := R) n)
    : HasGradientAt (dot a) x a.
  Proof.
    refine (_, small_of_vanishing _ _ _ (fun h => _)).
    apply path_vec1. change (dot a (x + h) - dot a x - dot a h = 0).
    rewrite dot_plus_r. cring_paths.
  Qed.

  Theorem grad_sq `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (x : fvec (R := R) n)
    : HasGradientAt (fun y => dot y y) x (scalar 2 x).
  Proof.
    refine (_, _). intros eps pe. apply tr. exists eps. refine (pe, fun h hh => _).
    assert (e : remainder (as_vec1 (fun y => dot y y)) x (grad_map (scalar 2 x)) h
                = fun _ => dot h h).
    { apply path_vec1.
      change (dot (x + h) (x + h) - dot x x - dot (scalar 2 x) h = dot h h).
      rewrite dot_plus_l, dot_plus_r, dot_plus_r, dot_scalar_l, (dot_comm h x). cring_paths. }
    rewrite e, dot_vec1.
    exact (Rmult_le_compat_r _ _ _ (dot_self_nonneg h) (Rlt_le_incl _ _ hh)).
  Qed.

  (** * 4. Sums and scalars *)

  Theorem grad_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (f f' : fvec (R := R) n -> R) (x g g' : fvec n)
    (hf : HasGradientAt f x g) (hf' : HasGradientAt f' x g')
    : HasGradientAt (fun y => f y + f' y) x (g + g').
  Proof.
    pose proof (deriv_plus _ _ x _ _ hf hf') as d.
    assert (e : (fun v => grad_map g v + grad_map g' v) = grad_map (g + g')).
    { apply path_forall; intro v. apply path_vec1.
      change (dot g v + dot g' v = dot (g + g') v). exact (dot_plus_l g g' v)^. }
    rewrite e in d. exact d.
  Qed.

  Theorem grad_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c : R) (f : fvec (R := R) n -> R) (x g : fvec n)
    (hf : HasGradientAt f x g)
    : HasGradientAt (fun y => c * f y) x (scalar c g).
  Proof.
    pose proof (deriv_scal c _ x _ hf) as d.
    assert (e : (fun v => scalar c (grad_map g v)) = grad_map (scalar c g)).
    { apply path_forall; intro v. apply path_vec1.
      change (c * dot g v = dot (scalar c g) v). exact (dot_scalar_l c g v)^. }
    rewrite e in d. exact d.
  Qed.

  (** * 5. One-variable derivatives and the gradient of [φ ∘ f] *)

  (** A one-variable map on the coordinate of [fvec 1]. *)
  Definition lift1 (phi : R -> R) : fvec (R := R) 1 -> fvec (R := R) 1
    := fun v _ => phi (v fin_last).

  Example lift1_at (phi : R -> R) (v : fvec (R := R) 1)
    : lift1 phi v fin_last = phi (v fin_last)
    := idpath.

  Global Instance ismodulehom_scalar_vec `{ua : Univalence} {n : nat} (l : R)
    : IsModuleHom (R := R) (fun v : fvec (R := R) n => scalar l v).
  Proof.
    constructor.
    - intros u v. apply path_forall; intro i.
      change (l * (u i + v i) = l * u i + l * v i). cring_paths.
    - intros r v. apply path_forall; intro i.
      change (l * (r * v i) = r * (l * v i)). cring_paths.
  Qed.

  Theorem deriv_lift1 `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi : R -> R) (a l : R) (hp : derivable_pt_lim phi a l)
    : HasDerivativeAt (lift1 phi) (fun _ => a) (fun v => scalar l v).
  Proof.
    refine (_, _).
    intros eps pe.
    (* the quotient is within [e = min 1 eps] of [l], and [e² ≤ eps] *)
    set (e := Rmin 1 eps).
    pose proof (Rmin_pos _ _ Rlt_0_1 pe) as pe0. change (0 < e) in pe0.
    refine (Trunc_functor (-1) _ (hp e pe0)). intros [d [pd hd]].
    pose proof (Rhalf_pos d pd) as pd2.
    exists (d / 2 * (d / 2)).
    refine (Rmult_lt_0_compat _ _ pd2 pd2, fun h hh => _).
    set (t := h fin_last).
    rewrite dot_vec1 in hh. change (t * t < d / 2 * (d / 2)) in hh.
    rewrite dot_vec1, dot_vec1.
    change ((phi (a + t) - phi a - l * t) * (phi (a + t) - phi a - l * t) ≤ eps * (t * t)).
    assert (key : t <> 0
                  -> (phi (a + t) - phi a - l * t) * (phi (a + t) - phi a - l * t)
                     ≤ eps * (t * t)).
    { intro nt.
      pose proof (abs_le_of_sq_le t (d / 2) (Rlt_le_incl _ _ pd2) (Rlt_le_incl _ _ hh)) as at1.
      assert (dl : d / 2 < d).
      { pose proof (Rplus_lt_compat_l (d / 2) 0 (d / 2) pd2) as q. rewrite Rplus_0_r in q.
        assert (q1 : d / 2 + d / 2 = d) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
        rewrite q1 in q. exact q. }
      assert (at2 : Rdist t 0 < d).
      { rewrite Rdist_0_r. exact (Rle_lt_trans _ _ _ at1 dl). }
      pose proof (hd t nt at2) as hq.
      set (q := (phi (a + t) - phi a) / t) in hq.
      destruct (Rdist_lt_bounds _ _ _ hq) as [lo hi].
      assert (sq : (q - l) * (q - l) ≤ eps).
      { assert (s1 : 0 < (e - (q - l)) * (e + (q - l))).
        { refine (Rmult_lt_0_compat _ _ _ _); linarith. }
        assert (s2 : (e - (q - l)) * (e + (q - l)) = e * e - (q - l) * (q - l)) by cring_paths.
        rewrite s2 in s1.
        pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe0) (Rmin_l 1 eps)) as s3.
        change (e * e ≤ e * 1) in s3. rewrite Rmult_1_r in s3.
        pose proof (Rmin_r 1 eps) as s4. change (e ≤ eps) in s4.
        linarith. }
      assert (eq : (phi (a + t) - phi a - l * t) * (phi (a + t) - phi a - l * t)
                   = (q - l) * (q - l) * (t * t)).
      { unfold q. cfield_paths. exact nt. }
      rewrite eq. exact (Rmult_le_compat_r _ _ _ (Rle_0_sqr t) sq). }
    destruct (R_decidable_paths t 0) as [t0 | nt]; [| exact (key nt)].
    rewrite t0, Rplus_0_r.
    right. cring_paths.
  Qed.

  (** The gradient of [φ ∘ f] is [φ'(f x) ∇f(x)]. *)
  Theorem grad_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (phi : R -> R) (f : fvec (R := R) n -> R) (x g : fvec n)
    (l : R) (hf : HasGradientAt f x g) (hp : derivable_pt_lim phi (f x) l)
    : HasGradientAt (fun y => phi (f y)) x (scalar l g).
  Proof.
    pose proof (deriv_compose (as_vec1 f) (lift1 phi) x _ _ hf (deriv_lift1 phi (f x) l hp))
      as d.
    assert (e : (fun v => scalar l (grad_map g v)) = grad_map (scalar l g)).
    { apply path_forall; intro v. apply path_vec1.
      change (l * dot g v = dot (scalar l g) v). exact (dot_scalar_l l g v)^. }
    rewrite e in d. exact d.
  Qed.

End Gradient.
