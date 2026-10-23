(** The second difference of a map [Rⁿ → R] in a coordinate plane.
    Write [x + s eᵢ + t eⱼ] for a point of the plane through [x] along
    [eᵢ] and [eⱼ], and
    [Δ = f (x + s eᵢ + t eⱼ) - f (x + s eᵢ) - f (x + t eⱼ) + f x].
    Restricted to coordinate lines in the plane, partials of [f] are
    one-variable derivatives. If the partial [D y i] of [f] exists on
    the rectangle [|a| ≤ |s|], [|b| ≤ |t|], and its partial in the
    [j]-th coordinate exists there and stays within [η] of [c], then
    [|Δ - s t c| ≤ η |s| |t|]: Analysis/PartialIncrement's
    one-variable increment, first along [eⱼ] inside a difference of
    first partials, then along [eᵢ]. Analysis/SecondPartials uses the
    bound twice, with [i] and [j] in both orders, for the symmetry of
    the Hessian.

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (problem 2-24),
    for the argument.

    Contents:
    1. Derivatives along coordinate lines
    2. The second difference

    Layer: Analysis.
    Dependencies: PartialIncrement, DirectionalDerivative, Derivatives;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs; Algebra Module,
    FreeModule, Matrix;
    Hierarchy Operations, Notations; HoTT Basics, Types,
    ExcludedMiddle, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Algebra Require Import Module FreeModule Matrix.
From Quince.Analysis Require Import Derivatives DirectionalDerivative PartialIncrement.

Local Open Scope hierarchy_scope.

(** * 1. Derivatives along coordinate lines *)

(** The point [x + s eᵢ + t eⱼ]. *)
Definition plane_point {n : nat} (x : fvec (R := R) n) (i j : Fin n) (s t : R) : fvec n
  := x + scalar s (fbasis n i) + scalar t (fbasis n j).

Example plane_point_at {n : nat} (x : fvec (R := R) n) (i j : Fin n) (s t : R) (k : Fin n)
  : plane_point x i j s t k = x k + s * kronecker n k i + t * kronecker n k j
  := idpath.

Section SecondDifference.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  Lemma deriv_plane_s {n : nat} (F : fvec (R := R) n -> R) (x : fvec n) (i j : Fin n)
    (s t l : R) (h : rpartial F (plane_point x i j s t) i l)
    : derivable_pt_lim (fun a => F (plane_point x i j a t)) s l.
  Proof.
    unfold rpartial in h. apply derivable_unshift.
    refine (derivable_pt_lim_ext _ _ 0 l (fun a => ap F _) h).
    apply path_forall; intro k.
    change (x k + s * kronecker n k i + t * kronecker n k j + a * kronecker n k i
            = x k + (s + a) * kronecker n k i + t * kronecker n k j).
    ring_paths.
  Qed.

  Lemma deriv_plane_t {n : nat} (F : fvec (R := R) n -> R) (x : fvec n) (i j : Fin n)
    (s t l : R) (h : rpartial F (plane_point x i j s t) j l)
    : derivable_pt_lim (fun b => F (plane_point x i j s b)) t l.
  Proof.
    unfold rpartial in h. apply derivable_unshift.
    refine (derivable_pt_lim_ext _ _ 0 l (fun b => ap F _) h).
    apply path_forall; intro k.
    change (x k + s * kronecker n k i + t * kronecker n k j + b * kronecker n k j
            = x k + s * kronecker n k i + (t + b) * kronecker n k j).
    ring_paths.
  Qed.

  Lemma plane_point_swap {n : nat} (x : fvec (R := R) n) (i j : Fin n) (s t : R)
    : plane_point x j i t s = plane_point x i j s t.
  Proof.
    apply path_forall; intro k.
    change (x k + t * kronecker n k j + s * kronecker n k i
            = x k + s * kronecker n k i + t * kronecker n k j).
    ring_paths.
  Qed.

  (** * 2. The second difference *)

  Definition second_difference {n : nat} (f : fvec (R := R) n -> R) (x : fvec n) (i j : Fin n)
    (s t : R) : R
    := f (plane_point x i j s t) - f (plane_point x i j s 0)
       - f (plane_point x i j 0 t) + f (plane_point x i j 0 0).

  Example second_difference_at {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (i j : Fin n) (s t : R)
    : second_difference f x i j s t
      = f (plane_point x i j s t) - f (plane_point x i j s 0)
        - f (plane_point x i j 0 t) + f (plane_point x i j 0 0)
    := idpath.

  Lemma second_difference_swap {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (i j : Fin n) (s t : R)
    : second_difference f x j i t s = second_difference f x i j s t.
  Proof.
    unfold second_difference.
    rewrite (plane_point_swap x i j s t), (plane_point_swap x i j 0 t),
      (plane_point_swap x i j s 0), (plane_point_swap x i j 0 0).
    ring_paths.
  Qed.

  Theorem second_difference_bound {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (i j : Fin n) (s t c eta : R)
    (hD : forall a b, Rabs a ≤ Rabs s -> Rabs b ≤ Rabs t
          -> rpartial f (plane_point x i j a b) i (D (plane_point x i j a b) i))
    (hH : forall a b, Rabs a ≤ Rabs s -> Rabs b ≤ Rabs t
          -> rpartial (fun y => D y i) (plane_point x i j a b) j (H (plane_point x i j a b) i j))
    (hb : forall a b, Rabs a ≤ Rabs s -> Rabs b ≤ Rabs t
          -> Rabs (H (plane_point x i j a b) i j - c) ≤ eta)
    : Rabs (second_difference f x i j s t - s * (t * c)) ≤ eta * Rabs t * Rabs s.
  Proof.
    assert (z : forall u, Rabs 0 ≤ Rabs u).
    { intro u. rewrite (Rabs_pos_eq 0 (Rle_refl 0)). exact (Rabs_pos u). }
    (* along [eⱼ]: the difference of first partials is near [t c] *)
    assert (inner : forall a, Rabs a ≤ Rabs s
              -> Rabs (D (plane_point x i j a t) i - D (plane_point x i j a 0) i - t * c)
                 ≤ eta * Rabs t).
    { intros a ha.
      exact (segment_increment (fun b => D (plane_point x i j a b) i) t c eta
               (fun b hb' => (H (plane_point x i j a b) i j;
                              (deriv_plane_t _ x i j a b _ (hH a b ha hb'), hb a b ha hb')))). }
    (* along [eᵢ] *)
    pose proof (segment_increment
                  (fun a => f (plane_point x i j a t) - f (plane_point x i j a 0)) s (t * c)
                  (eta * Rabs t)
                  (fun a ha => (D (plane_point x i j a t) i - D (plane_point x i j a 0) i;
                                (derivable_pt_lim_minus _ _ _ _ _
                                   (deriv_plane_s _ x i j a t _ (hD a t ha (Rle_refl _)))
                                   (deriv_plane_s _ x i j a 0 _ (hD a 0 ha (z t))),
                                 inner a ha)))) as b.
    refine (Rle_rewrite_l (ap Rabs _) b). unfold second_difference. ring_paths.
  Qed.

End SecondDifference.
