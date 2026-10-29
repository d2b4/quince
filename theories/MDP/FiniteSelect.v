(** Finite sums over a finite type, and dot products of coordinate
    vectors. A function of a point [y] of a finite type is the sum of
    its values weighted by the point indicators of [y], and its
    expectation under a mass function the sum of its values weighted by
    the masses. For [LinearAlgebra/DotProduct]'s [dot] at the reals:
    [|u · v| ≤ |u|² + |v|²], the squared norm after a step [w + a G],
    and [|u + v|² ≤ 3 |u|² + 3 |v|²]; [0 ≤ |u|²] is
    [EuclideanNorm.dot_self_nonneg], and [|A v|² ≤ ‖A‖² |v|²] is
    [VectorBounds.matrix_apply_bound].

    Original.

    Contents:
    1. Finite sums over a finite type
    2. Dot products

    Layer: MDP.
    Dependencies: LinearTDMean, PmfSelect, PmfExpectation, Pmf;
    Probability FiniteSpace; LinearAlgebra DotProduct, EuclideanNorm;
    Analysis VectorBounds; Combinatorics ListSum, FiniteSum,
    FiniteSumRing, FiniteTypes; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs; Hierarchy Operations, Notations, Orders,
    FinSets; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum
  FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import VectorBounds.
From Quince.Probability Require Import FiniteSpace.
From Quince.MDP Require Import Pmf PmfExpectation PmfSelect LinearTDMean.

Local Open Scope hierarchy_scope.

(** * 1. Finite sums over a finite type *)

Section FiniteSelect.

  Context `{Funext} {Y : Type} `{Finite Y}.

  Lemma fsum_select (f : Y -> R) (y : Y) : f y = fsum (fun x => f x * point_ind y x).
  Proof.
    symmetry. refine (fsum_single _ y _ @ _).
    - intros x nx. unfold point_ind. destruct (dec (y = x)) as [p | _].
      + destruct (nx p^).
      + ring_paths.
    - unfold point_ind. destruct (dec (y = y)) as [_ | np].
      + ring_paths.
      + destruct (np idpath).
  Qed.

  Lemma pmf_expect_fselect (p : Pmf Y) (f : Y -> R)
    : pmf_expect p f = fsum (fun x => f x * pmf_expect p (fun y => point_ind y x)).
  Proof.
    pose proof (merely_equiv_fin Y) as e. strip_truncations.
    rewrite (fsum_enum _ e). exact (pmf_expect_select e p f).
  Qed.

End FiniteSelect.

(** * 2. Dot products *)

(** [|u · v| ≤ |u|² + |v|²], from [2 |a b| ≤ a² + b²]. *)
Lemma dot_abs_le {n : nat} (u v : Fin n -> R) : Rabs (dot u v) ≤ dot u u + dot v v.
Proof.
  apply Rabs_le.
  - assert (e : - (dot u u + dot v v) = sum_fin n (fun j => - (u j * u j + v j * v j))).
    { unfold dot. rewrite <- sum_fin_plus.
      assert (e2 : forall j, - (u j * u j + v j * v j) = (0 - 1) * (u j * u j + v j * v j))
        by (intro; ring_paths).
      rewrite (sum_fin_ext n _ _ e2), <- sum_fin_mult_l. ring_paths. }
    rewrite e. apply sum_fin_le. intros j. pose proof (Rle_0_sqr (u j + v j)) as h.
    assert (x : (u j + v j) * (u j + v j) = u j * u j + v j * v j + (u j * v j + u j * v j))
      by ring_paths.
    rewrite x in h. pose proof (Rle_0_sqr (u j)). pose proof (Rle_0_sqr (v j)). linarith.
  - unfold dot. rewrite <- sum_fin_plus. apply sum_fin_le. intros j.
    pose proof (Rle_0_sqr (u j - v j)) as h.
    assert (x : (u j - v j) * (u j - v j) = u j * u j + v j * v j - (u j * v j + u j * v j))
      by ring_paths.
    rewrite x in h. pose proof (Rle_0_sqr (u j)). pose proof (Rle_0_sqr (v j)). linarith.
Qed.

(** The squared norm after a step [w + a G]. *)
Lemma dot_step {n : nat} (w G : Fin n -> R) (a : R)
  : dot (fun i => w i + a * G i) (fun i => w i + a * G i)
    = dot w w + (a + a) * dot w G + a * a * dot G G.
Proof.
  unfold dot. rewrite !sum_fin_mult_l, <- !sum_fin_plus. apply sum_fin_ext. intro i. ring_paths.
Qed.

Lemma dot_minus_r {n : nat} (u v w : Fin n -> R)
  : dot u (fun j => v j - w j) = dot u v - dot u w.
Proof. unfold dot. rewrite sum_fin_minus. apply sum_fin_ext. intro j. ring_paths. Qed.

Lemma dot_plus_sq_le `{Funext} {n : nat} (u v : Fin n -> R)
  : dot (fun j => u j + v j) (fun j => u j + v j) ≤ 3 * dot u u + 3 * dot v v.
Proof.
  pose proof (dot_step u v 1) as e.
  assert (e' : (fun i => u i + 1 * v i) = (fun j => u j + v j)).
  { apply path_forall. intro i. ring_paths. }
  rewrite e' in e. rewrite e.
  pose proof (dot_abs_le u v) as h. pose proof (Rle_abs (dot u v)).
  pose proof (dot_self_nonneg u). pose proof (dot_self_nonneg v).
  assert (e2 : (1 + 1) * dot u v + 1 * 1 * dot v v = dot u v + dot u v + dot v v)
    by ring_paths.
  rewrite <- (Rplus_assoc (dot u u)), e2. linarith.
Qed.
