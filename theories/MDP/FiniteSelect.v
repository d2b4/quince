(** Finite sums over a finite type, and dot products of coordinate
    vectors. A function of a point [y] of a finite type is the sum of
    its values weighted by the point indicators of [y], and its
    expectation under a mass function the sum of its values weighted by
    the masses. For the dot
    product [vdot] of [MDP/LinearTDMean]: [0 ≤ |u|²],
    [|u · v| ≤ |u|² + |v|²], the squared norm after a step [w + a G],
    [|u + v|² ≤ 3 |u|² + 3 |v|²], and [|A v|² ≤ ‖A‖² |v|²] for a square
    matrix [A] with [‖A‖²] its squared Frobenius norm.

    Original.

    Contents:
    1. Finite sums over a finite type
    2. Dot products

    Layer: MDP.
    Dependencies: LinearTDMean, PmfSelect, PmfExpectation, Pmf;
    Probability FiniteSpace; Analysis VectorBounds; Combinatorics
    ListSum, FiniteSum, FiniteSumRing; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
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

Lemma vdot_self_nonneg {n : nat} (u : Fin n -> R) : 0 ≤ vdot u u.
Proof. rewrite <- (sum_fin_zero n). apply sum_fin_le. intro j. exact (Rle_0_sqr _). Qed.

(** [|u · v| ≤ |u|² + |v|²], from [2 |a b| ≤ a² + b²]. *)
Lemma vdot_abs_le {n : nat} (u v : Fin n -> R) : Rabs (vdot u v) ≤ vdot u u + vdot v v.
Proof.
  apply Rabs_le.
  - assert (e : - (vdot u u + vdot v v) = sum_fin n (fun j => - (u j * u j + v j * v j))).
    { unfold vdot. rewrite <- sum_fin_plus.
      assert (e2 : forall j, - (u j * u j + v j * v j) = (0 - 1) * (u j * u j + v j * v j))
        by (intro; ring_paths).
      rewrite (sum_fin_ext n _ _ e2), <- sum_fin_mult_l. ring_paths. }
    rewrite e. apply sum_fin_le. intros j. pose proof (Rle_0_sqr (u j + v j)) as h.
    assert (x : (u j + v j) * (u j + v j) = u j * u j + v j * v j + (u j * v j + u j * v j))
      by ring_paths.
    rewrite x in h. pose proof (Rle_0_sqr (u j)). pose proof (Rle_0_sqr (v j)). linarith.
  - unfold vdot. rewrite <- sum_fin_plus. apply sum_fin_le. intros j.
    pose proof (Rle_0_sqr (u j - v j)) as h.
    assert (x : (u j - v j) * (u j - v j) = u j * u j + v j * v j - (u j * v j + u j * v j))
      by ring_paths.
    rewrite x in h. pose proof (Rle_0_sqr (u j)). pose proof (Rle_0_sqr (v j)). linarith.
Qed.

(** The squared norm after a step [w + a G]. *)
Lemma vdot_step {n : nat} (w G : Fin n -> R) (a : R)
  : vdot (fun i => w i + a * G i) (fun i => w i + a * G i)
    = vdot w w + (a + a) * vdot w G + a * a * vdot G G.
Proof.
  unfold vdot. rewrite !sum_fin_mult_l, <- !sum_fin_plus. apply sum_fin_ext. intro i. ring_paths.
Qed.

Lemma vdot_minus_r {n : nat} (u v w : Fin n -> R)
  : vdot u (fun j => v j - w j) = vdot u v - vdot u w.
Proof. unfold vdot. rewrite sum_fin_minus. apply sum_fin_ext. intro j. ring_paths. Qed.

Lemma vdot_plus_sq_le `{Funext} {n : nat} (u v : Fin n -> R)
  : vdot (fun j => u j + v j) (fun j => u j + v j) ≤ 3 * vdot u u + 3 * vdot v v.
Proof.
  pose proof (vdot_step u v 1) as e.
  assert (e' : (fun i => u i + 1 * v i) = (fun j => u j + v j)).
  { apply path_forall. intro i. ring_paths. }
  rewrite e' in e. rewrite e.
  pose proof (vdot_abs_le u v) as h. pose proof (Rle_abs (vdot u v)).
  pose proof (vdot_self_nonneg u). pose proof (vdot_self_nonneg v).
  assert (e2 : (1 + 1) * vdot u v + 1 * 1 * vdot v v = vdot u v + vdot u v + vdot v v)
    by ring_paths.
  rewrite <- (Rplus_assoc (vdot u u)), e2. linarith.
Qed.

(** [|A v|² ≤ ‖A‖² |v|²], by Cauchy-Schwarz in each row. *)
Lemma vdot_matrix_le `{Funext} {n : nat} (A : Fin n -> Fin n -> R) (v : Fin n -> R)
  : vdot (fun j => sum_fin n (fun i => A j i * v i)) (fun j => sum_fin n (fun i => A j i * v i))
    ≤ matrix_bound A * vdot v v.
Proof. exact (matrix_apply_bound A v). Qed.
