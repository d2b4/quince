(** Finite sums over a finite type, and dot products of coordinate
    vectors. A function of a point [y] of a finite type is the sum of
    its values weighted by the point indicators of [y], and its
    expectation under a mass function the sum of its values weighted by
    the masses; a finite sum is monotone in its terms and bounds each of
    its non-negative terms, and a constant factor comes out. For the dot
    product [vdot] of [MDP/LinearTDMean]: [0 ≤ |u|²],
    [|u · v| ≤ |u|² + |v|²], and the squared norm after a step [w + a G].

    Original.

    Contents:
    1. Finite sums over a finite type
    2. Dot products

    Layer: MDP.
    Dependencies: LinearTDMean, PmfSelect, PmfExpectation, Pmf;
    Probability FiniteSpace; Analysis VectorBounds; Combinatorics
    ListSum, FiniteSum; Numbers Linarith; Reals Axioms, Ring, Order,
    Inequalities, Abs; Hierarchy Operations, Notations, Orders,
    OrderedRing; HoTT Basics, Types, Truncations, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Finite.Fin Spaces.Finite.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs.
From Quince.Combinatorics Require Import ListSum FiniteSum.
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

  Lemma fsum_le (f g : Y -> R) (h : forall x, f x ≤ g x) : fsum f ≤ fsum g.
  Proof.
    pose proof (merely_equiv_fin Y) as e. strip_truncations.
    rewrite (fsum_enum _ e f), (fsum_enum _ e g). apply sum_fin_le. intros i. apply h.
  Qed.

  Lemma fsum_term_le (f : Y -> R) (h : forall x, 0 ≤ f x) (y : Y) : f y ≤ fsum f.
  Proof.
    rewrite (fsum_select f y). apply fsum_le. intros x. unfold point_ind.
    destruct (dec (y = x)).
    - assert (e : f x * 1 = f x) by ring_paths. rewrite e. exact (Rle_refl _).
    - assert (e : f x * 0 = 0) by ring_paths. rewrite e. exact (h x).
  Qed.

  Lemma fsum_mult_r (f : Y -> R) (c : R) : fsum f * c = fsum (fun x => f x * c).
  Proof.
    pose proof (merely_equiv_fin Y) as e. strip_truncations.
    rewrite (fsum_enum _ e f), (fsum_enum _ e (fun x => f x * c)). unfold sum_along.
    assert (q : forall k, f (e^-1 k) * c = c * f (e^-1 k)) by (intro; ring_paths).
    rewrite (sum_fin_ext _ _ _ q), sum_fin_scal. ring_paths.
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
      rewrite (sum_fin_ext n _ _ e2), sum_fin_scal. ring_paths. }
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
  unfold vdot. rewrite <- !sum_fin_scal, <- !sum_fin_plus. apply sum_fin_ext. intro i. ring_paths.
Qed.
