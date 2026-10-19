(** Second partial derivatives of a map [Rⁿ → R] and the symmetry of
    the Hessian. Write [D y j] for the partial derivative of [f] in the
    [j]-th coordinate at [y] and [H y j i] for the partial derivative of
    [y ↦ D y j] in the [i]-th coordinate, so that the row [H y j] is the
    gradient of the [j]-th partial, as in Analysis/Taylor2. If both
    exist near [x] and the rows of [H] are continuous at [x], then [H x]
    is symmetric: Schwarz's theorem, in Spivak's form with both mixed
    partials continuous. Analysis/SecondDifference bounds the second
    difference [Δ] on the square of side [ρ]: [|Δ - ρ² H x i j| ≤ η ρ²]
    when the row [H · i] stays within [η] of [H x i], and with the
    roles of [i] and [j] exchanged [|Δ - ρ² H x j i| ≤ η ρ²]. So
    [|H x i j - H x j i| ≤ 2 η] for every [η].

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (problem 2-24
    and theorem 3-13's remark on mixed partials), for the statement.

    Contents:
    1. Small squares
    2. The Hessian is symmetric

    Layer: Analysis.
    Dependencies: SecondDifference, PartialIncrement, ContinuousPartials,
    Gradient, DirectionalDerivative, VectorBounds, FrechetDerivative,
    Sequences, Derivatives; Reals Axioms, Ring, Order, Inequalities,
    Abs, AbsTriangle, Dist, MinMax; Algebra Module, ModuleHom,
    FreeModule, Matrix, MatrixRing, MatrixTranspose; LinearAlgebra
    DotProduct, EuclideanNorm, Symmetric; Numbers Linarith; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm Symmetric.
From Quince.Analysis Require Import Sequences Derivatives VectorBounds FrechetDerivative
  DirectionalDerivative Gradient PartialIncrement ContinuousPartials SecondDifference.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

Section SecondPartials.

  Context `{em : ExcludedMiddle} `{fe : Funext}.

  (** * 1. Small squares *)

  Lemma plane_point_offset {n : nat} (x : fvec (R := R) n) (i j : Fin n) (a b : R)
    : plane_point x i j a b = x + (scalar a (fbasis n i) + scalar b (fbasis n j)).
  Proof.
    apply path_forall; intro k.
    change (x k + a * kronecker n k i + b * kronecker n k j
            = x k + (a * kronecker n k i + b * kronecker n k j)).
    ring_paths.
  Qed.

  Lemma plane_offset_small {n : nat} (i j : Fin n) (a b rho : R)
    (ha : Rabs a ≤ rho) (hb : Rabs b ≤ rho)
    : dot (scalar a (fbasis n i) + scalar b (fbasis n j))
          (scalar a (fbasis n i) + scalar b (fbasis n j)) ≤ 4 * (rho * rho).
  Proof.
    pose proof (dot_plus_le (scalar a (fbasis n i)) (scalar b (fbasis n j))) as p.
    rewrite !dot_scalar_l, !dot_scalar_r, !dot_fbasis_r in p.
    unfold fbasis in p. rewrite !kronecker_refl, !Rmult_1_r in p.
    pose proof (sq_le_of_abs_le _ _ ha) as qa. pose proof (sq_le_of_abs_le _ _ hb) as qb.
    refine (Rle_trans _ _ _ p _). clear p ha hb. linarith.
  Qed.

  Lemma entry_bound {n : nat} (u v : fvec (R := R) n) (i : Fin n) (eta : R) (pe : 0 < eta)
    (h : dot (u - v) (u - v) < eta * eta)
    : Rabs (u i - v i) ≤ eta.
  Proof.
    pose proof (Rle_lt_trans _ _ _ (coord_sq_le (u - v) i) h) as q.
    exact (abs_le_of_sq_le _ _ (Rlt_le_incl _ _ pe) (Rlt_le_incl _ _ q)).
  Qed.

  (** Small facts, kept out of the large contexts below, where [linarith]
      would take every order hypothesis. *)
  Lemma quarter_pos (e : R) (pe : 0 < e) : 0 < e / 4.
  Proof. linarith. Qed.

  Lemma half_lt_self (e : R) (pe : 0 < e) : e / 2 < e.
  Proof. linarith. Qed.

  Lemma side_bounds (m : R) (pm : 0 < m)
    : prod (0 < Rmin 1 (m / 4 / 2)) (4 * (Rmin 1 (m / 4 / 2) * Rmin 1 (m / 4 / 2)) < m).
  Proof.
    assert (p8 : 0 < m / 4 / 2) by linarith.
    pose proof (Rmin_pos _ _ Rlt_0_1 p8) as prho.
    refine (prho, _).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ prho) (Rmin_l 1 (m / 4 / 2))) as q1.
    rewrite Rmult_1_r in q1. pose proof (Rmin_r 1 (m / 4 / 2)) as q2.
    set (rho := Rmin 1 (m / 4 / 2)) in *. clear p8. linarith.
  Qed.

  (** * 2. The Hessian is symmetric *)

  Theorem hessian_symmetric {n : nat} (f : fvec (R := R) n -> R) (x : fvec n)
    (D : fvec n -> fvec n) (H : fvec n -> matrix (R := R) n n) (r : R) (pr : 0 < r)
    (hD : forall k, dot k k < r -> forall j, rpartial f (x + k) j (D (x + k) j))
    (hH : forall k, dot k k < r
          -> forall i j, rpartial (fun y => D y j) (x + k) i (H (x + k) j i))
    (hc : forall j, continuous_at_vec (fun y => H y j) x)
    : matrix_symmetric (H x).
  Proof.
    apply path_forall; intro i; apply path_forall; intro j.
    change (H x j i = H x i j).
    apply cond_eq. intros eps pe.
    pose proof (quarter_pos eps pe) as pη.
    set (eta := eps / 4) in *.
    pose proof (Rmult_lt_0_compat _ _ pη pη) as pη2.
    refine (Trunc_rec _ (hc i _ pη2)). intros [d1 [pd1 h1]].
    refine (Trunc_rec _ (hc j _ pη2)). intros [d2 [pd2 h2]].
    set (m := Rmin r (Rmin d1 d2)).
    pose proof (Rmin_pos _ _ pr (Rmin_pos _ _ pd1 pd2)) as pm. change (0 < m) in pm.
    destruct (side_bounds m pm) as [prho rho2].
    set (rho := Rmin 1 (m / 4 / 2)) in *.
    pose proof (Rmin_l r (Rmin d1 d2)) as mr. change (m ≤ r) in mr.
    (* the bound on the square of side [rho], for either order of [i] and [j] *)
    assert (bnd : forall i' j' : Fin n,
              (forall k, dot k k < m
                 -> dot (H (x + k) i' - H x i') (H (x + k) i' - H x i') < eta * eta)
              -> Rabs (second_difference f x i' j' rho rho - rho * (rho * H x i' j'))
                 ≤ eta * rho * rho).
    { intros i' j' hrow.
      (* every point of the square is in both balls *)
      assert (near : forall a b, Rabs a ≤ Rabs rho -> Rabs b ≤ Rabs rho
                     -> dot (scalar a (fbasis n i') + scalar b (fbasis n j'))
                            (scalar a (fbasis n i') + scalar b (fbasis n j')) < m).
      { intros a b ha hb. rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ prho)) in ha, hb.
        exact (Rle_lt_trans _ _ _ (plane_offset_small i' j' a b rho ha hb) rho2). }
      pose proof (second_difference_bound f x D H i' j' rho rho (H x i' j') eta
        (fun a b ha hb => transport (fun w => rpartial f w i' (D w i'))
                            (plane_point_offset x i' j' a b)^
                            (hD _ (Rlt_le_trans _ _ _ (near a b ha hb) mr) i'))
        (fun a b ha hb => transport (fun w => rpartial (fun y => D y i') w j' (H w i' j'))
                            (plane_point_offset x i' j' a b)^
                            (hH _ (Rlt_le_trans _ _ _ (near a b ha hb) mr) j' i'))
        (fun a b ha hb => transport (fun w => Rabs (H w i' j' - H x i' j') ≤ eta)
                            (plane_point_offset x i' j' a b)^
                            (entry_bound _ _ j' eta pη (hrow _ (near a b ha hb))))) as b.
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ prho)) in b. exact b. }
    pose proof (Rle_trans _ _ _ (Rmin_r r _) (Rmin_l d1 d2)) as md1.
    pose proof (Rle_trans _ _ _ (Rmin_r r _) (Rmin_r d1 d2)) as md2.
    pose proof (bnd i j (fun k hk => h1 k (Rlt_le_trans _ _ _ hk md1))) as b1.
    pose proof (bnd j i (fun k hk => h2 k (Rlt_le_trans _ _ _ hk md2))) as b2.
    rewrite second_difference_swap in b2.
    set (A := second_difference f x i j rho rho) in *.
    (* [|H x j i - H x i j| ρ² ≤ 2 η ρ²] *)
    pose proof (Rabs_triang (A - rho * (rho * H x i j)) (- (A - rho * (rho * H x j i)))) as tr.
    rewrite Rabs_Ropp in tr.
    assert (e : A - rho * (rho * H x i j) + - (A - rho * (rho * H x j i))
                = (H x j i - H x i j) * (rho * rho)) by ring_paths.
    rewrite e, Rabs_mult,
      (Rabs_pos_eq (rho * rho) (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ prho prho))) in tr.
    assert (k : Rdist (H x j i) (H x i j) ≤ eps / 2).
    { refine (Rmult_le_reg_r _ _ (rho * rho) (Rmult_lt_0_compat _ _ prho prho) _).
      unfold Rdist.
      assert (k1 : eps / 2 * (rho * rho) = eta * rho * rho + eta * rho * rho).
      { unfold eta. field_paths.
        split; apply Rlt_Req_neq'; [exact (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) | exact Rlt_0_2]. }
      rewrite k1. exact (Rle_trans _ _ _ tr (Rplus_le_compat _ _ _ _ b1 b2)). }
    exact (Rle_lt_trans _ _ _ k (half_lt_self eps pe)).
  Qed.

End SecondPartials.
