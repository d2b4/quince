(** Grid cells and the bound on one good cell, for the change of
    variables of a C¹ diffeomorphism ([Differential/C1Diffeo]'s
    [IsC1DiffeoOn U V g h Dg Dh]). At level [m] the grid cells are the
    half-open boxes ([Measure/HalfOpenBox]) of side [w = 1/(m+1)] with
    corners [k w - m], [k : Fin n -> nat]; a point [y] with every
    [yᵢ ≥ -m] lies in the cell of index [⌊(yᵢ + m)(m + 1)⌋]
    ([grid_cell_index]) and in no other ([grid_cell_unique]). A cell lies
    in the closed cube about its centre of half-side [w/2], with the same
    measure. The cell is good for [W], [η] and [ε] when that cube lies in
    [W], every entry of [Dh (g c) · Dg y - I] is at most [η] on it, and
    [|det Dg c| ≤ (1 + ε) |det Dg y|] on it. On a good cell Lebl's cube
    estimate ([DiffeoCube.cube_image_le], with [Dh (g c)] inverting
    [Dg c] by [jacobian_inverse]) gives
    [λ(g(P)) ≤ (1 + η n)ⁿ (1 + ε) b λ(P)] with [b = |det Dg c| / (1 + ε)]
    at most [|det Dg y|] on [P] ([grid_cell_image_le], [grid_good_det]).
    Differential/DiffeoGood shows that every point of an open [W ⊆ U]
    lies in a good cell from some level on. Example: the cell of index
    [0] at level [0], unfolded.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, the proof of Theorem 10.7.2 (pp. 135–136), which covers a
    compact set by small rectangles and bounds the image of each; here
    one level of the grid at a time, for Lebesgue measure.

    Contents:
    1. The inverse Jacobian
    2. Grid cells
    3. The bound on a good cell
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing OrderedField
  Subsets HPropLattice Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Reals Require Import Positivity.
From Quince.Algebra Require Import ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant LinearMap PermSum SymmetricIdempotent.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative VecChainRule OpenVec
  OpenSubsets NatRound Sequences.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith Measure
  VecSigma LebesgueVec HalfOpenBox RealGrid.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DiffeoCube.

Local Open Scope hierarchy_scope.

(** * 2. Grid cells *)

Section Grid.


  Definition grid_mesh `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : R := / INR (S m).

  Definition grid_lo `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) : fvec (R := R) n
    := fun i => INR (k i) * grid_mesh m - INR m.

  Definition grid_hi `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) : fvec (R := R) n
    := fun i => grid_lo m k i + grid_mesh m.

  Definition grid_cell `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) : fvec (R := R) n -> HProp
    := vec_ico_box (grid_lo m k) (grid_hi m k).

  Definition grid_centre `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) : fvec (R := R) n
    := fun i => grid_lo m k i + grid_mesh m / 2.

  Definition grid_cube `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) : fvec (R := R) n -> HProp
    := centred_cube (grid_centre m k) (grid_mesh m / 2).

  Definition cell_index `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (y : fvec (R := R) n) : Fin n -> nat
    := fun i => floor_nat ((y i + INR m) * INR (S m)).

  Lemma grid_mesh_pos `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat) : 0 < grid_mesh m.
  Proof. exact (Rinv_pos _ (INR_S_pos m)). Qed.

  Lemma grid_mesh_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) : INR (S m) * grid_mesh m = 1.
  Proof. exact (Rinv_INR_S_mult m). Qed.

  (** A point with every coordinate at least [-m] lies in the cell of
      its index. *)
  Lemma grid_cell_index `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (y : fvec (R := R) n) (hy : forall i, - INR m ≤ y i)
    : grid_cell m (cell_index m y) y.
  Proof.
    intros i. pose (t := (y i + INR m) * INR (S m)). pose (w := grid_mesh m).
    pose proof (grid_mesh_pos m) as pw. pose proof (grid_mesh_mult m) as sw.
    assert (t0 : 0 ≤ t) by (apply Rmult_le_pos; [pose proof (hy i); linarith | exact (Rlt_le_incl _ _ (INR_S_pos m))]).
    pose proof (floor_nat_le t t0) as l. pose proof (floor_nat_lt t) as u.
    assert (tw : t * w = y i + INR m)
      by (unfold t, w; refine (_ @ ap (fun s => (y i + INR m) * s) sw @ _); cring_paths).
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pw) l) as l'.
    pose proof (Rmult_lt_compat_r _ _ _ pw u) as u'.
    rewrite tw in l', u'. unfold grid_hi, grid_lo. change (floor_nat t) with (cell_index m y i).
    fold w. split.
    - linarith.
    - assert (e : (INR (cell_index m y i) + 1) * w = INR (cell_index m y i) * w + w) by cring_paths.
      rewrite e in u'. linarith.
  Qed.

  (** A point lies in at most one cell of a level. *)
  Lemma grid_cell_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) (y : fvec (R := R) n)
    (hk : grid_cell m k y) (i : Fin n)
    : cell_index m y i = k i.
  Proof.
    destruct (hk i) as [l u]. unfold grid_hi, grid_lo in l, u.
    pose (t := (y i + INR m) * INR (S m)). pose (w := grid_mesh m). fold w in l, u.
    pose proof (grid_mesh_mult m) as sw. fold w in sw.
    pose proof (INR_S_pos m) as ps.
    assert (kt : INR (k i) ≤ t).
    { assert (e : INR (k i) = INR (k i) * w * INR (S m))
        by (refine (_ @ ap (fun s => INR (k i) * s) sw^ @ _); cring_paths).
      rewrite e. unfold t. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ ps) | linarith]. }
    assert (tk : t < INR (k i) + 1).
    { assert (e : INR (k i) + 1 = (INR (k i) * w + w) * INR (S m))
        by (refine (_ @ ap (fun s => INR (k i) * s + s) sw^ @ _); cring_paths).
      rewrite e. unfold t. apply Rmult_lt_compat_r; [exact ps | linarith]. }
    apply leq_antisym.
    - exact (floor_nat_least t (k i) tk).
    - rewrite <- (floor_nat_INR (k i)). apply floor_nat_least.
      pose proof (floor_nat_lt t). change (floor_nat t) with (cell_index m y i) in *. linarith.
  Qed.

  Lemma grid_centre_cube `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat)
    : grid_cube m k (grid_centre m k).
  Proof.
    apply (snd (centred_cube_iff _ _ _)). intros i.
    rewrite Rplus_opp_r, Rabs_R0. exact (Rlt_le_incl _ _ (Rhalf_pos _ (grid_mesh_pos m))).
  Qed.

  Lemma grid_cell_cube `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat)
    : subset (grid_cell m k) (grid_cube m k).
  Proof.
    intros y hy i. destruct (hy i) as [l u]. pose proof (Rhalf_sum (grid_mesh m)).
    unfold grid_hi, grid_centre in *. split; linarith.
  Qed.

  (** A cell and its cube have the same measure. *)
  Lemma lebesgue_grid_cell `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} {n : nat} (m : nat)
    (k : Fin n -> nat)
    : lebesgue_vec n (grid_cell m k) = lebesgue_vec n (grid_cube m k).
  Proof.
    pose proof (Rhalf_sum (grid_mesh m)). pose proof (grid_mesh_pos m).
    assert (h1 : forall i, grid_lo m k i ≤ grid_hi m k i) by (intros i; unfold grid_hi; linarith).
    assert (h2 : forall i, grid_centre m k i - grid_mesh m / 2 ≤ grid_centre m k i + grid_mesh m / 2)
      by (intros i; unfold grid_centre; linarith).
    unfold grid_cell, grid_cube, centred_cube.
    rewrite (lebesgue_vec_ico_box n _ _ h1), (lebesgue_vec_box n _ _ h2).
    apply ap. apply prod_fin_ext. intros i. unfold grid_hi, grid_centre. linarith.
  Qed.

  (** The cube of a cell lies within one mesh of each point of the cell. *)
  Lemma grid_cube_near `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (m : nat) (k : Fin n -> nat) (x z : fvec (R := R) n)
    (hx : grid_cell m k x) (hz : grid_cube m k z) (i : Fin n)
    : Rabs (z i - x i) ≤ grid_mesh m.
  Proof.
    destruct (hx i) as [l u]. destruct (hz i) as [a b]. pose proof (Rhalf_sum (grid_mesh m)).
    unfold grid_hi, grid_centre in *. apply Rabs_le; linarith.
  Qed.

End Grid.

#[export] Hint Resolve grid_mesh_pos : positivity.

Example positivity_grid_mesh `{lem : ExcludedMiddle} `{ua : Univalence}
    (m : nat) : 0 < grid_mesh m * grid_mesh (S m).
Proof. positivity. Qed.

Section Diffeo.

  (** * 1. The inverse Jacobian *)

  (** [Dh (g x)] inverts [Dg x]: the chain rule on [h ∘ g] at [x] and on
      [g ∘ h] at [g x], each the identity near the point. *)
  Lemma jacobian_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (x : fvec n) (u : U x) : matrix_inverse (Dg x) (Dh (g x)).
  Proof.
    pose proof (diffeo_maps_to x u) as v.
    pose proof (deriv_compose g h x _ _ (diffeo_deriv_g x u) (diffeo_deriv_h (g x) v)) as hc.
    pose proof (deriv_compose h g (g x) _ _ (diffeo_deriv_h (g x) v)
                  (diffeo_deriv_g (h (g x)) (diffeo_maps_from _ v))) as hc'.
    rewrite (diffeo_hg x u) in hc'.
    pose proof (transport idmap (isopenvec_at U) diffeo_open_dom x u) as b.
    pose proof (transport idmap (isopenvec_at V) diffeo_open_cod (g x) v) as b'.
    strip_truncations. destruct b as [r [pr hr]], b' as [r' [pr' hr']].
    pose proof (deriv_unique idmap x _ _
                  (hasderivativeat_local _ idmap x _ r pr (fun k kk => diffeo_hg _ (hr k kk)) hc)
                  (deriv_linear (n := n) (m := n) idmap (IsModuleHom0 := ismodulehom_idmap) x)) as p.
    pose proof (deriv_unique idmap (g x) _ _
                  (hasderivativeat_local _ idmap (g x) _ r' pr'
                     (fun k kk => diffeo_gh _ (hr' k kk)) hc')
                  (deriv_linear (n := n) (m := n) idmap (IsModuleHom0 := ismodulehom_idmap) (g x))) as p'.
    split; apply matrix_ext_apply; intros w; rewrite matrix_apply_mult, matrix_apply_identity.
    - exact (ap10 p' w).
    - exact (ap10 p w).
  Qed.

  (** * 3. The bound on a good cell *)

  (** The cell of index [k] at level [m] is good for [W], [η] and [ε]. *)
  Definition grid_good `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (g : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      (W : fvec (R := R) n -> HProp) (eta eps : R) (m : nat) (k : Fin n -> nat)
    : Type
    := ((subset (grid_cube m k) W
         * (forall y, grid_cube m k y -> forall i j,
              Rabs (matrix_mult (Dh (g (grid_centre m k))) (Dg y) i j - identity_matrix n i j)
              ≤ eta))
        * (forall y, grid_cube m k y
             -> Rabs (det (Dg (grid_centre m k))) ≤ (1 + eps) * Rabs (det (Dg y))))%type.

  (** On a good cell, [|det Dg c| / (1 + ε)] is at most [|det Dg y|]. *)
  Lemma grid_good_det `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (g : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      (W : fvec (R := R) n -> HProp) (eta eps : R) (pe : 0 ≤ eps) (m : nat)
    (k : Fin n -> nat) (gd : grid_good g Dg Dh W eta eps m k) (y : fvec (R := R) n)
    (hy : grid_cell m k y)
    : Rabs (det (Dg (grid_centre m k))) / (1 + eps) ≤ Rabs (det (Dg y)).
  Proof.
    pose proof (snd gd y (grid_cell_cube m k y hy)) as q.
    assert (p1 : 0 < 1 + eps) by (pose proof Rlt_0_1; linarith).
    apply (Rmult_le_reg_r _ _ _ p1).
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ q)).
    - cfield_paths. repeat split; positivity.
    - cring_paths.
  Qed.

  (** Lebl's estimate on a good cell [P]:
      [λ(g(P)) ≤ (1 + η n)ⁿ (1 + ε) · (|det Dg c| / (1 + ε)) λ(P)]. *)
  Theorem grid_cell_image_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      `{HasTrChoice 0 nat} (W : fvec (R := R) n -> HProp)
    (hW : subset W U) (eta eps : R) (he : 0 ≤ eta) (pe : 0 ≤ eps) (m : nat) (k : Fin n -> nat)
    (gd : grid_good g Dg Dh W eta eps m k)
    : lebesgue_vec n (V ⊓ preimage h (grid_cell m k))
      ≤ of_real (pow (1 + eta * of_nat n) n * (1 + eps))
        * (of_real (Rabs (det (Dg (grid_centre m k))) / (1 + eps))
           * lebesgue_vec n (grid_cell m k)).
  Proof.
    pose (c := grid_centre m k). pose (r := grid_mesh m / 2).
    pose proof (Rhalf_pos _ (grid_mesh_pos m)) as pr.
    assert (hQ : subset (grid_cube m k) U) by (intros y q; exact (hW _ (fst (fst gd) y q))).
    pose proof (jacobian_inverse U V g h Dg Dh c (hQ c (grid_centre_cube m k))) as inv.
    pose proof (cube_image_le U V g h Dg Dh c r (Rlt_le_incl _ _ pr) hQ (Dh (g c)) inv eta he
                  (snd (fst gd))) as cb.
    refine (transitivity (emeasure_mono (lebesgue_vec n) _ _
                            (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_ico_box n _ _))
                            (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_box n _ _))
                            _) _).
    { intros y [v q]. exact (v, grid_cell_cube m k _ q). }
    refine (transitivity cb _). change (centred_cube c r) with (grid_cube m k).
    rewrite <- (lebesgue_grid_cell m k), ennreal_mult_assoc.
    assert (p1 : 0 < 1 + eps) by (pose proof Rlt_0_1; linarith).
    assert (hp : 0 ≤ 1 + eta * of_nat n)
      by (pose proof (Rmult_le_pos _ _ he (of_nat_nonneg (A := R) n)); linarith).
    rewrite (of_real_mult_nonneg _ _
               (Rmult_le_pos _ _ (pow_le _ n hp) (Rlt_le_incl _ _ p1))).
    assert (e : Rabs (det (Dg c)) * pow (1 + eta * of_nat n) n
                = pow (1 + eta * of_nat n) n * (1 + eps) * (Rabs (det (Dg c)) / (1 + eps)))
      by (cfield_paths; repeat split; positivity).
    rewrite e. reflexivity.
  Qed.

End Diffeo.

(** * 4. Examples *)

Example grid_cell_zero `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (y : fvec (R := R) n)
  : grid_cell 0 (fun _ => 0%nat) y
    = Build_HProp (forall i, (INR 0 * grid_mesh 0 - INR 0 ≤ y i)
                             * (y i < INR 0 * grid_mesh 0 - INR 0 + grid_mesh 0)).
Proof. unfold grid_cell, vec_ico_box. apply ap, path_ishprop. Qed.
