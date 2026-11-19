(** A form of Lebl's cube estimate for a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]), the first
    step of the change of variables for Lebesgue measure. On a cube [Q]
    of half-side [r] about [c] inside [U] ([centred_cube]), with [B] the
    inverse of [Dg c] and every entry of [B · Dg y - I] at most [η] on
    [Q], the increment bound on a box (Analysis/PartialIncrement's
    [partial_increment]) puts each coordinate of [B ∘ g] within
    [r (1 + η n)] of its value at [c], so [g(Q)] lies in [B]'s preimage of
    a cube, and [λ(g(Q)) ≤ |det Dg c| (1 + η n)ⁿ λ(Q)] ([cube_image_le])
    by Measure/LinearElementary's [lebesgue_vec_linear_image], with
    [g(Q)] measurable by Differential/DiffeoMeasurable. No mean value
    theorem in normed spaces is needed. Example: a cube unfolds to its
    box.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7: the cube estimate in the proof of Theorem 10.7.2 (pp. 135–136),
    there for the Riemann integral. Lebl bounds the operator norm,
    [‖g'(x)⁻¹ g'(y) - I‖ < ε], and gets the factor [(1 + 4√n ε)ⁿ] for a
    rectangle and any point [x] of it; here the bound is on the entries
    of [B · Dg y - I], the factor [(1 + η n)ⁿ], the set a cube and the
    point its centre.

    Contents:
    1. The cube estimate
    2. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing OrderedField
  Subsets HPropLattice Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Determinant DetMult DetInvertible LinearMap
  PermSum DetMap SymmetricIdempotent.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative VecChainRule OpenVec
  PartialIncrement OpenSubsets ContinuityVec.
From Quince.Topology Require Import Space Metric RealMetric CompactBox EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith Measure VecSigma VecGrid LebesgueVec LinearChange LinearElementary.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Diffeo.

  (** * 1. The cube estimate *)

  Lemma rpartial_linear_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (B : matrix (R := R) n n) (z : fvec (R := R) n) (u : U z)
    (i j : Fin n)
    : rpartial (fun y => matrix_apply B (g y) i) z j (matrix_mult B (Dg z) i j).
  Proof.
    pose proof (deriv_compose g (matrix_apply B) z _ _ (diffeo_deriv_g z u)
                  (deriv_linear (matrix_apply B) (g z))) as hd.
    pose proof (deriv_partial _ z _ hd j i) as hp.
    rewrite matrix_of_hom_at in hp. rewrite <- matrix_apply_mult in hp.
    refine (transport (fun l => rpartial _ z j l) _ hp).
    change (dot (matrix_mult B (Dg z) i) (fbasis n j) = matrix_mult B (Dg z) i j).
    exact (dot_fbasis_r _ j).
  Qed.


  Definition centred_cube `{ua : Univalence}
      {n : nat} (c : fvec (R := R) n) (r : R) : fvec (R := R) n -> HProp
    := vec_box (fun i => c i - r) (fun i => c i + r).

  Lemma centred_cube_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (c y : fvec (R := R) n) (r : R)
    : centred_cube c r y <-> forall i, Rabs (y i - c i) ≤ r.
  Proof.
    split.
    - intros hy i. destruct (hy i) as [a b]. apply Rabs_le; linarith.
    - intros hy i. pose proof (Rle_abs (y i - c i)). pose proof (Rle_abs (- (y i - c i))).
      rewrite Rabs_Ropp in *. pose proof (hy i). split; linarith.
  Qed.

  Lemma cube_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (c : fvec (R := R) n) (r eta : R) (he : 0 ≤ eta)
    (hQ : subset (centred_cube c r) U) (B : matrix (R := R) n n)
    (hb : forall y, centred_cube c r y -> forall i j,
            Rabs (matrix_mult B (Dg y) i j - identity_matrix n i j) ≤ eta)
    (y : fvec (R := R) n) (hy : centred_cube c r y) (i : Fin n)
    : Rabs (matrix_apply B (g y) i - matrix_apply B (g c) i) ≤ r + eta * (of_nat n * r).
  Proof.
    assert (inQ : forall z, in_box c (y - c) z -> centred_cube c r z).
    { intros z hz. apply (snd (centred_cube_iff c z r)). intros j.
      exact (Rle_trans _ _ _ (hz j) (fst (centred_cube_iff c y r) hy j)). }
    pose proof (partial_increment n (fun z => matrix_apply B (g z) i) c (y - c)
                  (identity_matrix n i) eta (fun z j => matrix_mult B (Dg z) i j)
                  (fun z hz j => (rpartial_linear_compose U V g h Dg Dh) B z (hQ z (inQ z hz)) i j)
                  (fun z hz j => hb z (inQ z hz) i j)) as e.
    assert (p1 : c + (y - c) = y)
      by (apply path_forall; intro j; change (c j + (y j - c j) = y j); cring_paths).
    assert (p2 : dot (identity_matrix n i) (y - c) = y i - c i)
      by exact (ap10 (matrix_apply_identity (y - c)) i).
    rewrite p1, p2 in e. cbn beta in e.
    assert (s : sum_fin n (fun j => Rabs ((y - c) j)) ≤ of_nat n * r).
    { rewrite <- sum_fin_const. apply sum_fin_le. intro j.
      exact (fst (centred_cube_iff c y r) hy j). }
    pose proof (Rmult_le_compat_l _ _ _ he s) as s'.
    pose proof (Rabs_triang (matrix_apply B (g y) i - matrix_apply B (g c) i - (y i - c i))
                  (y i - c i)) as t.
    pose proof (fst (centred_cube_iff c y r) hy i) as hi.
    assert (q : matrix_apply B (g y) i - matrix_apply B (g c) i - (y i - c i) + (y i - c i)
                = matrix_apply B (g y) i - matrix_apply B (g c) i) by cring_paths.
    rewrite q in t. linarith.
  Qed.

  (** Lebl's estimate, with entries for his operator norm: if [B]
      inverts [Dg c] and every entry of [B · Dg y - I] is at most [η] on
      the cube, then [B ∘ g] maps the cube of half-side [r] into the
      cube about [B (g c)] of half-side [r (1 + η n)], so its image under
      [g] has measure at most [|det Dg c| (1 + η n)ⁿ] times the cube's. *)
  Theorem cube_image_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      `{HasTrChoice 0 nat} (c : fvec (R := R) n) (r : R) (pr : 0 ≤ r)
    (hQ : subset (centred_cube c r) U) (B : matrix (R := R) n n)
    (inv : matrix_inverse (Dg c) B)
    (eta : R) (he : 0 ≤ eta)
    (hb : forall y, centred_cube c r y -> forall i j,
            Rabs (matrix_mult B (Dg y) i j - identity_matrix n i j) ≤ eta)
    : lebesgue_vec n (V ⊓ preimage h (centred_cube c r))
      ≤ of_real (Rabs (det (Dg c)) * pow (1 + eta * of_nat n) n)
        * lebesgue_vec n (centred_cube c r).
  Proof.
    pose (r' := r + eta * (of_nat n * r)). pose (c' := matrix_apply B (g c)).
    assert (incl : subset (V ⊓ preimage h (centred_cube c r))
                     (preimage (matrix_apply B) (centred_cube c' r'))).
    { intros y [v hy]. apply (snd (centred_cube_iff _ _ _)). intros i.
      pose proof (cube_increment U V g h Dg Dh c r eta he hQ B hb (h y) hy i) as e.
      rewrite (diffeo_gh y v) in e. exact e. }
    pose proof (of_nat_nonneg (A := R) n) as hn.
    assert (pr' : 0 ≤ r').
    { pose proof (Rmult_le_pos _ _ he (Rmult_le_pos _ _ hn pr)). unfold r'. linarith. }
    refine (transport (fun t => _ ≤ t) _
              (emeasure_mono (lebesgue_vec n) _ _
                 (measurable_diffeo_image U V g h Dg Dh _ (measurable_vec_box n _ _))
                 (measurable_matrix_apply n B _ (measurable_vec_box n _ _)) incl)).
    unfold centred_cube.
    rewrite (lebesgue_vec_linear_image n (Dg c) B inv _ (measurable_vec_box n _ _)).
    rewrite !lebesgue_vec_box.
    - assert (hp : 0 ≤ 1 + eta * of_nat n) by (pose proof (Rmult_le_pos _ _ he hn); linarith).
      rewrite (of_real_mult_nonneg _ _ (Rabs_pos _)).
      rewrite (of_real_mult_nonneg _ _ (Rmult_le_pos _ _ (Rabs_pos _) (pow_le _ n hp))).
      apply ap.
      assert (e : forall i, c' i + r' - (c' i - r') = (1 + eta * of_nat n) * (c i + r - (c i - r)))
        by (intros i; unfold r'; cring_paths).
      rewrite (prod_fin_ext n _ _ e), prod_fin_scale. unfold pow. cring_paths.
    - intros i. linarith.
    - intros i. linarith.
  Qed.

End Diffeo.

(** * 2. Examples *)

Example centred_cube_at `{ua : Univalence} {n : nat} (c y : fvec (R := R) n) (r : R)
  : centred_cube c r y = Build_HProp (forall i, (c i - r ≤ y i) * (y i ≤ c i + r)).
Proof. unfold centred_cube, vec_box. apply ap, path_ishprop. Qed.
