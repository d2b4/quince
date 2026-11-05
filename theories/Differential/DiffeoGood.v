(** Good cells near a point, for the change of variables of a C¹
    diffeomorphism ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]).
    Every point [x] of an open [W ⊆ U] lies in a good cell
    (Differential/DiffeoGrid's [grid_good]) at every level from some level
    on ([grid_good_eventually]). The rows of [Dg], of [Dh ∘ g] and
    [det ∘ Dg] (Analysis/ContinuityDet) are continuous at [x], read
    coordinate by coordinate on a cube about [x]
    ([continuous_at_vec_coord_lt]); [Dh (g c) · Dg y - I] is
    [Dh (g c) · (Dg y - Dg c)], small with [Dg y - Dg c], and
    [det Dg x ≠ 0] gives the determinant bound. The levels whose cell
    about [x] is small enough come from the Archimedean property.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, the proof of Theorem 10.7.2 (pp. 135–136), which uses uniform
    continuity on a compact set; here continuity at each point.

    Contents:
    1. Coordinate bounds
    2. Good cells near a point

    Layer: Differential.
    Dependencies: C1Diffeo, DiffeoCube, DiffeoGrid; Measure LebesgueVec,
    LinearIntegral; Analysis FrechetDerivative, OpenVec, ContinuityVec,
    ContinuityDet, VectorBounds, ContinuousPartials, ProductDivergent,
    Sequences;
    LinearAlgebra DotProduct, Determinant, LinearMap; Algebra FreeModule,
    Matrix; Combinatorics ListSum, FiniteSumRing; Numbers Linarith; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    Archimedean, MinMax; Hierarchy Fin, Operations, Notations, Orders,
    OrderedRing, OrderedField, Subsets, HPropLattice; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing OrderedField Subsets
  HPropLattice.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct Determinant LinearMap.
From Quince.Analysis Require Import FrechetDerivative OpenVec ContinuityVec ContinuityDet
  VectorBounds ContinuousPartials ProductDivergent Sequences.
From Quince.Measure Require Import LebesgueVec LinearIntegral.
From Quince.Differential Require Import C1Diffeo DiffeoCube DiffeoGrid.

Local Open Scope hierarchy_scope.

(** * 1. Coordinate bounds *)

Section Near.

  Context `{Funext}.

  Lemma Rabs_sum_fin_le (m : nat) (f : Fin m -> R)
    : Rabs (sum_fin m f) ≤ sum_fin m (fun j => Rabs (f j)).
  Proof.
    induction m as [| m IH]; cbn.
    - rewrite Rabs_R0. exact (Rle_refl _).
    - refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      pose proof (IH (fun k => f (inl k))). linarith.
  Qed.

  (** A vector whose coordinates are small is short. *)
  Lemma dot_lt_of_coord_le {n : nat} (eps : R) (pe : 0 < eps)
    : {d : R & prod (0 < d)
        (forall v : fvec (R := R) n, (forall i, Rabs (v i) ≤ d) -> dot v v < eps)}.
  Proof.
    pose (N := of_nat (A := R) n). pose proof (of_nat_nonneg (A := R) n) as pN. fold N in pN.
    assert (pN1 : 0 < N + 1) by (pose proof Rlt_0_1; linarith).
    assert (q : 0 < eps / (N + 1)) by exact (Rdiv_pos _ _ pe pN1).
    pose (d := Rmin 1 (eps / (N + 1))).
    assert (pd : 0 < d) by exact (Rmin_pos _ _ Rlt_0_1 q).
    exists d. refine (pd, _). intros v hv.
    assert (s1 : dot v v ≤ N * (d * d)).
    { unfold dot. rewrite <- sum_fin_const. apply sum_fin_le. intros i.
      exact (sq_le_of_abs_le _ _ (hv i)). }
    assert (s2 : d * d ≤ d * 1) by exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pd) (Rmin_l _ _)).
    assert (s2' : N * (d * d) ≤ N * (d * 1)) by exact (Rmult_le_compat_l _ _ _ pN s2).
    assert (s3 : N * (d * 1) ≤ N * (eps / (N + 1))).
    { refine (Rmult_le_compat_l _ _ _ pN _).
      refine (Rle_rewrite_l _ (Rmin_r 1 (eps / (N + 1)))). unfold d. ring_paths. }
    assert (s4 : eps - N * (eps / (N + 1)) = eps / (N + 1))
      by (field_paths; exact (Rlt_Req_neq' _ pN1)).
    linarith.
  Qed.

  (** Continuity at [x], read coordinate by coordinate on a cube about
      [x]. *)
  Lemma continuous_at_vec_coord_lt {n m : nat} (F : fvec (R := R) n -> fvec (R := R) m)
    (x : fvec n) (cF : continuous_at_vec F x) (s : R) (ps : 0 < s)
    : merely {d : R & prod (0 < d)
        (forall z, (forall i, Rabs (z i - x i) ≤ d) -> forall j, Rabs (F z j - F x j) < s)}.
  Proof.
    pose proof (cF (s * s) (Rmult_lt_0_compat _ _ ps ps)) as he. strip_truncations.
    destruct he as [e [pe he]].
    destruct (dot_lt_of_coord_le (n := n) e pe) as [d [pd hd]].
    apply tr. exists d. refine (pd, _). intros z hz j.
    assert (p : x + (z - x) = z)
      by (apply path_forall; intro i; change (x i + (z i - x i) = z i); ring_paths).
    pose proof (he (z - x) (hd (z - x) hz)) as q. rewrite p in q.
    pose proof (coord_sq_le (F z - F x) j) as r.
    apply abs_lt_of_sqr_lt; [exact ps|]. change (F z j - F x j) with ((F z - F x) j). linarith.
  Qed.

  Lemma coord_radius_mono {n : nat} (x : fvec (R := R) n) (P : fvec (R := R) n -> Type)
    (d d' : R) (le : d' ≤ d) (hP : forall z, (forall i, Rabs (z i - x i) ≤ d) -> P z)
    : forall z, (forall i, Rabs (z i - x i) ≤ d') -> P z.
  Proof. intros z hz. exact (hP z (fun i => Rle_trans _ _ _ (hz i) le)). Qed.

End Near.

(** * 2. Good cells near a point *)

Section Diffeo.

  Context `{Univalence} `{ExcludedMiddle} {n : nat} (U V : fvec (R := R) n -> HProp)
    (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
    `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** Every point [x] of an open [W ⊆ U] lies in a good cell at every
      level from some level on. The rows of [Dh ∘ g] stay within [1] of
      their values at [x]; the entries of [Dg] move by less than
      [s = η / (2 (N + 1))], with [N] the sum of [|Dh (g x)| + 1] over
      the entries, so [Dh (g c) · Dg y - I = Dh (g c) · (Dg y - Dg c)]
      has entries at most [η]; [det Dg] moves by less than
      [t |det Dg x| / 4], [t = min 1 ε], which gives the determinant
      bound. *)
  Theorem grid_good_eventually (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U) (eta eps : R) (he : 0 < eta) (pe : 0 < eps) (x : fvec (R := R) n)
    (wx : W x)
    : merely {m0 : nat & forall m, (m0 <= m)%nat
                -> ((forall i, - INR m ≤ x i) * grid_good g Dg Dh W eta eps m (cell_index m x))%type}.
  Proof.
    pose proof (hW x wx) as ux. pose proof (diffeo_maps_to x ux) as vx.
    pose (Bx := Dh (g x)).
    pose (N := sum_fin n (fun i => sum_fin n (fun l => Rabs (Bx i l) + 1))).
    assert (pr : forall i, 0 ≤ sum_fin n (fun l => Rabs (Bx i l) + 1)).
    { intros i. apply sum_fin_nonneg. intros l. pose proof (Rabs_pos (Bx i l)).
      pose proof Rlt_0_1. linarith. }
    assert (pN : 0 ≤ N) by exact (sum_fin_nonneg _ _ pr).
    assert (pN1 : 0 < N + 1 + (N + 1)) by (pose proof Rlt_0_1; linarith).
    pose (s := eta / (N + 1 + (N + 1))).
    assert (ps : 0 < s) by exact (Rdiv_pos _ _ he pN1).
    pose (D := Rabs (det (Dg x))).
    assert (pD : 0 < D) by exact (abs_det_invertible_pos _ _ (jacobian_inverse U V g h Dg Dh x ux)).
    pose (t := Rmin 1 eps). assert (pt : 0 < t) by exact (Rmin_pos _ _ Rlt_0_1 pe).
    pose (s' := t * D / 2 / 2).
    assert (ps' : 0 < s') by exact (Rhalf_pos _ (Rhalf_pos _ (Rmult_lt_0_compat _ _ pt pD))).
    assert (cB : forall i, continuous_at_vec (fun z => Dh (g z) i) x).
    { intros i. exact (continuous_at_vec_compose g (fun y => Dh y i) x
                         (deriv_continuous g x _ (diffeo_deriv_g x ux)) (diffeo_cont_h (g x) vx i)). }
    pose proof (uniform_radius
                  (fun i d => forall z, (forall l, Rabs (z l - x l) ≤ d)
                              -> forall j, Rabs (Dh (g z) i j - Bx i j) < 1)
                  (fun i d d' _ le hP => coord_radius_mono x _ d d' le hP)
                  (fun i => continuous_at_vec_coord_lt _ x (cB i) 1 Rlt_0_1)) as h1.
    pose proof (uniform_radius
                  (fun l d => forall z, (forall i, Rabs (z i - x i) ≤ d)
                              -> forall j, Rabs (Dg z l j - Dg x l j) < s)
                  (fun l d d' _ le hP => coord_radius_mono x _ d d' le hP)
                  (fun l => continuous_at_vec_coord_lt _ x (diffeo_cont_g x ux l) s ps)) as h2.
    pose proof (continuous_at_vec_coord_lt _ x (continuous_at_vec_det Dg x (diffeo_cont_g x ux))
                  s' ps') as h3.
    pose proof (oW x wx) as h4. pose proof (vec_nat_bound n x) as hN0.
    strip_truncations.
    destruct h1 as [d1 [p1 h1]], h2 as [d2 [p2 h2]], h3 as [d3 [p3 h3]], h4 as [r4 [p4 h4]],
      hN0 as [N0 hN0].
    destruct (dot_lt_of_coord_le (n := n) r4 p4) as [d4 [p4' h4']].
    pose (d := Rmin (Rmin d1 d2) (Rmin d3 d4)).
    assert (pd : 0 < d) by exact (Rmin_pos _ _ (Rmin_pos _ _ p1 p2) (Rmin_pos _ _ p3 p4')).
    assert (l1 : d ≤ d1) by exact (Rle_trans _ _ _ (Rmin_l _ _) (Rmin_l _ _)).
    assert (l2 : d ≤ d2) by exact (Rle_trans _ _ _ (Rmin_l _ _) (Rmin_r _ _)).
    assert (l3 : d ≤ d3) by exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _)).
    assert (l4 : d ≤ d4) by exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _)).
    pose proof (archimedes_inv d pd) as hm1. strip_truncations. destruct hm1 as [m1 hm1].
    apply tr. exists (m1 + N0)%nat. intros m hm.
    assert (hxm : forall i, - INR m ≤ x i).
    { intros i. pose proof (INR_le N0 m (leq_trans (leq_add_l N0 m1) hm)).
      pose proof (fst (hN0 i)). linarith. }
    refine (hxm, _).
    pose (k := cell_index m x). pose proof (grid_cell_index m x hxm) as cx. fold k in cx.
    assert (wm : grid_mesh m ≤ d).
    { refine (Rle_trans _ _ _ _ (Rlt_le_incl _ _ hm1)).
      apply Rinv_le_contravar; [exact (INR_S_pos m1)|].
      apply INR_le. exact (leq_succ (leq_trans (leq_add_r m1 N0) hm)). }
    assert (near : forall z, grid_cube m k z -> forall i, Rabs (z i - x i) ≤ d)
      by (intros z hz i; exact (Rle_trans _ _ _ (grid_cube_near m k x z cx hz i) wm)).
    pose (c := grid_centre m k). pose proof (near c (grid_centre_cube m k)) as nc.
    assert (inW : subset (grid_cube m k) W).
    { intros z hz.
      assert (p : x + (z - x) = z)
        by (apply path_forall; intro i; change (x i + (z i - x i) = z i); ring_paths).
      rewrite <- p. apply h4. apply h4'. intros i. exact (Rle_trans _ _ _ (near z hz i) l4). }
    pose proof (hW _ (inW c (grid_centre_cube m k))) as uc.
    refine ((inW, _), _).
    - intros y hy i j. fold c.
      rewrite <- (ap (fun A => A i j) (snd (jacobian_inverse U V g h Dg Dh c uc))).
      assert (e : matrix_mult (Dh (g c)) (Dg y) i j - matrix_mult (Dh (g c)) (Dg c) i j
                  = sum_fin n (fun l => Dh (g c) i l * (Dg y l j - Dg c l j))).
      { unfold matrix_mult. rewrite sum_fin_minus. apply ap. apply path_forall; intro l.
        ring_paths. }
      rewrite e. refine (Rle_trans _ _ _ (Rabs_sum_fin_le _ _) _).
      assert (b : forall l, Rabs (Dh (g c) i l * (Dg y l j - Dg c l j))
                            ≤ (Rabs (Bx i l) + 1) * (s + s)).
      { intros l. apply Rabs_mult_le.
        - pose proof (h1 i c (fun q => Rle_trans _ _ _ (nc q) l1) l) as q.
          pose proof (Rabs_triang (Dh (g c) i l - Bx i l) (Bx i l)) as tr.
          assert (ee : Dh (g c) i l - Bx i l + Bx i l = Dh (g c) i l) by ring_paths.
          rewrite ee in tr. linarith.
        - pose proof (h2 l y (fun q => Rle_trans _ _ _ (near y hy q) l2) j) as q1.
          pose proof (h2 l c (fun q => Rle_trans _ _ _ (nc q) l2) j) as q2.
          rewrite Rabs_minus_sym in q2.
          pose proof (Rabs_triang (Dg y l j - Dg x l j) (Dg x l j - Dg c l j)) as tr.
          assert (ee : Dg y l j - Dg x l j + (Dg x l j - Dg c l j) = Dg y l j - Dg c l j)
            by ring_paths.
          rewrite ee in tr. linarith. }
      refine (Rle_trans _ _ _ (sum_fin_le _ _ _ b) _).
      rewrite <- (sum_fin_mult_r (s + s)).
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ (sum_fin_term_le _ _ pr i)) _).
      + pose proof (Rlt_le_incl _ _ ps). linarith.
      + assert (ee : (N + 1) * (s + s) = eta)
          by (unfold s; field_paths; exact (Rlt_Req_neq' _ pN1)).
        assert (ff : N * (s + s) ≤ (N + 1) * (s + s)).
        { pose proof (Rlt_le_incl _ _ ps). assert (gg : (N + 1) * (s + s) = N * (s + s) + (s + s))
            by ring_paths. linarith. }
        fold N. linarith.
    - intros y hy. fold c.
      pose proof (h3 c (fun q => Rle_trans _ _ _ (nc q) l3) (inr tt)) as qc.
      pose proof (h3 y (fun q => Rle_trans _ _ _ (near y hy q) l3) (inr tt)) as qy.
      pose proof (Rabs_triang_inv (det (Dg c)) (det (Dg x))) as tc.
      pose proof (Rabs_triang_inv (det (Dg x)) (det (Dg y))) as ty.
      rewrite Rabs_minus_sym in ty.
      change (Rabs (det (Dg (grid_centre m (cell_index m x))))) with (Rabs (det (Dg c))).
      change (Rabs (det (Dg x))) with D in tc, ty.
      assert (t1 : t ≤ 1) by exact (Rmin_l _ _). assert (te : t ≤ eps) by exact (Rmin_r _ _).
      assert (hs : s' + s' + s' + s' = t * D)
        by (pose proof (Rhalf_sum (t * D / 2)); pose proof (Rhalf_sum (t * D)); unfold s'; linarith).
      assert (lo : D - s' ≤ Rabs (det (Dg y))) by linarith.
      assert (p0 : 0 ≤ D - s').
      { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ pD) t1). linarith. }
      assert (m1' : (1 + t) * (D - s') ≤ (1 + eps) * Rabs (det (Dg y))).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ p0 (_ : 1 + t ≤ 1 + eps)) _).
        - linarith.
        - apply Rmult_le_compat_l; [pose proof (Rlt_le_incl _ _ pe); pose proof Rlt_0_1; linarith|].
          exact lo. }
      assert (m2 : t * s' ≤ 1 * s') by exact (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ ps') t1).
      assert (ee : (1 + t) * (D - s') = D - s' + t * D - t * s') by ring_paths.
      assert (e1 : 1 * s' = s') by ring_paths.
      linarith.
  Qed.

End Diffeo.
