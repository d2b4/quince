(** C¹ diffeomorphisms between open subsets of [Rⁿ], and the first
    steps of the change of variables for Lebesgue measure. [IsC1DiffeoOn
    U V g h Dg Dh] says that [U] and [V] are open, that [g] maps [U] into
    [V] and [h] maps [V] into [U], inverse to each other there, and that
    both have derivatives [matrix_apply (Dg x)], [matrix_apply (Dh y)]
    whose matrices have continuous rows.

    The Jacobians are inverse ([det_jacobian_inverse]): on [U], [h ∘ g]
    is the identity near [x], so the chain rule and the uniqueness of the
    derivative give [Dh (g x) · Dg x = I]. The image [g(E)] of a set is
    never formed; it is [V ⊓ preimage h E], measurable for every
    measurable [E] ([measurable_diffeo_image]): [h] extended by [0] off
    [V] ([diffeo_ext], under [ExcludedMiddle]) is measurable, because the
    part of a coordinate's preimage of an open set inside [V] is open
    (Analysis/OpenSubsets's [isopenvec_preimage]) and open sets are
    measurable (Measure/VecGrid's [measurable_vec_open], through
    Topology/EuclideanCompact's comparison of the open sets).

    The cube estimate ([cube_image_le]) is Lebl's: on a cube [Q] of
    half-side [r] about [c] inside [U], with [B] the inverse of [Dg c] and
    every entry of [B · Dg y - I] at most [η] on [Q], the increment bound
    on a box (Analysis/PartialIncrement's [partial_increment]) puts each
    coordinate of [B ∘ g] within [r (1 + η n)] of its value at [c], so
    [g(Q)] lies in [B]'s preimage of a cube, and
    [λ(g(Q)) ≤ |det Dg c| (1 + η n)ⁿ λ(Q)] by Measure/LinearElementary's
    [lebesgue_vec_linear_image]. No mean value theorem in normed spaces is
    needed. Examples: the identity is a C¹ diffeomorphism of [Rⁿ], with
    its Jacobian identity; a cube ([centred_cube]) unfolds to its box;
    [diffeo_ext] is [h] on [V].

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7: Theorem 10.7.2 (p. 134) and the cube estimate in its proof
    (pp. 135–136), there for the Riemann integral; and Sjamaar,
    *Manifolds and Differential Forms*, revised 2017 edition, Theorem B.9
    (p. 151), for C¹ diffeomorphisms between open sets.

    Contents:
    1. C¹ diffeomorphisms between open sets
    2. The Jacobian identity
    3. Measurability of images
    4. The cube estimate
    5. Examples

    Layer: Differential.
    Dependencies: Measure SigmaAlgebra, MeasurableMap, Borel,
    ExtendedReal, ExtendedSeries, ExtendedArith, Measure, VecSigma,
    VecGrid, LebesgueVec, LinearChange, LinearElementary; Topology Space,
    Metric, RealMetric, SupMetric, CompactBox, EuclideanCompact; Analysis
    FrechetDerivative, DirectionalDerivative, VecChainRule, OpenVec,
    PartialIncrement, OpenSubsets, ContinuityVec; LinearAlgebra
    DotProduct, Determinant, DetMult, DetInvertible, LinearMap, PermSum,
    DetMap, SymmetricIdempotent; Algebra ModuleHom, FreeModule, Matrix,
    MatrixRing; Combinatorics ListSum, FiniteSumRing; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    Dist, Pow; Hierarchy Fin, Operations, Notations, Orders, OrderedRing,
    OrderedField, Subsets, HPropLattice, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders OrderedRing OrderedField
  Subsets HPropLattice Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import ModuleHom FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct Determinant DetMult DetInvertible LinearMap
  PermSum DetMap SymmetricIdempotent.
From Quince.Analysis Require Import FrechetDerivative DirectionalDerivative VecChainRule OpenVec
  PartialIncrement OpenSubsets ContinuityVec.
From Quince.Topology Require Import Space Metric RealMetric SupMetric CompactBox EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith Measure VecSigma VecGrid LebesgueVec LinearChange LinearElementary.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. C¹ diffeomorphisms between open sets *)

Class IsC1DiffeoOn `{Funext} {n : nat} (U V : fvec (R := R) n -> HProp)
  (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) := {
  diffeo_open_dom : IsOpenVec U ;
  diffeo_open_cod : IsOpenVec V ;
  diffeo_maps_to : MapsInto U V g ;
  diffeo_maps_from : MapsInto V U h ;
  diffeo_hg : forall x, U x -> h (g x) = x ;
  diffeo_gh : forall y, V y -> g (h y) = y ;
  diffeo_deriv_g : forall x, U x -> HasDerivativeAt g x (matrix_apply (Dg x)) ;
  diffeo_deriv_h : forall y, V y -> HasDerivativeAt h y (matrix_apply (Dh y)) ;
  diffeo_cont_g : forall x, U x -> forall i, continuous_at_vec (fun z => Dg z i) x ;
  diffeo_cont_h : forall y, V y -> forall i, continuous_at_vec (fun z => Dh z i) y }.

Section Diffeo.

  Context `{Univalence} `{ExcludedMiddle} {n : nat} (U V : fvec (R := R) n -> HProp)
    (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
    `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 2. The Jacobian identity *)

  Lemma det_jacobian_inverse (x : fvec n) (u : U x) : det (Dg x) * det (Dh (g x)) = 1.
  Proof.
    pose proof (deriv_compose g h x _ _ (diffeo_deriv_g x u)
                  (diffeo_deriv_h (g x) (diffeo_maps_to x u))) as hc.
    pose proof (transport idmap (isopenvec_at U) diffeo_open_dom x u) as b.
    strip_truncations. destruct b as [r [pr hr]].
    assert (hloc : forall k, dot k k < r -> h (g (x + k)) = idmap (x + k))
      by (intros k kk; exact (diffeo_hg _ (hr k kk))).
    pose proof (deriv_unique idmap x _ _ (hasderivativeat_local _ idmap x _ r pr hloc hc)
                  (@deriv_linear _ n n idmap ismodulehom_idmap x)) as p.
    assert (q : matrix_mult (Dh (g x)) (Dg x) = identity_matrix n).
    { apply matrix_ext_apply. intros v. rewrite matrix_apply_mult, matrix_apply_identity.
      exact (ap10 p v). }
    rewrite Rmult_comm. exact (det_right_inverse _ _ q).
  Qed.

  (** * 3. Measurability of images *)

  Lemma measurable_vec_isopen (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : is_measurable W.
  Proof.
    exact (measurable_vec_open n W (snd (open_sup_iff_inner W) (fst (isopenvec_iff_open W) oW))).
  Qed.

  Lemma isopenvec_cylinder (i : Fin n) (O : R -> HProp) (oO : is_open O)
    : IsOpenVec (fun z : fvec (R := R) n => O (z i)).
  Proof.
    apply (snd (isopenvec_iff_open _)). apply (fst (open_sup_iff_inner _)).
    apply (snd (open_metric_iff sup_dist _)). intros y oy.
    refine (Trunc_functor (-1) _ (fst (open_metric_iff Rdist O) oO (y i) oy)).
    intros [e [pe se]]. refine (e; (pe, _)). intros z hz. apply se.
    exact (Rle_lt_trans _ _ _ (coord_le_sup_dist y z i) hz).
  Qed.

  Lemma isopenvec_diffeo_preimage (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : IsOpenVec (V ⊓ preimage h W).
  Proof.
    exact (isopenvec_preimage V W h diffeo_open_cod oW
             (fun y v => deriv_continuous _ _ _ (diffeo_deriv_h y v))).
  Qed.

  Definition diffeo_ext (y : fvec (R := R) n) : fvec (R := R) n
    := match LEM (V y) _ with inl _ => h y | inr _ => 0 end.

  Lemma measurable_diffeo_ext : IsMeasurableMap diffeo_ext.
  Proof.
    apply measurable_into_vec. intros i.
    refine (measurable_into_generated _ _ _). intros O oO.
    pose proof (measurable_vec_isopen _ (isopenvec_diffeo_preimage _ (isopenvec_cylinder i O oO)))
      as mW.
    destruct (LEM (O 0) _) as [o0 | no0].
    - refine (measurable_ext _ _ _ _
                (measurable_join _ _ mW
                   (measurable_compl _ (measurable_vec_isopen V diffeo_open_cod)))).
      + intros y w. strip_truncations. unfold preimage, diffeo_ext.
        destruct w as [[v hw] | nv].
        * destruct (LEM (V y) _) as [v' | nv]; [exact hw | exact (Empty_rec (nv v))].
        * destruct (LEM (V y) _) as [v' | nv']; [exact (Empty_rec (nv v')) | exact o0].
      + intros y w. unfold preimage, diffeo_ext in w. destruct (LEM (V y) _) as [v | nv].
        * exact (tr (inl (v, w))).
        * exact (tr (inr nv)).
    - refine (measurable_ext _ _ _ _ mW).
      + intros y [v hw]. unfold preimage, diffeo_ext.
        destruct (LEM (V y) _) as [v' | nv]; [exact hw | exact (Empty_rec (nv v))].
      + intros y w. unfold preimage, diffeo_ext in w. destruct (LEM (V y) _) as [v | nv].
        * exact (v, w).
        * exact (Empty_rec (no0 w)).
  Qed.

  Theorem measurable_diffeo_image (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
    : is_measurable (V ⊓ preimage h E).
  Proof.
    refine (measurable_ext (V ⊓ preimage diffeo_ext E) _ _ _
              (measurable_meet _ _ (measurable_vec_isopen V diffeo_open_cod)
                 (measurable_diffeo_ext E mE))).
    - intros y [v e]. refine (v, _). unfold preimage, diffeo_ext in e.
      destruct (LEM (V y) _) as [v' | nv]; [exact e | exact (Empty_rec (nv v))].
    - intros y [v e]. refine (v, _). unfold preimage, diffeo_ext.
      destruct (LEM (V y) _) as [v' | nv]; [exact e | exact (Empty_rec (nv v))].
  Qed.

  (** * 4. The cube estimate *)

  Lemma rpartial_linear_compose (B : matrix (R := R) n n) (z : fvec (R := R) n) (u : U z)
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


  Definition centred_cube (c : fvec (R := R) n) (r : R) : fvec (R := R) n -> HProp
    := vec_box (fun i => c i - r) (fun i => c i + r).

  Lemma centred_cube_iff (c y : fvec (R := R) n) (r : R)
    : centred_cube c r y <-> forall i, Rabs (y i - c i) ≤ r.
  Proof.
    split.
    - intros hy i. destruct (hy i) as [a b]. apply Rabs_le; linarith.
    - intros hy i. pose proof (Rle_abs (y i - c i)). pose proof (Rle_abs (- (y i - c i))).
      rewrite Rabs_Ropp in *. pose proof (hy i). split; linarith.
  Qed.

  Lemma cube_increment (c : fvec (R := R) n) (r eta : R) (he : 0 ≤ eta)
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
                  (fun z hz j => rpartial_linear_compose B z (hQ z (inQ z hz)) i j)
                  (fun z hz j => hb z (inQ z hz) i j)) as e.
    assert (p1 : c + (y - c) = y)
      by (apply path_forall; intro j; change (c j + (y j - c j) = y j); ring_paths).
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
                = matrix_apply B (g y) i - matrix_apply B (g c) i) by ring_paths.
    rewrite q in t. linarith.
  Qed.

  (** Lebl's estimate: if [B] inverts [Dg c] and every entry of
      [B · Dg y - I] is at most [η] on the cube, then [B ∘ g] maps the
      cube of half-side [r] into the cube about [B (g c)] of half-side
      [r (1 + η n)], so its image under [g] has measure at most
      [|det Dg c| (1 + η n)ⁿ] times the cube's. *)
  Theorem cube_image_le `{HasTrChoice 0 nat} (c : fvec (R := R) n) (r : R) (pr : 0 ≤ r)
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
      pose proof (cube_increment c r eta he hQ B hb (h y) hy i) as e.
      rewrite (diffeo_gh y v) in e. exact e. }
    pose proof (of_nat_nonneg (A := R) n) as hn.
    assert (pr' : 0 ≤ r').
    { pose proof (Rmult_le_pos _ _ he (Rmult_le_pos _ _ hn pr)). unfold r'. linarith. }
    refine (transport (fun t => _ ≤ t) _
              (emeasure_mono (lebesgue_vec n) _ _
                 (measurable_diffeo_image _ (measurable_vec_box n _ _))
                 (measurable_matrix_apply n B _ (measurable_vec_box n _ _)) incl)).
    unfold centred_cube.
    rewrite (lebesgue_vec_linear_image n (Dg c) B inv _ (measurable_vec_box n _ _)).
    rewrite !lebesgue_vec_box.
    - assert (hp : 0 ≤ 1 + eta * of_nat n) by (pose proof (Rmult_le_pos _ _ he hn); linarith).
      rewrite (of_real_mult_nonneg _ _ (Rabs_pos _)).
      rewrite (of_real_mult_nonneg _ _ (Rmult_le_pos _ _ (Rabs_pos _) (pow_le _ n hp))).
      apply ap.
      assert (e : forall i, c' i + r' - (c' i - r') = (1 + eta * of_nat n) * (c i + r - (c i - r)))
        by (intros i; unfold r'; ring_paths).
      rewrite (prod_fin_ext n _ _ e), prod_fin_scale. unfold pow. ring_paths.
    - intros i. linarith.
    - intros i. linarith.
  Qed.

End Diffeo.

(** * 5. Examples *)

Definition isc1diffeoon_idmap `{Funext} (n : nat)
  : IsC1DiffeoOn (n := n) (fun _ => Build_HProp Unit) (fun _ => Build_HProp Unit) idmap idmap
      (fun _ => identity_matrix n) (fun _ => identity_matrix n).
Proof.
  assert (d : forall x : fvec (R := R) n,
             HasDerivativeAt idmap x (matrix_apply (identity_matrix n))).
  { intros x. rewrite (path_forall _ _ (@matrix_apply_identity R _ _ _ _ _ _ _ n)).
    exact (@deriv_linear _ n n idmap ismodulehom_idmap x). }
  exact (Build_IsC1DiffeoOn _ _ _ _ _ _ _ _ isopenvec_full isopenvec_full
           (fun _ _ => tt) (fun _ _ => tt) (fun _ _ => idpath) (fun _ _ => idpath)
           (fun x _ => d x) (fun x _ => d x)
           (fun x _ i => continuous_at_vec_const _ x) (fun x _ i => continuous_at_vec_const _ x)).
Qed.

Example det_jacobian_idmap `{Univalence} (n : nat) (x : fvec (R := R) n)
  : det (identity_matrix (R := R) n) * det (identity_matrix n) = 1
  := det_jacobian_inverse _ _ idmap idmap _ _ (IsC1DiffeoOn0 := isc1diffeoon_idmap n) x tt.

Example centred_cube_at `{Univalence} {n : nat} (c y : fvec (R := R) n) (r : R)
  : centred_cube c r y = Build_HProp (forall i, (c i - r ≤ y i) * (y i ≤ c i + r)) := idpath.

Example diffeo_ext_in `{Univalence} `{ExcludedMiddle} {n : nat} (V : fvec (R := R) n -> HProp)
  (h : fvec n -> fvec n) (y : fvec n) (v : V y)
  : diffeo_ext V h y = h y.
Proof.
  unfold diffeo_ext. destruct (LEM (V y) _) as [v' | nv]; [reflexivity | exact (Empty_rec (nv v))].
Qed.
