(** Images of sets under a matrix on [R]ⁿ. For an invertible [A] with
    inverse [B], the image [A E] of a Borel set [E] is the preimage of
    [E] under [B], so Borel ([measurable_image_invertible]). For a
    singular [T], [det T = 0], the image [T E] of any set lies in a
    hyperplane [{y | a · y = 0}] with [a ≠ 0]: [a] is a non-zero vector
    of the kernel of the transpose, so [a · T x = Tᵀ a · x = 0]
    ([singular_hyperplane]); and every hyperplane [{y | a · y = c}]
    with [a ≠ 0] is [λⁿ]-null ([lebesgue_vec_hyperplane], [affine_hyperplane]). The last is
    proved by induction on [n]: when the last coefficient of [a] is not
    [0], each line along the last coordinate meets the hyperplane in
    one point; when it is [0], each section along the last coordinate
    is a hyperplane of [R]ⁿ⁻¹, null by induction.

    Original, after Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; preliminary version),
    Exercise 1.2.21, p. 41: the image [T(E)] is measurable, and for
    [det T = 0] its measure [|det T| m(E)] is [0]. Here [E] is Borel
    where Tao's is Lebesgue measurable, and for singular [T] the image
    is shown to lie in a Borel null set, not to be measurable itself;
    the Lebesgue measurable case needs the completion of [λⁿ].
    Under [Univalence], [ExcludedMiddle] and [HasTrChoice 0 nat].

    Contents:
    1. Images under an invertible matrix
    2. Hyperplanes are null
    3. Images under a singular matrix

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Fin Notations Subsets Projective Ring Field CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Order.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.LinearAlgebra Require Import Determinant LinearMap KernelNonzero DotProduct.
From Quince.Topology Require Import CompactBox Compact.
From Quince.Measure Require Import SigmaAlgebra Borel ExtendedReal
  MeasurableExtended Integral LebesgueBorel LebesgueIntervals VecSigma LebesgueVec
  IteratedVec LinearChange SimpleIntegral IteratedIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Images under an invertible matrix *)

(** [A E = B⁻¹(E)] for [B] the inverse of [A]. *)
Lemma image_matrix_inverse `{ua : Univalence} {n : nat} (A B : matrix (R := R) n n)
  (inv : matrix_inverse A B) (E : (Fin n -> R) -> HProp)
  : subset_image (matrix_apply A) E = preimage (matrix_apply B) E.
Proof.
  apply path_subset; intros y.
  - refine (Trunc_rec _). intros [x [ex p]]. destruct p.
    refine (transport E _ ex).
    refine ((matrix_apply_identity x)^ @ _).
    rewrite <- (snd inv). exact (matrix_apply_mult B A x).
  - intros ey. refine (tr (matrix_apply B y; (ey, _))).
    refine ((matrix_apply_mult A B y)^ @ _).
    rewrite (fst inv). exact (matrix_apply_identity y).
Qed.

(** Tao's Exercise 1.2.21, the measurability of [T(E)], for invertible
    [T] and Borel [E]. *)
Theorem measurable_image_invertible `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
  : is_measurable (subset_image (matrix_apply A) E).
Proof.
  rewrite (image_matrix_inverse A B inv E).
  exact (measurable_matrix_apply n B E mE).
Qed.

(** * 2. Hyperplanes are null *)

(** The hyperplane [{x | a · x = c}]. *)
Definition affine_hyperplane `{ua : Univalence}
    (n : nat) (a : Fin n -> R) (c : R) : (Fin n -> R) -> HProp
  := fun x => Build_HProp (dot a x = c).

Example affine_hyperplane_at `{ua : Univalence} (n : nat) (a : Fin n -> R) (c : R) (x : Fin n -> R)
  : affine_hyperplane n a c x = Build_HProp (sum_fin n (fun l => a l * x l) = c)
  := idpath.

Lemma measurable_affine_hyperplane `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (a : Fin n -> R)
  (c : R)
  : is_measurable (affine_hyperplane n a c).
Proof. exact (measurable_linear_form n a (point c) (measurable_point c)). Qed.

Section Hyperplanes.

  Context `{HasTrChoice 0 nat}.

  (** A non-zero last coefficient: each line along the last coordinate
      meets the hyperplane in one point. *)
  Lemma lebesgue_vec_hyperplane_last `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a : Fin n.+1 -> R) (c : R)
    (h : a (inr tt) <> 0)
    : lebesgue_vec n.+1 (affine_hyperplane n.+1 a c) = 0.
  Proof.
    pose proof (ismeasure_lebesgue_vec n.+1).
    pose proof (measurable_indicator _ (measurable_affine_hyperplane n.+1 a c)).
    rewrite <- (lintegral_indicator_one _ _ (measurable_affine_hyperplane n.+1 a c)).
    rewrite lintegral_lebesgue_vec_S; [| exact X0].
    transitivity (lintegral (lebesgue_vec n) (fun _ => 0)); [| exact (lintegral_zero _)].
    apply ap, path_forall. intros y.
    pose (t0 := (c - dot (fun k => a (inl k)) y) / a (inr tt)).
    assert (p : (fun t => affine_hyperplane n.+1 a c (vec_snoc (y, t))) = point t0).
    { apply path_subset; intros t; cbn; unfold t0, dot.
      - intros e. destruct e. cfield_paths. exact (h).
      - intros e. destruct e^. cfield_paths. exact (h). }
    change (lintegral lebesgue
              (indicator (fun t => affine_hyperplane n.+1 a c (vec_snoc (y, t)))) = 0).
    rewrite p, (lintegral_indicator_one _ _ (measurable_point t0)).
    exact (lebesgue_point t0).
  Qed.

  (** A zero last coefficient: each section along the last coordinate is
      the hyperplane of the other coefficients. *)
  Lemma lebesgue_vec_hyperplane_init `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a : Fin n.+1 -> R) (c : R) (h : a (inr tt) = 0)
    (hn : lebesgue_vec n (affine_hyperplane n (fun k => a (inl k)) c) = 0)
    : lebesgue_vec n.+1 (affine_hyperplane n.+1 a c) = 0.
  Proof.
    rewrite (lebesgue_vec_sections n _ (measurable_affine_hyperplane n.+1 a c)).
    assert (p : forall t, (fun y => affine_hyperplane n.+1 a c (vec_snoc (y, t)))
                          = affine_hyperplane n (fun k => a (inl k)) c).
    { intros t. apply path_subset; intros y; cbn; unfold dot; rewrite h.
      - intros e. refine (_ @ e). cring_paths.
      - intros e. refine (_ @ e). cring_paths. }
    transitivity (lintegral lebesgue (fun _ : R => 0)).
    - apply ap, path_forall. intros t. rewrite p. exact hn.
    - exact (lintegral_zero _).
  Qed.

  Theorem lebesgue_vec_hyperplane `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a : Fin n -> R) (c : R)
    (ha : merely {l : Fin n & a l <> 0})
    : lebesgue_vec n (affine_hyperplane n a c) = 0.
  Proof.
    induction n as [| n IH].
    - strip_truncations. destruct ha as [[] _].
    - destruct (LEM (a (inr tt) = 0) _) as [h | h].
      + apply (lebesgue_vec_hyperplane_init n a c h). apply IH.
        strip_truncations. destruct ha as [[l | []] hl].
        * exact (tr (l; hl)).
        * destruct (hl h).
      + exact (lebesgue_vec_hyperplane_last n a c h).
  Qed.

End Hyperplanes.

(** * 3. Images under a singular matrix *)

Lemma nonzero_coord `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (n : nat) (v : Fin n -> R) (hv : v <> 0)
  : merely {l : Fin n & v l <> 0}.
Proof.
  destruct (LEM (merely {l : Fin n & v l <> 0}) _) as [w | w]; [exact w |].
  refine (Empty_rec (hv (path_forall _ _ _))). intros l.
  destruct (R_decpaths (v l) 0) as [e | e]; [exact e |].
  destruct (w (tr (l; e))).
Qed.

(** A singular [T] maps into the hyperplane [a · y = 0] of a non-zero
    vector [a] of the kernel of [Tᵀ]. *)
Lemma singular_hyperplane `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (n : nat) (T : matrix (R := R) n n)
  (d : det T = 0)
  : {a : Fin n -> R
     & prod (merely {l : Fin n & a l <> 0}) (forall x, affine_hyperplane n a 0 (matrix_apply T x))}.
Proof.
  assert (dt : @det _ R _ _ _ _ _ (@decfield_cring R _ _ _ _ _ _ R_decfield) n
                 (matrix_transpose T) = 0).
  { refine (_ @ det_transpose T @ d).
    apply (ap (fun r => @det _ R _ _ _ _ _ r n (matrix_transpose T))).
    exact (path_ishprop _ _). }
  destruct (det_zero_kernel (DecidablePaths0 := R_decpaths) _ dt) as [v [kv nv]].
  refine (v; (nonzero_coord n v nv, fun x => _)).
  change (dot v (matrix_apply T x) = 0).
  rewrite <- dot_transpose_apply, kv. exact (dot_zero_l x).
Qed.

(** Tao's Exercise 1.2.21 for [det T = 0]: the image [T(E)] of any set
    lies in a measurable [λⁿ]-null set. *)
Theorem lebesgue_vec_singular_image `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
  (n : nat) (T : matrix (R := R) n n) (d : det T = 0)
  : {N : (Fin n -> R) -> HProp
     & prod (prod (is_measurable N) (lebesgue_vec n N = 0))
         (forall E : (Fin n -> R) -> HProp, subset (subset_image (matrix_apply T) E) N)}.
Proof.
  destruct (singular_hyperplane n T d) as [a [ha ta]].
  refine (affine_hyperplane n a 0;
          ((measurable_affine_hyperplane n a 0, lebesgue_vec_hyperplane n a 0 ha), _)).
  intros E y. refine (Trunc_rec _). intros [x [_ p]]. destruct p. exact (ta x).
Qed.
