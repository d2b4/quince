(** The good cells of one grid level, for the change of variables of a
    C¹ diffeomorphism ([Differential/C1Diffeo]'s
    [IsC1DiffeoOn U V g h Dg Dh]). The good cells
    (Differential/DiffeoGrid's [grid_good]) of level [m] are listed along
    Measure/VecGrid's [vec_index], each kept only at its code
    ([cell_code]) so that the kept cells are disjoint ([good_cell],
    [good_cell_unique]). Lebl's estimate on each
    ([good_cell_image_le]) is the factor [(1 + η n)ⁿ (1 + ε)] times the
    integral of a simple function ([cell_step]); at a point at most one
    of these is nonzero, and it is below [1_W |det Dg|]
    ([sum_cell_step_le]). Countable subadditivity then bounds the image
    of the union of the good cells by the factor times [∫ 1_W |det Dg|]
    ([good_union_image_le]). Examples: a code lists its index vector; a
    step unfolded.

    Original, following Lebl, *Basic Analysis II*, version 6.3, section
    10.7, the proof of Theorem 10.7.2 (pp. 135–137), which sums the
    bounds on finitely many small rectangles on p. 137.

    Contents:
    1. Sums with one nonzero term
    2. The good cells of one level
    3. Their union
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Fin Operations Notations Orders OrderedRing OrderedField
  Subsets HPropLattice CompleteLattice RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith
  Measure MeasureLimits MeasureSum SimpleIntegral SimpleRep Integral WithDensity VecSigma VecGrid
  LebesgueVec HalfOpenBox.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DiffeoGrid.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Sums with one nonzero term *)

(** A sum of terms all zero but the [j0]-th is at most that term. *)
Lemma sum_range_single_le `{ua : Univalence} `{Funext} (u : nat -> ennreal) (j0 : nat)
  (hu : forall j, j <> j0 -> u j = 0) (N : nat)
  : ((N <= j0)%nat -> sum_range u N = 0) * (sum_range u N ≤ u j0).
Proof.
  induction N as [| N [IH1 IH2]].
  - exact (fun _ => idpath, zero_le _).
  - change (sum_range u (S N)) with (sum_range u N + u N).
    destruct (dec_paths N j0) as [e | ne].
    + destruct e. rewrite (IH1 (leq_refl _)), ennreal_plus_zero_l.
      refine (fun l => Empty_rec (lt_irrefl N l), reflexivity _).
    + rewrite (hu N ne), ennreal_plus_zero_r.
      exact (fun l => IH1 (leq_trans (leq_succ_r (leq_refl N)) l), IH2).
Qed.

Section Open.

  Context `{HasTrChoice 0 nat} {n : nat} (U V : fvec (R := R) n -> HProp)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n).

  (** * 2. The good cells of one level *)

  Definition cell_code (k : Fin n -> nat) : nat := (vec_index_onto n k).1.

  Lemma vec_index_cell_code `{ua : Univalence} (k : Fin n -> nat) : vec_index n (cell_code k) = k.
  Proof. apply path_forall. exact (vec_index_onto n k).2. Qed.

  (** The [j]-th good cell of level [m]: the cell of [vec_index n j] when
      [j] is its code and it is good, else empty. *)
  Definition good_cell `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : fvec (R := R) n -> fvec n) (W : fvec (R := R) n -> HProp) (eta eps : R) (m j : nat)
    : fvec (R := R) n -> HProp
    := fun y => Build_HProp ((grid_cell m (vec_index n j) y * (cell_code (vec_index n j) = j))
                             * merely (grid_good g Dg Dh W eta eps m (vec_index n j)))%type.

  (** Two good cells of one level that meet are the same. *)
  Lemma good_cell_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : fvec (R := R) n -> fvec n) (W : fvec (R := R) n -> HProp) (eta eps : R) (m j j' : nat)
    (y : fvec (R := R) n) (p : good_cell g W eta eps m j y) (q : good_cell g W eta eps m j' y)
    : j = j'.
  Proof.
    destruct p as [[p1 p2] _], q as [[q1 q2] _].
    assert (e : vec_index n j = vec_index n j').
    { apply path_forall. intros i.
      exact ((grid_cell_unique m _ y p1 i)^ @ grid_cell_unique m _ y q1 i). }
    exact (p2^ @ ap cell_code e @ q2).
  Qed.

  Lemma measurable_good_cell `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : fvec (R := R) n -> fvec n) (W : fvec (R := R) n -> HProp) (eta eps : R) (m j : nat)
    : is_measurable (good_cell g W eta eps m j).
  Proof.
    destruct (LEM (Build_HProp ((cell_code (vec_index n j) = j)
                                * merely (grid_good g Dg Dh W eta eps m (vec_index n j)))%type) _)
      as [[c gd] | ne].
    - refine (measurable_ext _ _ _ _ (measurable_vec_ico_box n _ _)).
      + intros y hy. exact ((hy, c), gd).
      + intros y [[hy _] _]. exact hy.
    - refine (measurable_ext ⊥ _ _ _ measurable_bot).
      + intros y [].
      + intros y [[_ c] gd]. exact (ne (c, gd)).
  Qed.

  (** [|det Dg c| / (1 + ε)] at the cell's centre. *)
  Definition cell_weight `{lem : ExcludedMiddle} `{ua : Univalence}
      (eps : R) (pe : 0 ≤ eps) (m j : nat) : nonneg_real
    := (Rabs (det (Dg (grid_centre m (vec_index n j)))) / (1 + eps);
        Rmult_le_pos _ _ (Rabs_pos _)
          (Rlt_le_incl _ _ (Rinv_pos _ (Rlt_le_trans _ _ _ Rlt_0_1 (Rle_plus_nonneg 1 eps pe))))).

  (** The simple function of weight [cell_weight] on the [j]-th good cell. *)
  Definition cell_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : fvec (R := R) n -> fvec n)
      (W : fvec (R := R) n -> HProp) (eta eps : R) (pe : 0 ≤ eps) (m j : nat)
    : fvec (R := R) n -> ennreal
    := srep_value ((cell_weight eps pe m j, (good_cell g) W eta eps m j) :: nil).

  (** Lebl's estimate on the [j]-th good cell. *)
  Lemma good_cell_image_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (W : fvec (R := R) n -> HProp) (hW : subset W U) (eta eps : R)
    (he : 0 ≤ eta) (pe : 0 ≤ eps) (m j : nat)
    : lebesgue_vec n (V ⊓ preimage h (good_cell g W eta eps m j))
      ≤ of_real (pow (1 + eta * of_nat n) n * (1 + eps))
        * lintegral (lebesgue_vec n) (cell_step g W eta eps pe m j).
  Proof.
    unfold cell_step. rewrite (lintegral_indicator _ _ _ (measurable_good_cell g W eta eps m j)).
    destruct (LEM (Build_HProp ((cell_code (vec_index n j) = j)
                                * merely (grid_good g Dg Dh W eta eps m (vec_index n j)))%type) _)
      as [[c gd] | ne].
    - assert (e : good_cell g W eta eps m j = grid_cell m (vec_index n j)).
      { apply path_subset.
        - intros y [[hy _] _]. exact hy.
        - intros y hy. exact ((hy, c), gd). }
      rewrite e. strip_truncations.
      refine (transitivity (grid_cell_image_le U V g h Dg Dh W hW eta eps he pe m _ gd) _).
      rewrite e. apply ennreal_mult_le_compat_l. apply ennreal_mult_le_compat_r.
      change (inl (cell_weight eps pe m j)) with (fin _ (cell_weight eps pe m j).2).
      rewrite <- of_real_fin. reflexivity.
    - refine (transitivity (emeasure_mono (lebesgue_vec n) _ ⊥
                              (measurable_diffeo_image U V g h Dg Dh _
                                 (measurable_good_cell g W eta eps m j))
                              measurable_bot _) _).
      + intros y [_ [[_ c] gd]]. exact (ne (c, gd)).
      + rewrite emeasure_bot. exact (zero_le _).
  Qed.

  (** At a point, the steps of a level sum to at most [1_W |det Dg|]. *)
  Lemma sum_cell_step_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : fvec (R := R) n -> fvec n) (W : fvec (R := R) n -> HProp) (eta eps : R) (pe : 0 ≤ eps)
    (m N : nat) (y : fvec (R := R) n)
    : sum_range (fun j => (cell_step g) W eta eps pe m j y) N
      ≤ indicator W y * of_real (Rabs (det (Dg y))).
  Proof.
    assert (step : forall j, (cell_step g) W eta eps pe m j y
                             = inl (cell_weight eps pe m j) * indicator (good_cell g W eta eps m j) y)
      by (intros j; exact (ennreal_plus_zero_r _)).
    destruct (LEM (merely {j : nat & (good_cell g) W eta eps m j y}) _) as [w | nw].
    - strip_truncations. destruct w as [j0 hj0].
      assert (hu : forall j, j <> j0 -> (cell_step g) W eta eps pe m j y = 0).
      { intros j ne. rewrite step, indicator_out; [exact (ennreal_mult_zero_r _)|].
        intros hj. exact (ne (good_cell_unique g W eta eps m j j0 y hj hj0)). }
      refine (transitivity (snd (sum_range_single_le _ j0 hu N)) _).
      rewrite step, (indicator_in _ _ hj0), ennreal_mult_one_r.
      destruct hj0 as [[hy _] gd]. strip_truncations.
      rewrite (indicator_in W y (fst (fst gd) y (grid_cell_cube m _ y hy))), ennreal_mult_one_l.
      change (inl (cell_weight eps pe m j0)) with (fin _ (cell_weight eps pe m j0).2).
      rewrite <- of_real_fin. apply of_real_le.
      exact (grid_good_det g Dg Dh W eta eps pe m _ gd y hy).
    - assert (hu : forall j, j <> 0%nat -> (cell_step g) W eta eps pe m j y = 0).
      { intros j _. rewrite step, indicator_out; [exact (ennreal_mult_zero_r _)|].
        intros hj. exact (nw (tr (j; hj))). }
      refine (transitivity (snd (sum_range_single_le _ 0 hu N)) _).
      rewrite step, indicator_out; [rewrite ennreal_mult_zero_r; exact (zero_le _)|].
      intros hj. exact (nw (tr (0%nat; hj))).
  Qed.

  (** * 3. Their union *)

  (** The image of the union of the good cells of one level. *)
  Theorem good_union_image_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : fvec (R := R) n -> fvec n) `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (W : fvec (R := R) n -> HProp) (hW : subset W U) (eta eps : R)
    (he : 0 ≤ eta) (pe : 0 ≤ eps) (m : nat)
    : lebesgue_vec n (V ⊓ preimage h (sup (good_cell g W eta eps m)))
      ≤ of_real (pow (1 + eta * of_nat n) n * (1 + eps))
        * lintegral (lebesgue_vec n) (fun y => indicator W y * of_real (Rabs (det (Dg y)))).
  Proof.
    pose (K := pow (1 + eta * of_nat n) n * (1 + eps)).
    assert (pK : 0 ≤ K).
    { apply Rmult_le_pos; [apply pow_le|]; [pose proof (Rmult_le_pos _ _ he (of_nat_nonneg (A := R) n)) |];
        pose proof Rlt_0_1; linarith. }
    rewrite (emeasure_ext (lebesgue_vec n) _
               (sup (fun j => V ⊓ preimage h (good_cell g W eta eps m j)))).
    2:{ intros y [v w]. strip_truncations. destruct w as [j hj]. exact (tr (j; (v, hj))). }
    2:{ intros y w. strip_truncations. destruct w as [j [v hj]]. exact (v, tr (j; hj)). }
    refine (transitivity (emeasure_countable_subadditive (lebesgue_vec n) _
                            (fun j => measurable_diffeo_image U V g h Dg Dh _
                                        (measurable_good_cell g W eta eps m j))) _).
    refine (transitivity (esum_mono _ _ (good_cell_image_le g h W hW eta eps he pe m)) _).
    fold K. change (of_real K) with (of_real K). rewrite (of_real_fin K pK).
    unfold fin. rewrite esum_mult_l. apply ennreal_mult_le_compat_l.
    apply esum_le. intros N.
    rewrite <- (lintegral_sum_range (lebesgue_vec n)
                  (fun j => (cell_step g) W eta eps pe m j)
                  (fun j => measurable_srep_value
                                   ((cell_weight eps pe m j, (good_cell g) W eta eps m j) :: nil)
                                   (measurable_good_cell g W eta eps m j, tt))).
    apply lintegral_mono. intros y. exact (sum_cell_step_le g W eta eps pe m N y).
  Qed.

End Open.

(** * 4. Examples *)

Example vec_index_cell_code_at `{HasTrChoice 0 nat} {n : nat}
  (k : Fin n -> nat) (i : Fin n)
  : vec_index n (cell_code (n := n) k) i = k i
  := (vec_index_onto n k).2 i.

Example cell_step_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (g : fvec (R := R) n -> fvec n)
  (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) (W : fvec (R := R) n -> HProp)
  (eta eps : R) (pe : 0 ≤ eps) (m j : nat) (y : fvec (R := R) n)
  : cell_step Dg Dh g W eta eps pe m j y
    = inl (cell_weight Dg eps pe m j) * indicator (good_cell Dg Dh g W eta eps m j) y + 0
  := idpath.
