(** The Rademacher complexity of a countable class, and its bound for
    linear predictors of bounded norm. For [h_i] on [m] points with
    values [a_ij], [R = (1/m) E_σ sup_i Σ_j σ_j a_ij]; for
    [h_i(x) = ⟨w_i, x⟩] with [‖w_i‖ ≤ 1] and points with [‖x_j‖ ≤ c],
    [R ≤ c / √m].

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the definition
    (26.4)-(26.5), p. 376, and Lemma 26.10, p. 382, read on the rendered
    page. As in the book's proof, [Σ_j σ_j ⟨w, x_j⟩ = ⟨w, Σ_j σ_j x_j⟩]
    is at most [‖Σ_j σ_j x_j‖] by Cauchy-Schwarz, Jensen's inequality
    moves the average inside the square root, and the cross terms of
    [‖Σ_j σ_j x_j‖²] average to [0]. Not the book's statement: the
    vectors are in [R^d], not a Hilbert space; the class is a sequence
    [w_i], not the whole unit ball; the norms are written through [dot],
    with [‖x_j‖ ≤ c] as [⟨x_j, x_j⟩ ≤ c²]; and the supremum is taken in
    [[0, ∞]] ([sup_seq]) and read back with [to_real], so it is the
    supremum with [0], which is the book's for a class with [w = 0].

    Contents:
    1. The empirical Rademacher complexity of a countable class
    2. Averages over the signs
    3. Linear predictors

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt VectorBounds.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Measure Require Import ExtendedSeries IntegralScaling ExtendedSup.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage.

Local Open Scope hierarchy_scope.

(** * 1. The empirical Rademacher complexity of a countable class *)

(** [R = (1/m) E_σ sup_i Σ_j σ_j a_ij], the supremum taken with [0]. *)
Definition rad_count `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (m : nat) (a : nat -> Fin m -> R) : R
  := expect (sign_space m)
       (fun s => to_real (sup_seq (fun i => of_real (signed_sum s (a i))))) / INR m.

(** The supremum of terms at most [c ≥ 0], read back, is at most [c]. *)
Lemma to_real_sup_le_of `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (u : nat -> R) (c : R) (hc0 : 0 ≤ c)
  (hc : forall i, u i ≤ c)
  : to_real (sup_seq (fun i => of_real (u i))) ≤ c.
Proof.
  refine (transport (fun t => _ ≤ t) (to_real_of_real c hc0) _).
  exact (to_real_mono _ _ (sup_seq_le _ (of_real c) (fun n => of_real_le _ _ (hc n)))
           (of_real_ne_infty c)).
Qed.

(** The class of the constant [1] on one point: as for [rad_fin_one],
    the supremum is [1] or [0], and its average is [1/2]. *)
Example rad_count_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} : rad_count 1 (fun _ _ => 1) = / 2.
Proof.
  unfold rad_count. rewrite expect_sign_succ.
  assert (e1 : forall t : Fin 0 -> Bool,
     to_real (sup_seq (fun _ : nat => of_real (signed_sum (sign_ext t true) (fun _ => 1)))) = 1).
  { intro t. rewrite sup_seq_const.
    assert (h1 : signed_sum (sign_ext t true) (fun _ : Fin 1 => 1) = (1 : R)) by (cbn; cring_paths).
    rewrite h1. exact (to_real_of_real 1 (Rlt_le_incl _ _ Rlt_0_1)). }
  assert (e2 : forall t : Fin 0 -> Bool,
     to_real (sup_seq (fun _ : nat => of_real (signed_sum (sign_ext t false) (fun _ => 1)))) = 0).
  { intro t. apply Rle_antisym; [| exact (to_real_nonneg _)].
    apply to_real_sup_le_of; [exact (Rle_refl _) |]. intro i. cbn.
    refine (Rle_rewrite_l (x := - 1) _ _); [cring_paths |].
    pose proof Rlt_0_1. linarith. }
  assert (e : (fun t : fp_outcome (sign_space 0) =>
     (to_real (sup_seq (fun _ : nat => of_real (signed_sum (sign_ext t true) (fun _ => 1))))
      + to_real (sup_seq (fun _ : nat => of_real (signed_sum (sign_ext t false) (fun _ => 1))))) / 2)
     = fun _ => / 2).
  { apply path_forall; intro t. rewrite (e1 t), (e2 t). cring_paths. }
  rewrite e, expect_const. cbn. cfield_paths. repeat split; positivity.
Qed.

(** * 2. Averages over the signs *)

(** An average commutes with a finite sum. *)
Lemma expect_sum_fin `{ua : Univalence}
    {P : FinProbSpace} (d : nat) (f : Fin d -> fp_outcome P -> R)
  : expect P (fun w => sum_fin d (fun k => f k w)) = sum_fin d (fun k => expect P (f k)).
Proof.
  induction d as [| d IH].
  - exact (expect_const P 0).
  - change (expect P (fun w => sum_fin d (fun k => f (inl k) w) + f (inr tt) w)
            = sum_fin d (fun k => expect P (f (inl k))) + expect P (f (inr tt))).
    rewrite expect_plus. exact (ap (fun t => t + _) (IH (fun k => f (inl k)))).
Qed.

(** [E_σ (Σ_j σ_j y_j)² = Σ_j y_j²]: the cross terms average to [0]. *)
Lemma sign_square `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (m : nat) (y : Fin m -> R)
  : expect (sign_space m) (fun s => signed_sum s y * signed_sum s y)
    = sum_fin m (fun j => y j * y j).
Proof.
  induction m as [| m IH].
  - refine (_ @ expect_const (sign_space 0) 0). apply ap, path_forall; intro s.
    change (0 * 0 = (0 : R)). cring_paths.
  - (* Average over the last sign: [((A + c)² + (A - c)²) / 2 = A² + c²]. *)
    rewrite expect_sign_succ.
    set (y' := fun j : Fin m => y (inl j)).
    assert (e : forall (t : Fin m -> Bool) b,
               signed_sum (sign_ext t b) y = signed_sum t y' + rsign b * y (inr tt))
      by reflexivity.
    assert (e2 : (fun t : fp_outcome (sign_space m) =>
       (signed_sum (sign_ext t true) y * signed_sum (sign_ext t true) y
        + signed_sum (sign_ext t false) y * signed_sum (sign_ext t false) y) / 2)
       = fun t => signed_sum t y' * signed_sum t y' + y (inr tt) * y (inr tt)).
    { apply path_forall; intro t. rewrite !e. cbn. cfield_paths. repeat split; positivity. }
    rewrite e2, expect_plus, expect_const, IH. reflexivity.
Qed.

(** Jensen's inequality for the square root: [E √g ≤ √(E g)]. *)
Lemma expect_sqrt_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {P : FinProbSpace} (g : fp_outcome P -> R) (hg : forall w, 0 ≤ g w)
  : expect P (fun w => sqrt (g w)) ≤ sqrt (expect P g).
Proof.
  (* [(E h)² ≤ E h²] for [h = √g], since [E (h - E h)² ≥ 0]. *)
  set (h := fun w => sqrt (g w)).
  set (mu := expect P h).
  assert (hmu : 0 ≤ mu) by exact (expect_nonneg P h (fun w => sqrt_pos _)).
  assert (hv : 0 ≤ expect P (fun w => g w + (- (2 * mu) * h w + mu * mu))).
  { refine (expect_nonneg P _ _); intro w.
    assert (hh : h w * h w = g w) by exact (sqrt_sqrt _ (hg w)).
    rewrite <- hh. refine (Rle_rewrite_r _ (Rle_0_sqr (h w - mu))). cring_paths. }
  rewrite expect_plus, expect_plus, expect_scal, expect_const in hv.
  change (expect P h) with mu in hv.
  assert (hsq : mu * mu ≤ expect P g) by linarith.
  exact (Rle_rewrite_l (sqrt_square mu hmu) (sqrt_le_mono _ _ (Rle_0_sqr mu) hsq)).
Qed.

(** * 3. Linear predictors *)

Section Linear.

  (** The signed sum of the points, [Σ_j σ_j x_j]. *)
  Definition signed_point
      (m d : nat) (x : Fin m -> fvec (R := R) d) (s : Fin m -> Bool) : fvec (R := R) d
    := fun k => signed_sum s (fun j => x j k).

  (** [E_σ ‖Σ_j σ_j x_j‖² = Σ_j ‖x_j‖²]. *)
  Lemma sign_orthogonal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (m d : nat) (x : Fin m -> fvec (R := R) d)
    : expect (sign_space m) (fun s => dot (signed_point m d x s) (signed_point m d x s))
      = sum_fin m (fun j => dot (x j) (x j)).
  Proof.
    transitivity (expect (sign_space m)
      (fun s => sum_fin d (fun k => (signed_point m d x) s k * (signed_point m d x) s k))).
    { apply ap, path_forall; intro s. exact (dot_at _ _). }
    rewrite expect_sum_fin.
    transitivity (sum_fin d (fun k => sum_fin m (fun j => x j k * x j k))).
    { apply ap, path_forall; intro k. exact (sign_square m (fun j => x j k)). }
    refine ((sum_fin_swap m d _)^ @ _).
    apply ap, path_forall; intro j. exact (dot_at _ _)^.
  Qed.

  (** [Σ_j σ_j ⟨w, x_j⟩ = ⟨w, Σ_j σ_j x_j⟩]. *)
  Lemma signed_sum_dot `{ua : Univalence}
      `{H : Funext} (m d : nat) (x : Fin m -> fvec (R := R) d)
      (w : fvec (R := R) d) (s : Fin m -> Bool)
    : signed_sum s (fun j => dot w (x j)) = dot w (signed_point m d x s).
  Proof.
    unfold signed_sum, signed_point. rewrite dot_at.
    transitivity (sum_fin m (fun j => sum_fin d (fun k => rsign (s j) * (w k * x j k)))).
    { apply ap, path_forall; intro j. rewrite dot_at. exact (sum_fin_mult_l _ d _). }
    refine (sum_fin_swap m d _ @ _).
    apply ap, path_forall; intro k. refine (_ @ (sum_fin_mult_l (w k) m _)^).
    apply ap, path_forall; intro j. cring_paths.
  Qed.

  (** Lemma 26.10 for a sequence of predictors in the unit ball. *)
  Theorem linear_rademacher `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (m d : nat) (x : Fin m -> fvec (R := R) d)
      (hm : (0 < m)%nat) (c : R) (hc0 : 0 ≤ c)
    (hx : forall j, dot (x j) (x j) ≤ c * c)
    (w : nat -> fvec (R := R) d) (hw : forall i, dot (w i) (w i) ≤ 1)
    : rad_count m (fun i j => dot (w i) (x j)) ≤ c / sqrt (INR m).
  Proof.
    set (v := signed_point m d x).
    set (n := fun s => dot (v s) (v s)).
    assert (hn : forall s, 0 ≤ n s).
    { intro s. unfold n. rewrite dot_at. apply sum_fin_nonneg; intro k. exact (Rle_0_sqr _). }
    (* Cauchy-Schwarz: [⟨w_i, v⟩ ≤ ‖v‖]. *)
    assert (hpt : forall s i, dot (w i) (v s) ≤ sqrt (n s)).
    { intros s i.
      assert (hcs : dot (w i) (v s) * dot (w i) (v s) ≤ n s).
      { refine (Rle_trans _ _ _ _ (Rle_trans _ (1 * n s) _ _ (Rle_rewrite_l _ (Rle_refl _)))).
        - unfold n. rewrite !dot_at. exact (sum_fin_cauchy_schwarz d (w i) (v s)).
        - apply Rmult_le_compat_r; [exact (hn s) | exact (hw i)].
        - cring_paths. }
      exact (Rle_trans _ _ _ (Rle_abs _) (abs_le_sqrt _ _ hcs)). }
    assert (hsum : sum_fin m (fun j => dot (x j) (x j)) ≤ INR m * (c * c)).
    { refine (Rle_trans _ (sum_fin m (fun _ => c * c)) _ (sum_fin_le _ _ _ hx) _).
      rewrite sum_fin_const, <- INR_of_nat. exact (Rle_refl _). }
    assert (hmpos : 0 < INR m) by exact (INR_lt 0 _ hm).
    (* Jensen, then the cross terms average to [0]. *)
    assert (hE : expect (sign_space m)
              (fun s => to_real (sup_seq (fun i => of_real (signed_sum s (fun j => dot (w i) (x j))))))
            ≤ sqrt (INR m) * c).
    { refine (Rle_trans _ (expect (sign_space m) (fun s => sqrt (n s))) _ _ _).
      - apply expect_le; intro s. apply to_real_sup_le_of; [exact (sqrt_pos _) |].
        intro i. rewrite (signed_sum_dot m d x). exact (hpt s i).
      - refine (Rle_trans _ _ _ (expect_sqrt_le (P := sign_space m) n hn) _).
        unfold n, v. rewrite (sign_orthogonal m d x).
        assert (hs0 : 0 ≤ sum_fin m (fun j => dot (x j) (x j))).
        { apply sum_fin_nonneg; intro j. rewrite dot_at.
          apply sum_fin_nonneg; intro k. exact (Rle_0_sqr _). }
        refine (Rle_trans _ _ _ (sqrt_le_mono _ _ hs0 hsum) _).
        rewrite (sqrt_mult_nonneg _ _ (Rlt_le_incl _ _ hmpos) (Rle_0_sqr c)), (sqrt_square c hc0).
        exact (Rle_refl _). }
    unfold rad_count.
    assert (hsm : 0 < sqrt (INR m)) by exact (sqrt_lt_pos _ hmpos).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hmpos)) hE) _).
    refine (Rle_rewrite_l _ (Rle_refl _)).
    assert (eq : INR m = sqrt (INR m) * sqrt (INR m))
      by exact (sqrt_sqrt _ (Rlt_le_incl _ _ hmpos))^.
    set (q := sqrt (INR m)) in *. rewrite eq.
    cfield_paths. repeat split; positivity.
  Qed.

End Linear.
