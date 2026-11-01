(** The Rademacher complexity of a finite set of vectors, and Massart's
    lemma for it. For [N] vectors [a_i] on [m] coordinates,
    [R(A) = (1/m) E_σ max_i Σ_j σ_j a_ij]; when every [Σ_j a_ij² ≤ r²],
    [R(A) ≤ r √(2 ln (N + 1)) / m].

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: the definition
    (26.4), p. 376, and Lemma 26.8 (Massart), p. 380, read on the
    rendered page. As in the book's proof, [e^{λ max}] is below a sum of
    exponentials, Jensen's inequality moves the average inside the
    logarithm, each exponential moment is at most [e^{λ² r² / 2}], and
    [λ] is chosen. Not the book's statement: the maximum here is
    [FiniteMax.fmax], a maximum with [0], so it is [R(A ∪ {0})], which is
    at least [R(A)]; the sum of exponentials has the extra term [e^0],
    and so [ln (N + 1)] stands for the book's [ln N]. The vectors are
    not centred, so [r] bounds [‖a_i‖], not the book's [‖a_i - ā‖].
    [SignMassart.massart_abs] is the same argument for absolute values.

    Contents:
    1. The empirical Rademacher complexity of a finite set
    2. A bound for every [λ], optimised
    3. Massart's lemma

    Layer: Learning.
    Dependencies: Learning SignAverage; Probability FiniteSpace,
    Expectation; Analysis Exp, Ln, Sqrt, FiniteMax; Combinatorics
    FiniteTypes, FiniteClosure, FiniteSum, FiniteSumRing, ListSum; Reals
    Axioms, Derived, Ring, Order, Inequalities, Abs, Archimedean;
    Numbers Linarith; Hierarchy FinSets, Operations, Notations; HoTT
    Basics, Types, Truncations.Core, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sqrt FiniteMax.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum
  FiniteSumRing ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage.

Local Open Scope hierarchy_scope.

(** * 1. The empirical Rademacher complexity of a finite set *)

(** [R(A) = (1/m) E_σ max_i Σ_j σ_j a_ij], the maximum taken with [0]. *)
Definition rad_fin `{Funext} {I : Type} `{Finite I} (m : nat) (a : I -> Fin m -> R) : R
  := expect (sign_space m) (fun s => fmax (fun i => signed_sum s (a i))) / INR m.

(** One vector [(1)] on one coordinate: the signed sum is [1] or [-1],
    the maximum with [0] is [1] or [0], and its average is [1/2]. *)
Example rad_fin_one `{Funext} : rad_fin 1 (fun (_ : Fin 1) _ => 1) = / 2.
Proof.
  unfold rad_fin. rewrite expect_sign_succ.
  assert (e1 : forall t : Fin 0 -> Bool,
     fmax (fun _ : Fin 1 => signed_sum (sign_ext t true) (fun _ => 1)) = 1).
  { intro t. refine (_ @ fmax_const 1 (Rlt_le_incl _ _ Rlt_0_1)).
    apply fmax_ext; intro i. cbn. ring_paths. }
  assert (e2 : forall t : Fin 0 -> Bool,
     fmax (fun _ : Fin 1 => signed_sum (sign_ext t false) (fun _ => 1)) = 0).
  { intro t. apply Rle_antisym; [| exact (fmax_nonneg _)].
    apply fmax_le; [exact (Rle_refl _) |]. intro i. cbn.
    refine (Rle_rewrite_l (x := - 1) _ _); [ring_paths |].
    pose proof Rlt_0_1. linarith. }
  assert (e : (fun t : fp_outcome (sign_space 0) =>
     (fmax (fun _ : Fin 1 => signed_sum (sign_ext t true) (fun _ : Fin 1 => 1)) +
      fmax (fun _ : Fin 1 => signed_sum (sign_ext t false) (fun _ : Fin 1 => 1))) / 2)
     = fun _ => / 2).
  { apply path_forall; intro t. rewrite (e1 t), (e2 t). ring_paths. }
  rewrite e, expect_const. cbn. field_paths.
  split; apply Rlt_Req_neq'; [exact Rlt_0_2 | exact Rlt_0_1].
Qed.

(** * 2. A bound for every [λ], optimised *)

(** A quantity below [(L + λ² r² / 2) / λ] for every [λ > 0], with
    [L > 0] and [r ≥ 0], is below [r √(2 L)]: [λ = √(2 L) / r] when
    [r > 0], and [λ] large when [r = 0]. *)
Lemma bound_of_lam (E L r : R) (hL : 0 < L) (hr0 : 0 ≤ r)
  (hb : forall lam, 0 < lam -> E ≤ (L + lam * lam * (r * r) / 2) / lam)
  : E ≤ r * sqrt (2 * L).
Proof.
  destruct (Rle_lt_dec r 0) as [hr1 | hr1].
  - (* [r = 0]: [E ≤ L / λ] for every [λ > 0]. *)
    assert (er : r = 0) by exact (Rle_antisym _ _ hr1 hr0).
    rewrite er. refine (Rle_rewrite_r (y := 0) _ _); [ring_paths |].
    destruct (Rle_lt_dec E 0) as [h0 | he]; [exact h0 |].
    assert (hL1 : 0 < L + 1) by linarith.
    assert (hlam : 0 < (L + 1) / E) by exact (Rmult_lt_0_compat _ _ hL1 (Rinv_pos _ he)).
    pose proof (hb _ hlam) as h.
    assert (e : (L + (L + 1) / E * ((L + 1) / E) * (r * r) / 2) / ((L + 1) / E)
                = E - E / (L + 1)).
    { rewrite er. field_paths.
      repeat split; apply Rlt_Req_neq'; first [assumption | exact Rlt_0_2]. }
    rewrite e in h. pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ hL1)).
    elim (Rlt_irrefl E). linarith.
  - (* [r > 0]: [λ = √(2 L) / r]. *)
    set (q := sqrt (2 * L)).
    assert (hq : 0 < q) by (apply sqrt_lt_pos; linarith).
    assert (eq : L = q * q / 2).
    { unfold q. rewrite sqrt_sqrt; [| linarith].
      field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
    assert (hlam : 0 < q / r) by exact (Rmult_lt_0_compat _ _ hq (Rinv_pos _ hr1)).
    refine (Rle_rewrite_r _ (hb _ hlam)).
    rewrite eq. field_paths.
    repeat split; apply Rlt_Req_neq'; first [assumption | exact Rlt_0_2].
Qed.

(** * 3. Massart's lemma *)

Section Massart.

  Context `{Funext} `{ExcludedMiddle} {I : Type} `{Finite I} (m : nat)
    (a : I -> Fin m -> R).

  (** The largest signed sum, taken with [0]. *)
  Let M (s : Fin m -> Bool) : R := fmax (fun i => signed_sum s (a i)).

  (** For each [λ > 0], the bound before [λ] is chosen. *)
  Lemma massart_lam (r lam : R) (hl : 0 < lam)
    (hr : forall i, sum_fin m (fun j => a i j * a i j) ≤ r * r)
    : expect (sign_space m) M ≤ (ln (INR (fcard I) + 1) + lam * lam * (r * r) / 2) / lam.
  Proof.
    set (N := INR (fcard I)).
    assert (hN : 0 ≤ N) by exact (INR_nonneg _).
    set (x := fun s i => signed_sum (m := m) s (a i)).
    (* The sum of [e^0] and the [e^{λ x_i}]. *)
    set (S := fun s : Fin m -> Bool => 1 + fsum (fun i => exp (lam * x s i))).
    assert (hS : forall s, 1 ≤ S s).
    { intro s. unfold S.
      pose proof (fsum_nonneg (fun i => exp (lam * x s i)) (fun i => Rlt_le_incl _ _ (exp_pos _))).
      refine (Rle_rewrite_l _ (Rplus_le_compat_l 1 0 _ X)); ring_paths. }
    assert (hSpos : forall s, 0 < S s) by (intro s; pose proof (hS s); linarith).
    assert (hlinv : 0 < / lam) by exact (Rinv_pos _ hl).
    (* The maximum below the log of the sum. *)
    assert (hM : forall s, lam * M s ≤ ln (S s)).
    { intro s.
      assert (hM' : M s ≤ ln (S s) * / lam).
      { apply fmax_le.
        - apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ hlinv)].
          rewrite <- ln_1. apply ln_le; [exact Rlt_0_1 | exact (hS s)].
        - intro i. change (signed_sum s (a i)) with (x s i).
          assert (h1 : lam * x s i ≤ ln (S s)).
          { apply exp_le_inv. rewrite (exp_ln _ (hSpos s)).
            pose proof (fsum_term_le (fun i => exp (lam * x s i))
                     (fun i => Rlt_le_incl _ _ (exp_pos _)) i) as h2. unfold S.
            set (u := fsum (fun i : I => exp (lam * x s i))) in *. linarith. }
          refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hlinv) h1)).
          field_paths. exact (Rlt_Req_neq' _ hl). }
      refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hl) hM')).
      field_paths. exact (Rlt_Req_neq' _ hl). }
    (* The average of the sum, by the exponential moment. *)
    set (B := exp (lam * lam * (r * r) / 2)).
    assert (hB : 1 ≤ B).
    { unfold B. pose proof (exp_ineq1_le (lam * lam * (r * r) / 2)).
      assert (0 ≤ lam * lam * (r * r) / 2).
      { apply Rmult_le_pos; [| exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2))].
        apply Rmult_le_pos; [exact (Rle_0_sqr lam) | exact (Rle_0_sqr r)]. }
      linarith. }
    assert (hES : expect (sign_space m) S ≤ (N + 1) * B).
    { unfold S. rewrite expect_plus, expect_const, expect_fsum.
      refine (Rle_trans _ (1 + fsum (fun _ : I => B)) _ _ _).
      - apply Rplus_le_compat_l. apply fsum_le; intro i.
        refine (Rle_trans _ _ _ (sign_mgf m (a i) lam) _). apply exp_le.
        apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ Rlt_0_2)) |].
        apply Rmult_le_compat_l; [exact (Rle_0_sqr lam) | exact (hr i)].
      - rewrite fsum_const, <- INR_of_nat. fold N.
        assert (0 ≤ N * B) by (apply Rmult_le_pos; linarith).
        refine (Rle_rewrite_r (y := N * B + B) _ _); [ring_paths |]. linarith. }
    assert (hES0 : 0 < expect (sign_space m) S).
    { refine (Rlt_le_trans _ _ _ Rlt_0_1 _).
      refine (Rle_rewrite_l (expect_const (sign_space m) 1) (expect_le _ _ _ _)).
      exact hS. }
    (* Jensen's inequality for [ln]. *)
    assert (hJ : expect (sign_space m) (fun s => ln (S s)) ≤ ln (expect (sign_space m) S)).
    { rewrite <- (ln_exp (expect (sign_space m) (fun s => ln (S s)))).
      apply ln_le; [exact (exp_pos _) |].
      refine (Rle_trans _ _ _ (exp_expect_le _) (Rle_rewrite_l _ (Rle_refl _))).
      apply ap, path_forall; intro s. exact (exp_ln _ (hSpos s))^. }
    assert (hL : lam * expect (sign_space m) M ≤ ln (N + 1) + lam * lam * (r * r) / 2).
    { rewrite <- expect_scal.
      refine (Rle_trans _ _ _ (expect_le (sign_space m) _ (fun s => ln (S s)) hM)
                (Rle_trans _ _ _ hJ _)).
      refine (Rle_trans _ _ _ (ln_le _ _ hES0 hES) (Rle_rewrite_l _ (Rle_refl _))).
      unfold B. assert (hN1 : 0 < N + 1) by linarith.
      rewrite (ln_mult _ _ hN1 (exp_pos _)), ln_exp. reflexivity. }
    refine (Rle_rewrite_l _ (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hlinv) hL)).
    field_paths. exact (Rlt_Req_neq' _ hl).
  Qed.

  (** Lemma 26.8 for [A ∪ {0}], uncentred. *)
  Theorem massart (hm : (0 < m)%nat) (hI : (0 < fcard I)%nat) (r : R) (hr0 : 0 ≤ r)
    (hr : forall i, sum_fin m (fun j => a i j * a i j) ≤ r * r)
    : rad_fin m a ≤ r * sqrt (2 * ln (INR (fcard I) + 1)) / INR m.
  Proof.
    unfold rad_fin.
    apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ (INR_lt 0 _ hm))) |].
    change (expect (sign_space m) M ≤ r * sqrt (2 * ln (INR (fcard I) + 1))).
    apply bound_of_lam; [| exact hr0 | intros lam hl; exact (massart_lam r lam hl hr)].
    rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
    pose proof (INR_lt 0 _ hI) as h. cbn in h. linarith.
  Qed.

End Massart.
