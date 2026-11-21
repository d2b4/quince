(** Products of orthogonal projections. For maps [P_0, …, P_{T-1}] on
    [Rᵈ], each the nearest-point map onto a subspace, the product
    [proj_prod m = P_{m-1} ⋯ P_0] and the cyclic operator
    [cyc_op = proj_prod T] satisfy Evron et al.'s bounds: the square of
    a sum of [m] vectors is at most [m] times the sum of their squares
    ([dot_sum_le], Lemma 16); [‖(I - P_m) v‖² ≤ (m+1) (‖v‖² - ‖M v‖²)]
    ([proj_residual_le], Lemma 22a); [‖(I - M) v‖² ≤ T (‖v‖² - ‖M v‖²)]
    ([cyc_residual_le], Lemma 22b); [‖Mⁿ v - Mⁿ⁺¹ v‖² ≤ T/(n+1) ‖v‖²]
    ([cyc_step_le], Lemma 22e); and, for [‖u‖ ≤ 1] and [n ≥ 1],
    [‖Mⁿ u‖² - ‖Mⁿ⁺¹ u‖² ≤ 2 √(T/n)] ([cyc_decrease_le], Lemmas 22c
    and 22d).

    The projections are counted from [0], so the paper's [P_m] is
    [P (m-1)] here and Lemma 22a's factor [m] is [m + 1]. Each [P m] is
    any map with [IsNearest] onto a subspace [M m]; its linearity,
    idempotence and Pythagoras are proved from [nearest_subspace_iff],
    with no choice. The paper states Lemmas 22c–e for the operator norm
    of [Mⁿ - Mⁿ⁺¹]; they are stated here for each vector, which is what
    Theorem 11's proof uses. Lemma 22c is proved by Cauchy–Schwarz,
    [‖a‖² - ‖b‖² = ⟨a - b, a + b⟩ ≤ ‖a - b‖ ‖a + b‖ ≤ 2 ‖a - b‖], in
    place of the paper's operator-norm argument (p. 37), and then
    Lemma 22e at [n] with [T/(n+1) ≤ T/n] gives [2 √(T/n)], which is
    Lemma 22d's bound divided by [m]. Lemma 22e is proved as the paper
    does: Lemma 22b at [Mᵗ v] telescopes over [t ≤ n], and the terms do
    not increase in [t].

    Original, following Evron, Moroshko, Ward, Srebro and Soudry, *How
    catastrophic can catastrophic forgetting be in linear regression?*,
    COLT 2022, arXiv 2205.09588v2: Lemma 16 (p. 20), and Lemma 22 (p. 33)
    with Claim 24 and Corollary 25 (p. 35) and its proofs (pp. 36-38).

    Contents:
    1. A sum of vectors
    2. One projection
    3. The product and the cyclic operator
    4. Lemma 22
    5. Examples

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum OrderedSquares CRingTactic
  CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Submodule Convex FreeModule.
From Quince.LinearAlgebra Require Import InnerProduct DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt SquareSums AbelSummation.
From Quince.Topology Require Import InnerNorm Parallelogram NearestPoint OrthoProjection.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

Section Products.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {d : nat}.

  (** * 1. A sum of vectors *)

  Lemma norm_sum_range_le (a : nat -> fvec (R := R) d) (m : nat)
    : inner_norm dot (sum_range a m) ≤ sum_range (fun i => inner_norm dot (a i)) m.
  Proof.
    induction m as [|m IH].
    - change (inner_norm dot (0 : fvec d) ≤ 0). rewrite (inner_norm_zero dot).
      exact (Rle_refl _).
    - rewrite !sum_range_succ.
      refine (Rle_trans _ _ _ (inner_norm_triangle dot _ _) _).
      apply Rplus_le_compat_r. exact IH.
  Qed.

  (** Evron et al., Lemma 16: [‖Σ_{i<m} a i‖² ≤ m Σ_{i<m} ‖a i‖²]. *)
  Lemma dot_sum_le (a : nat -> fvec (R := R) d) (m : nat)
    : dot (sum_range a m) (sum_range a m) ≤ INR m * sum_range (fun i => dot (a i) (a i)) m.
  Proof.
    rewrite <- (inner_norm_square dot).
    refine (Rle_trans _ _ _ (square_le _ _ (inner_norm_nonneg dot _) (norm_sum_range_le a m)) _).
    refine (Rle_trans _ _ _ (sum_square_le _ m) (Rle_of_eq _ _ _)).
    apply ap. apply sum_range_ext; intros i _. exact (inner_norm_square dot _).
  Qed.

  (** * 2. One projection *)

  Context (M : nat -> fvec (R := R) d -> HProp) `{hM : forall m, IsSubmodule (R := R) (M m)}
    (P : nat -> fvec d -> fvec d) (hP : forall m u, IsNearest dot (M m) u (P m u)).

  Lemma proj_mem (m : nat) (u : fvec d) : M m (P m u).
  Proof. exact (fst (fst (nearest_subspace_iff dot (M m) _ _) (hP m u))). Qed.

  Lemma proj_perp (m : nat) (u z : fvec d) (hz : M m z) : dot (u - P m u) z = 0.
  Proof. exact (snd (fst (nearest_subspace_iff dot (M m) _ _) (hP m u)) z hz). Qed.

  Lemma proj_of_mem (m : nat) (u : fvec d) (hu : M m u) : P m u = u.
  Proof.
    exact (nearest_unique dot _ (submodule_convex R _) _ _ _ (hP m u) (nearest_self dot _ u hu)).
  Qed.

  Lemma proj_idem (m : nat) (u : fvec d) : P m (P m u) = P m u.
  Proof. exact (proj_of_mem m _ (proj_mem m u)). Qed.

  Lemma proj_minus (m : nat) (u v : fvec d) : P m (u - v) = P m u - P m v.
  Proof.
    refine (nearest_unique dot _ (submodule_convex R _) _ _ _ (hP m (u - v))
              (snd (nearest_subspace_iff dot (M m) _ _) (_, _))).
    - exact (subgroup_op (M m) _ _ (proj_mem m u) (subgroup_inv (M m) _ (proj_mem m v))).
    - intros z hz.
      assert (e : u - v - (P m u - P m v) = (u - P m u) - (v - P m v)).
      { apply path_forall; intro i.
        change (u i - v i - (P m u i - P m v i) = (u i - P m u i) - (v i - P m v i)).
        cring_paths. }
      rewrite e, (inner_plus_l dot), (inner_neg_l dot), (proj_perp m u z hz),
        (proj_perp m v z hz).
      cring_paths.
  Qed.

  (** Pythagoras: [‖u‖² = ‖P u‖² + ‖u - P u‖²]. *)
  Lemma proj_pythagoras (m : nat) (u : fvec d)
    : dot u u = dot (P m u) (P m u) + dot (u - P m u) (u - P m u).
  Proof.
    pose proof (proj_perp m u _ (proj_mem m u)) as e.
    rewrite (inner_plus_l dot), (inner_neg_l dot) in e.
    rewrite (inner_minus_self dot u), (inner_sym dot u (P m u)) in *.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    apply Rle_antisym; linarith.
  Qed.

  Lemma proj_norm_le (m : nat) (u : fvec d) : dot (P m u) (P m u) ≤ dot u u.
  Proof.
    pose proof (proj_pythagoras m u). pose proof (inner_self_nonneg dot (u - P m u)).
    linarith.
  Qed.

  Lemma residual_norm_le (m : nat) (u : fvec d) : dot (u - P m u) (u - P m u) ≤ dot u u.
  Proof.
    pose proof (proj_pythagoras m u). pose proof (inner_self_nonneg dot (P m u)).
    linarith.
  Qed.

  (** * 3. The product and the cyclic operator *)

  (** [P_{m-1} ⋯ P_0 u]. *)
  Fixpoint proj_prod (m : nat) (u : fvec d) : fvec d
    := match m with
       | 0%nat => u
       | S m => P m (proj_prod m u)
       end.

  Lemma proj_prod_minus (m : nat) (u v : fvec d)
    : proj_prod m (u - v) = proj_prod m u - proj_prod m v.
  Proof.
    induction m as [|m IH]; [reflexivity|].
    exact (ap (P m) IH @ proj_minus m _ _).
  Qed.

  Lemma proj_prod_norm_le (j k : nat) (u : fvec d)
    : dot (proj_prod (j + k)%nat u) (proj_prod (j + k)%nat u) ≤ dot (proj_prod k u) (proj_prod k u).
  Proof.
    induction j as [|j IH]; [exact (Rle_refl _)|].
    exact (Rle_trans _ _ _ (proj_norm_le _ _) IH).
  Qed.

  (** Claim 24 and Lemma 16, with Pythagoras on each step:
      [‖u - P_{k-1} ⋯ P_0 u‖² ≤ k (‖u‖² - ‖P_{k-1} ⋯ P_0 u‖²)]. *)
  Lemma proj_prod_residual_le (k : nat) (u : fvec d)
    : dot (u - proj_prod k u) (u - proj_prod k u)
      ≤ INR k * (dot u u - dot (proj_prod k u) (proj_prod k u)).
  Proof.
    set (r := fun l => proj_prod l u - proj_prod (S l) u).
    assert (e : u - proj_prod k u = sum_range r k).
    { induction k as [|k IH].
      - apply path_forall; intro i. change (u i - u i = 0). cring_paths.
      - rewrite sum_range_succ, <- IH. apply path_forall; intro i.
        change (u i - proj_prod (S k) u i
                = (u i - proj_prod k u i) + (proj_prod k u i - proj_prod (S k) u i)).
        cring_paths. }
    assert (et : sum_range (fun l => dot (r l) (r l)) k
                 = dot u u - dot (proj_prod k u) (proj_prod k u)).
    { refine (sum_range_ext _ (fun l => dot (proj_prod l u) (proj_prod l u)
                                        - dot (proj_prod (S l) u) (proj_prod (S l) u)) k
                (fun l _ => _) @ sum_range_telescope _ k).
      pose proof (proj_pythagoras l (proj_prod l u)) as p.
      change (dot (r l) (r l) = dot (proj_prod l u) (proj_prod l u)
                                - dot (P l (proj_prod l u)) (P l (proj_prod l u))).
      unfold r; cbn. rewrite p. cring_paths. }
    rewrite e, <- et. exact (dot_sum_le r k).
  Qed.

  Context (T : nat).

  (** The cyclic operator [M = P_{T-1} ⋯ P_0]. *)
  Definition cyc_op (u : fvec d) : fvec d := proj_prod T u.

  (** * 4. Lemma 22 *)

  (** Lemma 22a, with [m] counted from [0], through Corollary 25. *)
  Theorem proj_residual_le (m : nat) (hm : (m < T)%nat) (v : fvec d)
    : dot (v - P m v) (v - P m v) ≤ INR (S m) * (dot v v - dot (cyc_op v) (cyc_op v)).
  Proof.
    set (w := proj_prod (S m) v).
    assert (e : v - P m v = (v - w) - P m (v - w)).
    { rewrite (proj_minus m v w).
      assert (hw : P m w = w) by exact (proj_idem m _).
      rewrite hw. apply path_forall; intro i.
      change (v i - P m v i = (v i - w i) - (P m v i - w i)). cring_paths. }
    rewrite e. refine (Rle_trans _ _ _ (residual_norm_le m _) _).
    refine (Rle_trans _ _ _ (proj_prod_residual_le (S m) v) _).
    apply Rmult_le_compat_l; [exact (INR_nonneg _)|].
    assert (hT : (T - S m + S m)%nat = T) by exact (nat_add_sub_l_cancel hm).
    pose proof (proj_prod_norm_le (T - S m)%nat (S m) v) as h. rewrite hT in h.
    unfold cyc_op. linarith.
  Qed.

  (** Lemma 22b. *)
  Lemma cyc_residual_le (v : fvec d)
    : dot (v - cyc_op v) (v - cyc_op v) ≤ INR T * (dot v v - dot (cyc_op v) (cyc_op v)).
  Proof. exact (proj_prod_residual_le T v). Qed.

  Lemma cyc_op_minus (u v : fvec d) : cyc_op (u - v) = cyc_op u - cyc_op v.
  Proof. exact (proj_prod_minus T u v). Qed.

  Lemma cyc_op_norm_le (u : fvec d) : dot (cyc_op u) (cyc_op u) ≤ dot u u.
  Proof. pose proof (proj_prod_norm_le T 0 u) as h. rewrite nat_add_zero_r in h. exact h. Qed.

  (** The squared steps [‖Mᵗ v - Mᵗ⁺¹ v‖²] do not increase. *)
  Local Definition cyc_gap (v : fvec d) (t : nat) : R
    := dot (nat_iter t cyc_op v - nat_iter (S t) cyc_op v)
           (nat_iter t cyc_op v - nat_iter (S t) cyc_op v).

  Lemma cyc_gap_le (v : fvec d) (j t : nat) : cyc_gap v (j + t)%nat ≤ cyc_gap v t.
  Proof.
    induction j as [|j IH]; [exact (Rle_refl _)|].
    refine (Rle_trans _ _ _ _ IH). unfold cyc_gap.
    change (nat_iter (S (S j + t)) cyc_op v) with (cyc_op (nat_iter (S (j + t)) cyc_op v)).
    change (nat_iter (S j + t) cyc_op v) with (cyc_op (nat_iter (j + t) cyc_op v)).
    rewrite <- cyc_op_minus. exact (cyc_op_norm_le _).
  Qed.

  (** Lemma 22e, for vectors: [‖Mⁿ v - Mⁿ⁺¹ v‖² ≤ T/(n+1) ‖v‖²]. *)
  Theorem cyc_step_le (n : nat) (v : fvec d)
    : dot (nat_iter n cyc_op v - nat_iter (S n) cyc_op v)
          (nat_iter n cyc_op v - nat_iter (S n) cyc_op v)
      ≤ INR T / INR (S n) * dot v v.
  Proof.
    set (s := cyc_gap v).
    set (q := fun t => dot (nat_iter t cyc_op v) (nat_iter t cyc_op v)).
    assert (hsum : sum_range s (S n) ≤ INR T * dot v v).
    { refine (Rle_trans _ _ _ (sum_range_le _ (fun t => INR T * (q t - q (S t))) _
                                 (fun t _ => cyc_residual_le _)) _).
      rewrite <- sum_range_mult_l, (sum_range_telescope q).
      apply Rmult_le_compat_l; [exact (INR_nonneg _)|].
      pose proof (inner_self_nonneg dot (nat_iter (S n) cyc_op v)).
      change (q 0%nat) with (dot v v). unfold q. linarith. }
    assert (hlow : INR (S n) * s n ≤ sum_range s (S n)).
    { refine (Rle_trans _ _ _ (Rle_of_eq _ _ _) (sum_range_le _ _ _ (fun t ht => _))).
      - exact (sum_range_const (s n) (S n) @ ap (fun x => x * s n) (INR_of_nat _)^)^.
      - pose proof (cyc_gap_le v (n - t)%nat t) as h.
        rewrite (nat_add_sub_l_cancel (leq_pred' ht)) in h. exact h. }
    assert (hp : 0 < INR (S n)) by exact (INR_S_pos n).
    change (s n ≤ INR T / INR (S n) * dot v v).
    set (k := INR (S n)) in *. set (a := s n) in *.
    refine (Rle_trans _ (/ k * (k * a)) _ (Rle_of_eq _ _ _) _).
    - cfield_paths. exact (Rlt_neq _ hp).
    - refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hp))
                                 (Rle_trans _ _ _ hlow hsum)) (Rle_of_eq _ _ _)).
      cfield_paths. exact (Rlt_neq _ hp).
  Qed.

  (** Lemmas 22c and 22d, for vectors of norm at most [1]. *)
  Theorem cyc_decrease_le (n : nat) (hn : n <> 0%nat) (u : fvec d) (hu : dot u u ≤ 1)
    : dot (nat_iter n cyc_op u) (nat_iter n cyc_op u)
      - dot (nat_iter (S n) cyc_op u) (nat_iter (S n) cyc_op u)
      ≤ 2 * sqrt (INR T / INR n).
  Proof.
    assert (hit : forall t, dot (nat_iter t cyc_op u) (nat_iter t cyc_op u) ≤ dot u u).
    { intro t; induction t as [|t IH]; [exact (Rle_refl _)|].
      exact (Rle_trans _ _ _ (cyc_op_norm_le _) IH). }
    pose proof (cyc_step_le n u) as hstep.
    pose proof (hit n) as ha. pose proof (hit (S n)) as hb.
    set (a := nat_iter n cyc_op u) in *. set (b := nat_iter (S n) cyc_op u) in *.
    assert (hn0 : 0 < INR n).
    { destruct n as [|n]; [destruct (hn idpath)|exact (INR_S_pos n)]. }
    set (y := INR T / INR n).
    assert (hy0 : 0 ≤ y).
    { exact (Rmult_le_pos _ _ (INR_nonneg T) (Rlt_le_incl _ _ (Rinv_pos _ hn0))). }
    (* [‖a - b‖² ≤ T/(n+1) ‖u‖² ≤ T/n], by Lemma 22e. *)
    assert (hpq : dot (a - b) (a - b) ≤ y).
    { assert (hk : INR T / INR (S n) ≤ y).
      { apply Rmult_le_compat_l; [exact (INR_nonneg T)|].
        apply Rinv_le_contravar; [exact hn0|]. change (INR n ≤ 1 + INR n). linarith. }
      assert (hk0 : 0 ≤ INR T / INR (S n)).
      { exact (Rmult_le_pos _ _ (INR_nonneg T) (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos n)))). }
      refine (Rle_trans _ _ _ hstep _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hk0 hu) _).
      rewrite Rmult_1_r. exact hk. }
    (* [‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖² ≤ 4]. *)
    assert (hs : dot (a + b) (a + b) ≤ 2 * 2).
    { pose proof (parallelogram dot a b). pose proof (inner_self_nonneg dot (a - b)). linarith. }
    assert (ex : dot a a - dot b b = dot (a - b) (a + b)).
    { rewrite dot_plus_l, !dot_plus_r, !dot_neg_l, (dot_comm b a). cring_paths. }
    set (x := dot a a - dot b b) in *.
    assert (hxx : x * x ≤ 2 * 2 * y).
    { rewrite ex. refine (Rle_trans _ _ _ (inner_cauchy_schwarz dot _ _) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (inner_self_nonneg dot _) hpq) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ hy0 hs) (Rle_of_eq _ _ _)). cring_paths. }
    refine (Rle_trans _ _ _ (Rle_abs x)
              (Rle_trans _ _ _ (abs_le_sqrt _ _ hxx) (Rle_of_eq _ _ _))).
    assert (h2 : (0 : R) ≤ 2) by exact (Rlt_le_incl _ _ Rlt_0_2).
    rewrite (sqrt_mult_nonneg _ _ (Rmult_le_pos _ _ h2 h2) hy0), (sqrt_square 2 h2).
    reflexivity.
  Qed.

  (** * 5. Examples *)

  Example proj_prod_two (u : fvec d) : proj_prod 2 u = P 1%nat (P 0%nat u) := idpath.

  Example cyc_op_at (u : fvec d) : cyc_op u = proj_prod T u := idpath.

  (** A product of projections leaves [0] at [0]. *)
  Example proj_prod_zero (m : nat) : proj_prod m 0 = 0.
  Proof.
    induction m as [|m IH]; [reflexivity|].
    exact (ap (P m) IH @ proj_of_mem m 0 (subgroup_unit (M m))).
  Qed.

End Products.
