(** The linear system of Lemma 18. For points [xₙ] and weights
    [βₙ > 0], the map [w ↦ Σₙ βₙ ⟨xₙ, w⟩ xₙ] ([quad_comb]) is one to
    one on the [span] of the points and onto it:
    for every [b] in the span some [w] in the span has
    [Σₙ βₙ ⟨xₙ, w⟩ xₙ = b] ([quad_system]), and only one
    ([quad_comb_unique]).

    Uniqueness ([quad_comb_unique]) pairs the difference [v] of two
    solutions with the difference of the sides, giving
    [Σ βₙ ⟨xₙ, v⟩² = 0], so [v] is orthogonal to every [xₙ] and, lying
    in the span, is [0]. Existence ([quad_comb_exists]) solves the
    normal equations: with the rows [zₙ = √βₙ xₙ] and [cₙ = αₙ / √βₙ],
    a least-squares solution [x] (LinearAlgebra/LeastSquares) has
    [Σ ⟨zₙ, x⟩ zₙ = Σ cₙ zₙ], that is [Σ βₙ ⟨xₙ, x⟩ xₙ = Σ αₙ xₙ], and
    its orthogonal projection onto the span keeps every [⟨xₙ, x⟩].

    Lemma 18 ([lemma18]) is the system for one block [k] of eq. 112:
    for an orthogonal projection [Q] (self-adjoint, idempotent) whose
    range the [Q xₙ] span (the rank condition, eq. 116), and any [r],
    some [w] with [Q w = w] has
    [Q Σₙ βₙ ⟨xₙ, w⟩ xₙ = Q r]. The statement gives existence; the
    uniqueness of Lemma 18 is [quad_comb_unique] for the points
    [Q xₙ], stated for a stage's block as
    [StageBlocks.stage_block_unique]. On the range of [Q], [⟨xₙ, w⟩] is
    [⟨Q xₙ, w⟩], so this is [quad_system] for the points [Q xₙ], whose
    span is the range of [Q] ([range_in_span], [in_span_range]). In the
    paper [Q = Q_k], the [xₙ] are the points of [S_k] with
    [βₙ = exp(-⟨w̃, xₙ⟩)] ([lemma18_exp]), and [r] is the left side of
    eq. 112; that [w = Q_k w] meets the constraints of eq. 113, and the
    sum over the blocks, are the recursive decomposition's. The paper
    writes [w = W u] in a basis of the range and shows the [d_k × d_k]
    matrix of eq. 118 has full rank; the least-squares route needs no
    basis.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.5, Lemma 18 and its proof,
    eqs. 112-118 (pp. 41-42).

    Contents:
    1. The system on the span
    2. Lemma 18
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Submodule FreeModule FreeModuleRec Matrix MatrixRing
  MatrixTranspose.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection LeastSquares.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.DeepLearning Require Import ExpSystem.

Local Open Scope hierarchy_scope.

(** * 1. The system on the span *)

Section QuadSystem.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [Σₙ βₙ ⟨xₙ, w⟩ xₙ]. *)
  Definition quad_comb (beta : Fin N -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := fvec_rec N X (fun i => beta i * dot (X i) w).

  Lemma dot_quad_comb `{ua : Univalence} (beta : Fin N -> R) (v w : fvec (R := R) d)
    : dot v (quad_comb beta w) = sum_fin N (fun i => beta i * dot (X i) w * dot (X i) v).
  Proof.
    unfold quad_comb. rewrite dot_comm, dot_fvec_rec_l. apply sum_fin_ext. intro i.
    rewrite (dot_comm _ v). reflexivity.
  Qed.

  Theorem quad_comb_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (w1 w2 : fvec (R := R) d) (h1 : span X w1) (h2 : span X w2)
    (e : quad_comb beta w1 = quad_comb beta w2)
    : w1 = w2.
  Proof.
    set (v := w1 + - w2).
    assert (hv : span X v) by exact (subgroup_op_inv (op := plus) (span X) w1 w2 h1 h2).
    set (t := fun i => beta i * (dot (X i) v * dot (X i) v)).
    assert (st : sum_fin N t = 0).
    { assert (p : dot v (quad_comb beta w1) - dot v (quad_comb beta w2) = sum_fin N t).
      { rewrite !dot_quad_comb, <- sum_fin_neg, <- sum_fin_plus.
        apply sum_fin_ext. intro i. unfold t, v. rewrite !dot_plus_r, !dot_neg_r. cring_paths. }
      rewrite <- p, e. cring_paths. }
    assert (nt : forall i, 0 ≤ t i).
    { intro i. unfold t. pose proof (square_nonneg (dot (X i) v)) as g.
      assert (m : beta i * 0 ≤ beta i * (dot (X i) v * dot (X i) v))
        by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (hb i)) | exact g]).
      rewrite Ring.ring_mult_0_r in m. exact m. }
    assert (ho : forall i, dot (X i) v = 0).
    { intro i. pose proof (sum_fin_nonneg_zero N t nt st i) as zi. unfold t in zi.
      apply square_zero.
      assert (p : dot (X i) v * dot (X i) v
                  = / beta i * (beta i * (dot (X i) v * dot (X i) v)))
        by (cfield_paths; repeat split; positivity).
      rewrite p, zi. cring_paths. }
    pose proof (span_orth_zero X v hv ho) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (w1 j + - w2 j = 0) in vj. linarith.
  Qed.

  #[local] Existing Instance R_decpaths.

  Lemma dot_orth_proj `{lem : ExcludedMiddle} `{ua : Univalence} (x : fvec (R := R) d) (i : Fin N)
    : dot (X i) (orth_proj X x) = dot (X i) x.
  Proof.
    pose proof (orth_proj_residual X x i) as r.
    rewrite dot_comm, dot_plus_r, dot_neg_r in r. linarith.
  Qed.

  Theorem quad_comb_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta alpha : Fin N -> R) (hb : forall i, 0 < beta i)
    : {w : fvec (R := R) d & span X w * (quad_comb beta w = fvec_rec N X alpha)}%type.
  Proof.
    set (s := fun i => sqrt (beta i)).
    assert (hs : forall i, 0 < s i) by (intro i; exact (sqrt_lt_pos _ (hb i))).
    set (Z := (fun i j => s i * X i j) : matrix (R := R) N d).
    set (c := (fun i => alpha i / s i) : fvec (R := R) N).
    destruct (least_squares_exists Z c) as [x hx].
    pose proof (fst (least_squares_iff_normal Z c x) hx) as ne. unfold normal_equations in ne.
    assert (tr : forall v, matrix_apply (matrix_transpose Z) v = fvec_rec N X (fun i => s i * v i)).
    { intro v. apply path_forall; intro j. rewrite fvec_rec_coord.
      unfold matrix_apply, matrix_transpose, Z. apply sum_fin_ext. intro i. cring_paths. }
    assert (az : matrix_apply Z x = fun i => s i * dot (X i) x).
    { apply path_forall; intro i. unfold matrix_apply, Z, dot. rewrite sum_fin_mult_l.
      apply sum_fin_ext. intro j. cring_paths. }
    assert (hq : quad_comb beta x = fvec_rec N X alpha).
    { refine (_ @ (tr _)^ @ ap _ az^ @ ne @ tr c @ _).
      - unfold quad_comb. apply ap, path_forall; intro i.
        rewrite <- (sqrt_sqrt (beta i) (Rlt_le_incl _ _ (hb i))). unfold s. cring_paths.
      - apply ap, path_forall; intro i. unfold c.
        cfield_paths. repeat split; positivity. }
    exists (orth_proj X x). split; [exact (orth_proj_span X x) |].
    refine (_ @ hq). unfold quad_comb. apply ap, path_forall; intro i.
    rewrite dot_orth_proj. reflexivity.
  Qed.

  (** Exactly one [w] in the span solves [Σₙ βₙ ⟨xₙ, w⟩ xₙ = b]. *)
  Theorem quad_system `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (b : fvec (R := R) d) (hs : span X b)
    : {w : fvec (R := R) d & span X w * (quad_comb beta w = b)}%type.
  Proof.
    assert (hp : IsHProp {w : fvec (R := R) d & span X w * (quad_comb beta w = b)}%type).
    { apply hprop_allpath. intros [w1 [s1 e1]] [w2 [s2 e2]].
      apply path_sigma_hprop. exact (quad_comb_unique beta hb w1 w2 s1 s2 (e1 @ e2^)). }
    refine (Trunc_rec _ hs). intros [a e].
    rewrite <- e. exact (quad_comb_exists beta a hb).
  Qed.

End QuadSystem.

(** * 2. Lemma 18 *)

Section Lemma18.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
    (Q : fvec (R := R) d -> fvec (R := R) d)
    (hQs : forall u v, dot (Q u) v = dot u (Q v))
    (hQi : forall u, Q (Q u) = Q u)
    (hrank : forall z, Q z = z -> (forall i, dot (Q (X i)) z = 0) -> z = 0).

  Let Y := fun i => Q (X i).

  #[local] Existing Instance R_decpaths.

  Lemma range_in_span `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : fvec (R := R) d) (hw : Q w = w) : span Y w.
  Proof.
    apply span_of_perp. intros z hz.
    assert (q0 : Q z = 0).
    { apply hrank; [exact (hQi z) |]. intro i.
      rewrite hQs, hQi, <- hQs. exact (hz i). }
    rewrite <- hw, hQs, q0. exact (dot_zero_r _).
  Qed.

  Lemma in_span_range `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : fvec (R := R) d) (hw : span Y w) : Q w = w.
  Proof.
    set (r := w + - Q w).
    assert (h1 : dot w r = 0).
    { apply (perp_of_span Y w hw). intro i. unfold r, Y. rewrite dot_plus_r, dot_neg_r, !hQs, hQi. cring_paths. }
    assert (h2 : dot (Q w) r = 0).
    { unfold r. rewrite dot_plus_r, dot_neg_r, (hQs w (Q w)), hQi, (dot_comm (Q w) w).
      cring_paths. }
    assert (e : dot r r = 0).
    { unfold r at 1. rewrite dot_plus_l, dot_neg_l, h1, h2. cring_paths. }
    pose proof (dot_self_zero _ e) as z. apply path_forall; intro j.
    pose proof (ap10 z j) as zj. change (w j + - Q w j = 0) in zj. linarith.
  Qed.

  Lemma proj_quad_comb `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) (w : fvec (R := R) d) (hw : Q w = w)
    : Q (quad_comb X beta w) = quad_comb Y beta w.
  Proof.
    apply eq_of_dot_all. intro z.
    rewrite hQs, dot_comm, (@dot_quad_comb _ _ _ ua), (dot_comm _ z), (@dot_quad_comb _ _ _ ua).
    apply sum_fin_ext. intro i. unfold Y.
    rewrite <- (hQs (X i) z), (hQs (X i) w), hw. reflexivity.
  Qed.

  Theorem lemma18 `{lem : ExcludedMiddle} `{ua : Univalence}
      (beta : Fin N -> R) (hb : forall i, 0 < beta i) (r : fvec (R := R) d)
    : {w : fvec (R := R) d & (Q w = w) * (Q (quad_comb X beta w) = Q r)}%type.
  Proof.
    assert (hp : IsHProp {w : fvec (R := R) d
                          & (Q w = w) * (Q (quad_comb X beta w) = Q r)}%type).
    { apply hprop_allpath. intros [w1 [s1 e1]] [w2 [s2 e2]].
      apply path_sigma_hprop.
      apply (quad_comb_unique Y beta hb w1 w2 (range_in_span w1 s1) (range_in_span w2 s2)).
      rewrite <- (proj_quad_comb beta w1 s1), <- (proj_quad_comb beta w2 s2), e1, e2.
      reflexivity. }
    destruct (quad_system Y beta hb (Q r) (range_in_span (Q r) (hQi r))) as [w [sw ew]].
    pose proof (in_span_range w sw) as qw.
    exists w. split; [exact qw |]. rewrite (proj_quad_comb beta w qw). exact ew.
  Qed.

  (** The paper's weights [βₙ = exp(-⟨xₙ, w̃⟩)]. *)
  Corollary lemma18_exp `{lem : ExcludedMiddle} `{ua : Univalence} (wt r : fvec (R := R) d)
    : {w : fvec (R := R) d
       & (Q w = w) * (Q (quad_comb X (fun i => exp (- dot (X i) wt)) w) = Q r)}%type.
  Proof. exact (lemma18 _ (fun i => exp_pos _) r). Qed.

End Lemma18.

(** * 3. Examples *)

Example quad_comb_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (beta : Fin N -> R) (w : fvec (R := R) d) (j : Fin d)
  : quad_comb X beta w j = sum_fin N (fun i => beta i * dot (X i) w * X i j)
  := fvec_rec_coord X _ j.

(** With no points, the span is [0] and so is every [quad_comb]. *)
Example quad_comb_no_points `{Funext} {d : nat} (X : Fin 0 -> fvec (R := R) d)
  (beta : Fin 0 -> R) (w : fvec (R := R) d)
  : quad_comb X beta w = 0
  := idpath.
