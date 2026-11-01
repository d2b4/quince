(** The linear system of Lemma 18. For points [xₙ] and weights
    [βₙ > 0], the map [w ↦ Σₙ βₙ ⟨xₙ, w⟩ xₙ] ([quad_comb]) is one to
    one on the span of the points ([ExpSystem.InDataSpan]) and onto it:
    for every [b] in the span exactly one [w] in the span has
    [Σₙ βₙ ⟨xₙ, w⟩ xₙ = b] ([quad_system]).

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
    exactly one [w] with [Q w = w] has
    [Q Σₙ βₙ ⟨xₙ, w⟩ xₙ = Q r]. On the range of [Q], [⟨xₙ, w⟩] is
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
    Dependencies: DeepLearning ExpSystem; Analysis Exp, Sqrt;
    LinearAlgebra DotProduct, EuclideanNorm, VectorSpace,
    OrthogonalProjection, LeastSquares; Combinatorics ListSum,
    FiniteSum, FiniteSumRing; Algebra Module, FreeModule, Matrix,
    MatrixRing, MatrixTranspose; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy FinSets, Operations,
    Notations, OrderedSquares; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm VectorSpace
  OrthogonalProjection LeastSquares.
From Quince.Analysis Require Import Exp Sqrt.
From Quince.DeepLearning Require Import ExpSystem.

Local Open Scope hierarchy_scope.

(** Two vectors with the same products with every vector are equal. *)
Lemma eq_of_dot_all `{Funext} {d : nat} (u v : fvec (R := R) d)
  (h : forall z, dot u z = dot v z)
  : u = v.
Proof.
  assert (e : dot (u + - v) (u + - v) = 0)
    by (rewrite dot_plus_l, dot_neg_l, (h (u + - v)); ring_paths).
  pose proof (dot_self_zero _ e) as z. apply path_forall; intro j.
  pose proof (ap10 z j) as zj. change (u j + - v j = 0) in zj. linarith.
Qed.

(** * 1. The system on the span *)

Section QuadSystem.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [Σₙ βₙ ⟨xₙ, w⟩ xₙ]. *)
  Definition quad_comb (beta : Fin N -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := lin_comb X (fun i => beta i * dot (X i) w).

  Lemma dot_quad_comb (beta : Fin N -> R) (v w : fvec (R := R) d)
    : dot v (quad_comb beta w) = sum_fin N (fun i => beta i * dot (X i) w * dot (X i) v).
  Proof.
    unfold quad_comb. rewrite dot_lin_comb. apply sum_fin_ext. intro i.
    rewrite (dot_comm v). reflexivity.
  Qed.

  Theorem quad_comb_unique (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (w1 w2 : fvec (R := R) d) (h1 : InDataSpan X w1) (h2 : InDataSpan X w2)
    (e : quad_comb beta w1 = quad_comb beta w2)
    : w1 = w2.
  Proof.
    set (v := w1 + - w2).
    assert (hv : InDataSpan X v) by exact (in_span_plus X _ _ h1 (in_span_neg X _ h2)).
    set (t := fun i => beta i * (dot (X i) v * dot (X i) v)).
    assert (st : sum_fin N t = 0).
    { assert (p : dot v (quad_comb beta w1) - dot v (quad_comb beta w2) = sum_fin N t).
      { rewrite !dot_quad_comb, <- sum_fin_neg, <- sum_fin_plus.
        apply sum_fin_ext. intro i. unfold t, v. rewrite !dot_plus_r, !dot_neg_r. ring_paths. }
      rewrite <- p, e. ring_paths. }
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
        by (field_paths; exact (Rlt_Req_neq' _ (hb i))).
      rewrite p, zi. ring_paths. }
    pose proof (in_span_orth_zero X v hv ho) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (w1 j + - w2 j = 0) in vj. linarith.
  Qed.

  #[local] Existing Instance R_decpaths.

  Lemma in_span_orth_proj (x : fvec (R := R) d) : InDataSpan X (orth_proj X x).
  Proof.
    intros z hz. rewrite dot_comm.
    exact (dot_span_zero X z (fun j => dot_comm _ _ @ hz j) _ (orth_proj_span X x)).
  Qed.

  Lemma dot_orth_proj (x : fvec (R := R) d) (i : Fin N)
    : dot (X i) (orth_proj X x) = dot (X i) x.
  Proof.
    pose proof (orth_proj_residual X x i) as r.
    rewrite dot_comm, dot_plus_r, dot_neg_r in r. linarith.
  Qed.

  Theorem quad_comb_exists (beta alpha : Fin N -> R) (hb : forall i, 0 < beta i)
    : {w : fvec (R := R) d & InDataSpan X w * (quad_comb beta w = lin_comb X alpha)}%type.
  Proof.
    set (s := fun i => sqrt (beta i)).
    assert (hs : forall i, 0 < s i) by (intro i; exact (sqrt_lt_pos _ (hb i))).
    set (Z := (fun i j => s i * X i j) : matrix (R := R) N d).
    set (c := (fun i => alpha i / s i) : fvec (R := R) N).
    destruct (least_squares_exists Z c) as [x hx].
    pose proof (fst (least_squares_iff_normal Z c x) hx) as ne. unfold normal_equations in ne.
    assert (tr : forall v, matrix_apply (matrix_transpose Z) v = lin_comb X (fun i => s i * v i)).
    { intro v. apply path_forall; intro j. unfold matrix_apply, matrix_transpose, lin_comb, Z.
      apply sum_fin_ext. intro i. ring_paths. }
    assert (az : matrix_apply Z x = fun i => s i * dot (X i) x).
    { apply path_forall; intro i. unfold matrix_apply, Z, dot. rewrite sum_fin_mult_l.
      apply sum_fin_ext. intro j. ring_paths. }
    assert (hq : quad_comb beta x = lin_comb X alpha).
    { refine (_ @ (tr _)^ @ ap _ az^ @ ne @ tr c @ _).
      - unfold quad_comb. apply ap, path_forall; intro i.
        rewrite <- (sqrt_sqrt (beta i) (Rlt_le_incl _ _ (hb i))). unfold s. ring_paths.
      - apply ap, path_forall; intro i. unfold c.
        field_paths. exact (Rlt_Req_neq' _ (hs i)). }
    exists (orth_proj X x). split; [exact (in_span_orth_proj x) |].
    refine (_ @ hq). unfold quad_comb. apply ap, path_forall; intro i.
    rewrite dot_orth_proj. reflexivity.
  Qed.

  (** A vector in the span is a combination of the points. *)
  Lemma in_span_lin_comb_merely (b : fvec (R := R) d) (hb : InDataSpan X b)
    : merely {alpha : Fin N -> R & b = lin_comb X alpha}.
  Proof.
    assert (p : orth_proj X b = b).
    { apply eq_of_dot_all. intro z.
      assert (oz : orth_proj X b + - b = 0).
      { apply (in_span_orth_zero X).
        - exact (in_span_plus X _ _ (in_span_orth_proj b) (in_span_neg X _ hb)).
        - intro i. rewrite dot_plus_r, dot_neg_r, dot_orth_proj. ring_paths. }
      pose proof (ap (fun v => dot v z) oz) as q. cbn beta in q.
      rewrite dot_plus_l, dot_neg_l, dot_zero_l in q. linarith. }
    pose proof (orth_proj_span X b) as s. rewrite p in s. strip_truncations.
    destruct s as [a e]. apply tr. exists a. rewrite <- e.
    apply eq_of_dot_all. intro z. rewrite dot_fvec_rec_l, dot_comm, dot_lin_comb.
    apply sum_fin_ext. intro i. rewrite dot_comm. reflexivity.
  Qed.

  (** Exactly one [w] in the span solves [Σₙ βₙ ⟨xₙ, w⟩ xₙ = b]. *)
  Theorem quad_system (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (b : fvec (R := R) d) (hs : InDataSpan X b)
    : {w : fvec (R := R) d & InDataSpan X w * (quad_comb beta w = b)}%type.
  Proof.
    assert (hp : IsHProp {w : fvec (R := R) d & InDataSpan X w * (quad_comb beta w = b)}%type).
    { apply hprop_allpath. intros [w1 [s1 e1]] [w2 [s2 e2]].
      apply path_sigma_hprop. exact (quad_comb_unique beta hb w1 w2 s1 s2 (e1 @ e2^)). }
    refine (Trunc_rec _ (in_span_lin_comb_merely b hs)). intros [a e].
    rewrite e. exact (quad_comb_exists beta a hb).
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

  Lemma range_in_span (w : fvec (R := R) d) (hw : Q w = w) : InDataSpan Y w.
  Proof.
    intros z hz.
    assert (q0 : Q z = 0).
    { apply hrank; [exact (hQi z) |]. intro i.
      rewrite hQs, hQi, <- hQs. exact (hz i). }
    rewrite <- hw, hQs, q0. exact (dot_zero_r _).
  Qed.

  Lemma in_span_range (w : fvec (R := R) d) (hw : InDataSpan Y w) : Q w = w.
  Proof.
    set (r := w + - Q w).
    assert (h1 : dot w r = 0).
    { apply hw. intro i. unfold r, Y. rewrite dot_plus_r, dot_neg_r, !hQs, hQi. ring_paths. }
    assert (h2 : dot (Q w) r = 0).
    { unfold r. rewrite dot_plus_r, dot_neg_r, (hQs w (Q w)), hQi, (dot_comm (Q w) w).
      ring_paths. }
    assert (e : dot r r = 0).
    { unfold r at 1. rewrite dot_plus_l, dot_neg_l, h1, h2. ring_paths. }
    pose proof (dot_self_zero _ e) as z. apply path_forall; intro j.
    pose proof (ap10 z j) as zj. change (w j + - Q w j = 0) in zj. linarith.
  Qed.

  Lemma proj_quad_comb (beta : Fin N -> R) (w : fvec (R := R) d) (hw : Q w = w)
    : Q (quad_comb X beta w) = quad_comb Y beta w.
  Proof.
    apply eq_of_dot_all. intro z.
    rewrite hQs, dot_comm, dot_quad_comb, (dot_comm _ z), dot_quad_comb.
    apply sum_fin_ext. intro i. unfold Y.
    rewrite <- (hQs (X i) z), (hQs (X i) w), hw. reflexivity.
  Qed.

  Theorem lemma18 (beta : Fin N -> R) (hb : forall i, 0 < beta i) (r : fvec (R := R) d)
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
  Corollary lemma18_exp (wt r : fvec (R := R) d)
    : {w : fvec (R := R) d
       & (Q w = w) * (Q (quad_comb X (fun i => exp (- dot (X i) wt)) w) = Q r)}%type.
  Proof. exact (lemma18 _ (fun i => exp_pos _) r). Qed.

End Lemma18.

(** * 3. Examples *)

Example quad_comb_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (beta : Fin N -> R) (w : fvec (R := R) d) (j : Fin d)
  : quad_comb X beta w j = sum_fin N (fun i => beta i * dot (X i) w * X i j)
  := idpath.

(** With no points, the span is [0] and so is every [quad_comb]. *)
Example quad_comb_no_points `{Funext} {d : nat} (X : Fin 0 -> fvec (R := R) d)
  (beta : Fin 0 -> R) (w : fvec (R := R) d)
  : quad_comb X beta w = 0
  := idpath.
