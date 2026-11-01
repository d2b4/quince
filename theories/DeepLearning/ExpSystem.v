(** The exponential system of Lemma 17: its span condition and
    uniqueness. For points [xₙ] and weights [βₙ], Soudry et al.'s
    Lemma 17 seeks [w̃] with

      [Σₙ βₙ exp(-⟨xₙ, w̃⟩) xₙ = ŵ]                     (eq. 103)

    and [⟨w̃, z⟩ = 0] for every [z] orthogonal to all the [xₙ]
    ([InDataSpan], the paper's "for all [z] with [zᵀ X = 0]"). Every
    combination [Σ aₙ xₙ] meets that condition ([in_span_lin_comb]),
    and a vector meeting it and orthogonal to every [xₙ] is [0]
    ([in_span_orth_zero]: take [z] the vector itself).

    The solution is unique ([exp_comb_unique]) for positive [β]: if
    [w₁], [w₂] both meet the span condition and give the same left
    side, pair the difference of the sides with [w₁ - w₂]. The result
    is [Σ βₙ (e^(-aₙ) - e^(-bₙ)) (aₙ - bₙ)] with [aₙ = ⟨xₙ, w₁⟩],
    [bₙ = ⟨xₙ, w₂⟩], a sum of terms at most [0], each [0] only where
    [aₙ = bₙ], since [exp] increases ([exp_gap_nonpos]). So [w₁ - w₂]
    is orthogonal to every [xₙ] and lies in the span: it is [0]. The
    paper proves uniqueness by strict convexity of its potential in
    coordinates; the monotonicity argument needs no Hessian.
    Existence is [ExpSystemExists].

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.4, Lemma 17 and eq. 103
    (p. 39).

    Contents:
    1. Combinations of the points
    2. The span condition
    3. Uniqueness
    4. Examples

    Layer: DeepLearning.
    Dependencies: Analysis Exp; LinearAlgebra DotProduct,
    EuclideanNorm; Combinatorics ListSum, FiniteSum,
    FiniteSumRing; Algebra
    Module, FreeModule; Reals Axioms, Derived, Ring, Order,
    Inequalities; Numbers Linarith; Hierarchy FinSets, Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp.

Local Open Scope hierarchy_scope.

(** * 1. Combinations of the points *)

Section ExpSystem.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [Σₙ aₙ xₙ]. *)
  Definition lin_comb (a : Fin N -> R) : fvec (R := R) d
    := fun j => sum_fin N (fun i => a i * X i j).

  Lemma dot_lin_comb (v : fvec (R := R) d) (a : Fin N -> R)
    : dot v (lin_comb a) = sum_fin N (fun i => a i * dot v (X i)).
  Proof.
    unfold lin_comb.
    rewrite (sum_fin_hom_pointwise (dot v) (dot_zero_r v) (fun f g => dot_plus_r v f g) N
               (fun i j => a i * X i j)).
    apply sum_fin_ext. intro i.
    change (fun j => a i * X i j) with (scalar (a i) (X i)).
    exact (dot_scalar_r _ _ _).
  Qed.

  (** The left side of eq. 103, [Σₙ βₙ exp(-⟨xₙ, w⟩) xₙ]. *)
  Definition exp_comb (beta : Fin N -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := lin_comb (fun i => beta i * exp (- dot (X i) w)).

  (** * 2. The span condition *)

  (** [w] is orthogonal to every [z] orthogonal to all the points: [w]
      lies in their span. *)
  Definition InDataSpan (w : fvec (R := R) d) : Type
    := forall z, (forall i, dot (X i) z = 0) -> dot w z = 0.

  Lemma in_span_lin_comb (a : Fin N -> R) : InDataSpan (lin_comb a).
  Proof.
    intros z hz. rewrite dot_comm, dot_lin_comb.
    rewrite (sum_fin_ext N _ (fun _ => 0)).
    - exact (sum_fin_zero N).
    - intro i. rewrite dot_comm, hz. ring_paths.
  Qed.

  Lemma in_span_plus (v w : fvec (R := R) d) (hv : InDataSpan v) (hw : InDataSpan w)
    : InDataSpan (v + w).
  Proof. intros z hz. rewrite dot_plus_l, (hv z hz), (hw z hz). ring_paths. Qed.

  Lemma in_span_scalar (c : R) (w : fvec (R := R) d) (hw : InDataSpan w)
    : InDataSpan (scalar c w).
  Proof. intros z hz. rewrite dot_scalar_l, (hw z hz). ring_paths. Qed.

  Lemma in_span_neg (w : fvec (R := R) d) (hw : InDataSpan w) : InDataSpan (- w).
  Proof. intros z hz. rewrite dot_neg_l, (hw z hz). ring_paths. Qed.

  Lemma in_span_zero : InDataSpan 0.
  Proof. intros z hz. exact (dot_zero_l z). Qed.

  Lemma in_span_orth_zero (w : fvec (R := R) d) (hw : InDataSpan w)
    (ho : forall i, dot (X i) w = 0)
    : w = 0.
  Proof. exact (dot_self_zero w (hw w ho)). Qed.

  (** * 3. Uniqueness *)

  (** [exp] increases, so [(e^(-a) - e^(-b)) (a - b) ≤ 0], with
      equality only at [a = b]. *)
  Lemma exp_gap_nonpos (a b : R) : (exp (- a) - exp (- b)) * (a - b) ≤ 0.
  Proof.
    destruct (Rle_lt_dec a b) as [k | k].
    - assert (e : exp (- b) ≤ exp (- a)).
      { destruct (Rle_lt_dec b a) as [k2 | k2].
        - assert (p : a = b) by (apply Rle_antisym; assumption). destruct p.
          exact (Rle_refl _).
        - apply Rlt_le_incl, exp_increasing. linarith. }
      assert (g : 0 ≤ exp (- a) - exp (- b)) by linarith.
      assert (m : (exp (- a) - exp (- b)) * (a - b) ≤ (exp (- a) - exp (- b)) * 0)
        by (apply Rmult_le_compat_l; [exact g | linarith]).
      rewrite Ring.ring_mult_0_r in m. exact m.
    - assert (e : exp (- a) < exp (- b)) by (apply exp_increasing; linarith).
      assert (m : (exp (- b) - exp (- a)) * 0 ≤ (exp (- b) - exp (- a)) * (a - b))
        by (apply Rmult_le_compat_l; linarith).
      rewrite Ring.ring_mult_0_r in m.
      assert (p : (exp (- a) - exp (- b)) * (a - b) = - ((exp (- b) - exp (- a)) * (a - b)))
        by ring_paths.
      rewrite p. linarith.
  Qed.

  Lemma exp_gap_zero (a b : R) (h : (exp (- a) - exp (- b)) * (a - b) = 0) : a = b.
  Proof.
    destruct (Rle_lt_dec a b) as [k | k].
    - destruct (Rle_lt_dec b a) as [k2 | k2]; [exact (Rle_antisym _ _ k k2) |].
      apply Empty_rec.
      assert (e : exp (- b) < exp (- a)) by (apply exp_increasing; linarith).
      assert (m : (exp (- a) - exp (- b)) * (a - b) < (exp (- a) - exp (- b)) * 0)
        by (apply Rmult_lt_compat_l; linarith).
      rewrite Ring.ring_mult_0_r, h in m. exact (Rlt_irrefl _ m).
    - apply Empty_rec.
      assert (e : exp (- a) < exp (- b)) by (apply exp_increasing; linarith).
      assert (m : (exp (- b) - exp (- a)) * 0 < (exp (- b) - exp (- a)) * (a - b))
        by (apply Rmult_lt_compat_l; linarith).
      rewrite Ring.ring_mult_0_r in m.
      assert (p : (exp (- b) - exp (- a)) * (a - b) = - ((exp (- a) - exp (- b)) * (a - b)))
        by ring_paths.
      rewrite p, h in m. linarith.
  Qed.

  Theorem exp_comb_unique (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (w1 w2 : fvec (R := R) d) (h1 : InDataSpan w1) (h2 : InDataSpan w2)
    (e : exp_comb beta w1 = exp_comb beta w2)
    : w1 = w2.
  Proof.
    set (v := w1 + - w2).
    assert (hv : InDataSpan v) by exact (in_span_plus _ _ h1 (in_span_neg _ h2)).
    set (t := fun i => beta i * ((exp (- dot (X i) w1) - exp (- dot (X i) w2))
                                   * (dot (X i) w1 - dot (X i) w2))).
    assert (st : sum_fin N t = 0).
    { assert (p : dot v (exp_comb beta w1) - dot v (exp_comb beta w2) = sum_fin N t).
      { unfold exp_comb. rewrite !dot_lin_comb, <- sum_fin_neg, <- sum_fin_plus.
        apply sum_fin_ext. intro i. unfold t, v.
        rewrite (dot_comm (w1 + - w2)), dot_plus_r, dot_neg_r. ring_paths. }
      rewrite <- p, e. ring_paths. }
    assert (nt : forall i, 0 ≤ - t i).
    { intro i. unfold t. pose proof (exp_gap_nonpos (dot (X i) w1) (dot (X i) w2)) as g.
      assert (m : beta i * ((exp (- dot (X i) w1) - exp (- dot (X i) w2))
                              * (dot (X i) w1 - dot (X i) w2)) ≤ beta i * 0)
        by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (hb i)) | exact g]).
      rewrite Ring.ring_mult_0_r in m. linarith. }
    assert (z : forall i, - t i = 0).
    { apply (sum_fin_nonneg_zero N (fun i => - t i) nt).
      rewrite sum_fin_neg, st. ring_paths. }
    assert (ho : forall i, dot (X i) v = 0).
    { intro i. pose proof (z i) as zi. unfold t in zi.
      assert (g : (exp (- dot (X i) w1) - exp (- dot (X i) w2))
                    * (dot (X i) w1 - dot (X i) w2) = 0).
      { pose proof (hb i) as bi.
        set (G := (exp (- dot (X i) w1) - exp (- dot (X i) w2))
                    * (dot (X i) w1 - dot (X i) w2)) in *.
        assert (bg : beta i * G = 0) by linarith.
        assert (p : G = / beta i * (beta i * G))
          by (field_paths; exact (Rlt_Req_neq' _ bi)).
        rewrite p, bg. ring_paths. }
      pose proof (exp_gap_zero _ _ g) as q. unfold v.
      rewrite dot_plus_r, dot_neg_r, q. ring_paths. }
    pose proof (in_span_orth_zero v hv ho) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (w1 j + - w2 j = 0) in vj. linarith.
  Qed.

End ExpSystem.

(** * 4. Examples *)

Example lin_comb_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (a : Fin N -> R) (j : Fin d)
  : lin_comb X a j = sum_fin N (fun i => a i * X i j)
  := idpath.

Example exp_comb_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (beta : Fin N -> R) (w : fvec (R := R) d) (j : Fin d)
  : exp_comb X beta w j = sum_fin N (fun i => beta i * exp (- dot (X i) w) * X i j)
  := idpath.

Example in_data_span_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (w : fvec (R := R) d)
  : InDataSpan X w = forall z, (forall i, dot (X i) z = 0) -> dot w z = 0
  := idpath.
