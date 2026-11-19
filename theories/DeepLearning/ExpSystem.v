(** The exponential system of Lemma 17: its span condition and
    uniqueness. For points [xₙ] and weights [βₙ], Soudry et al.'s
    Lemma 17 seeks [w̃] with

      [Σₙ βₙ exp(-⟨xₙ, w̃⟩) xₙ = ŵ]                     (eq. 103)

    and [⟨w̃, z⟩ = 0] for every [z] orthogonal to all the [xₙ], the
    paper's "for all [z] with [zᵀ X = 0]": [w̃] lies in the [span] of
    the points ([OrthogonalProjection.perp_of_span] and
    [span_of_perp]). Every combination [Σ aₙ xₙ], [fvec_rec N X a],
    does by definition, and a vector of the span orthogonal to every
    [xₙ] is [0] ([OrthogonalProjection.span_orth_zero]).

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
    2. Uniqueness
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Subgroup Submodule FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct VectorSpace
  OrthogonalProjection.
From Quince.Analysis Require Import Exp.

Local Open Scope hierarchy_scope.

(** * 1. Combinations of the points *)

Section ExpSystem.

  (** [Σₙ aₙ xₙ] is [fvec_rec N X a]; its [j]-th coordinate is
      [Σₙ aₙ xₙⱼ]. *)
  Lemma fvec_rec_coord {d N : nat} (X : Fin N -> fvec (R := R) d) (a : Fin N -> R) (j : Fin d)
    : fvec_rec N X a j = sum_fin N (fun i => a i * X i j).
  Proof.
    exact (sum_fin_hom (fun v : fvec (R := R) d => v j) idpath (fun _ _ => idpath) N _).
  Qed.

  (** The left side of eq. 103, [Σₙ βₙ exp(-⟨xₙ, w⟩) xₙ]. *)
  Definition exp_comb `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d)
      (beta : Fin N -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := fvec_rec N X (fun i => beta i * exp (- dot (X i) w)).

  (** * 2. Uniqueness *)

  (** [exp] increases, so [(e^(-a) - e^(-b)) (a - b) ≤ 0], with
      equality only at [a = b]. *)
  Lemma exp_gap_nonpos `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : (exp (- a) - exp (- b)) * (a - b) ≤ 0.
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
        by cring_paths.
      rewrite p. linarith.
  Qed.

  Lemma exp_gap_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (h : (exp (- a) - exp (- b)) * (a - b) = 0) : a = b.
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
        by cring_paths.
      rewrite p, h in m. linarith.
  Qed.

  Theorem exp_comb_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      (beta : Fin N -> R) (hb : forall i, 0 < beta i)
    (w1 w2 : fvec (R := R) d) (h1 : span X w1) (h2 : span X w2)
    (e : exp_comb X beta w1 = (exp_comb X) beta w2)
    : w1 = w2.
  Proof.
    set (v := w1 + - w2).
    assert (hv : span X v) by exact (subgroup_op_inv (op := plus) (span X) w1 w2 h1 h2).
    set (t := fun i => beta i * ((exp (- dot (X i) w1) - exp (- dot (X i) w2))
                                   * (dot (X i) w1 - dot (X i) w2))).
    assert (st : sum_fin N t = 0).
    { assert (p : dot v (exp_comb X beta w1) - dot v (exp_comb X beta w2) = sum_fin N t).
      { unfold exp_comb. rewrite !(dot_comm v), !dot_fvec_rec_l, <- sum_fin_neg, <- sum_fin_plus.
        apply sum_fin_ext. intro i. unfold t, v.
        rewrite dot_plus_r, dot_neg_r. cring_paths. }
      rewrite <- p, e. cring_paths. }
    assert (nt : forall i, 0 ≤ - t i).
    { intro i. unfold t. pose proof (exp_gap_nonpos (dot (X i) w1) (dot (X i) w2)) as g.
      assert (m : beta i * ((exp (- dot (X i) w1) - exp (- dot (X i) w2))
                              * (dot (X i) w1 - dot (X i) w2)) ≤ beta i * 0)
        by (apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (hb i)) | exact g]).
      rewrite Ring.ring_mult_0_r in m. linarith. }
    assert (z : forall i, - t i = 0).
    { apply (sum_fin_nonneg_zero N (fun i => - t i) nt).
      rewrite sum_fin_neg, st. cring_paths. }
    assert (ho : forall i, dot (X i) v = 0).
    { intro i. pose proof (z i) as zi. unfold t in zi.
      assert (g : (exp (- dot (X i) w1) - exp (- dot (X i) w2))
                    * (dot (X i) w1 - dot (X i) w2) = 0).
      { pose proof (hb i) as bi.
        set (G := (exp (- dot (X i) w1) - exp (- dot (X i) w2))
                    * (dot (X i) w1 - dot (X i) w2)) in *.
        assert (bg : beta i * G = 0) by linarith.
        assert (p : G = / beta i * (beta i * G))
          by (cfield_paths; repeat split; positivity).
        rewrite p, bg. cring_paths. }
      pose proof (exp_gap_zero _ _ g) as q. unfold v.
      rewrite dot_plus_r, dot_neg_r, q. cring_paths. }
    pose proof (span_orth_zero X v hv ho) as v0.
    apply path_forall; intro j. pose proof (ap10 v0 j) as vj.
    change (w1 j + - w2 j = 0) in vj. linarith.
  Qed.

End ExpSystem.

(** * 3. Examples *)

Example exp_comb_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (beta : Fin N -> R) (w : fvec (R := R) d) (j : Fin d)
  : exp_comb X beta w j = sum_fin N (fun i => beta i * exp (- dot (X i) w) * X i j)
  := fvec_rec_coord X _ j.
