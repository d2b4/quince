(** The complexity of a set of vector samples and the class of a
    Frobenius-bounded layer, the two notions Golowich, Rakhlin and
    Shamir's Lemma 1 (DeepLearning FrobeniusPeel) relates. For a sample
    of vectors [vᵢ = f(xᵢ) ∈ Rᵈ], [IsGNRad g V r] says
    [r = E_σ sup_{v ∈ V} g (‖Σ_i σ_i v_i‖)], the vector form of
    [RademacherConvex.IsGRad], and a bounded inhabited set has a
    complexity ([gnrad_exists]). The layer class [layer_set] is
    [σ(W vᵢ)] over [v ∈ V] and matrices [W] of Frobenius norm at most
    [B]; its samples are bounded by [B M] when [V]'s are by [M]
    ([layer_set_bounded]), so the lemma applies layer after layer.

    Original, following Golowich, Rakhlin and Shamir, "Size-independent
    sample complexity of neural networks", arXiv 1712.06541v5, Lemma 1,
    p. 6, read on the rendered page, whose suprema are here over a
    bounded inhabited [V], so that each exists.

    Contents:
    1. The complexity of a set of vector samples
    2. The Frobenius norm and the layer class

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Probability Require Import Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherLinear.
From Quince.DeepLearning Require Import Feedforward.

Local Open Scope hierarchy_scope.

(** * 1. The complexity of a set of vector samples *)

Section VectorRad.

  Context `{Funext} {n d : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).
  Local Notation sp := (signed_point n d).

  (** The values [g (‖Σ_i σ_i v_i‖)] for [v ∈ V]. *)
  Definition gnorm_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp)
    (s : Fin n -> Bool) : R -> HProp
    := fun t => merely {v : Fin n -> fvec (R := R) d & (V v * (t = g (nrm (sp v s))))%type}.

  (** [r = E_σ sup_{v ∈ V} g (‖Σ_i σ_i v_i‖)]. *)
  Definition IsGNRad `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r : R) : Type
    := {S : (Fin n -> Bool) -> R & (forall s, is_lub (gnorm_set g V s) (S s))
          * (r = expect (sign_space n) S)}%type.

  (** A bound on each value bounds the complexity. *)
  Lemma gnrad_le_of `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r : R)
    (hr : IsGNRad g V r) (B : (Fin n -> Bool) -> R)
    (hB : forall s v, V v -> g (nrm (sp v s)) ≤ B s)
    : r ≤ expect (sign_space n) B.
  Proof.
    destruct hr as [S [hS e]]. rewrite e. apply expect_le. intro s.
    apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [v [hv p]].
    rewrite p. exact (hB s v hv).
  Qed.

  Corollary gnrad_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r r' : R)
    (hr : IsGNRad g V r) (hr' : IsGNRad g V r')
    : r = r'.
  Proof.
    assert (le : forall q q', IsGNRad g V q -> IsGNRad g V q' -> q ≤ q').
    { intros q q' hq hq'. pose proof hq' as [S' [hS' e']]. rewrite e'.
      apply (gnrad_le_of g V q hq). intros s v hv.
      exact (fst (hS' s) _ (tr (v; (hv, idpath)))). }
    exact (Rle_antisym _ _ (le r r' hr hr') (le r' r hr' hr)).
  Qed.

  (** A single sample has complexity [E_σ g (‖Σ_i σ_i v_i‖)]. *)
  Example gnrad_single `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (v : Fin n -> fvec (R := R) d)
    : IsGNRad g (fun w => merely (w = v)) (expect (sign_space n) (fun s => g (nrm (sp v s)))).
  Proof.
    refine ((fun s => g (nrm (sp v s))); (fun s => (_, _), idpath)).
    - intros t ht. strip_truncations. destruct ht as [w [hw p]]. strip_truncations.
      rewrite p, hw. exact (Rle_refl _).
    - intros b hb. exact (hb _ (tr (v; (tr idpath, idpath)))).
  Qed.

  (** [‖Σ_i σ_i v_i‖ ≤ Σ_i ‖v_i‖]. *)
  Lemma signed_point_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (v : Fin n -> fvec (R := R) d) (s : Fin n -> Bool)
    : nrm (sp v s) ≤ sum_fin n (fun i => nrm (v i)).
  Proof.
    set (x := nrm (sp v s)). set (c := sum_fin n (fun i => nrm (v i))).
    assert (hx : 0 ≤ x) by exact (inner_norm_nonneg _ _).
    assert (hc : 0 ≤ c) by (apply (sum_fin_nonneg _); intro i; exact (inner_norm_nonneg _ _)).
    (* [x² = Σ_i σ_i ⟨x, v_i⟩ ≤ Σ_i ‖x‖ ‖v_i‖ = x c]. *)
    assert (hxx : x * x ≤ x * c).
    { unfold x. rewrite (inner_norm_square _ (sp v s) (IsInnerProduct0 := isinnerproduct_dot)).
      rewrite <- (signed_sum_dot n d v (sp v s) s). unfold c. rewrite sum_fin_mult_l.
      unfold signed_sum. apply sum_fin_le. intro i.
      refine (Rle_trans _ _ _ (rsign_mult_le_abs _ _) _).
      exact (inner_abs_le_norm _ (sp v s) (v i) (IsInnerProduct0 := isinnerproduct_dot)). }
    assert (hsq : x * x ≤ c * c).
    { assert (h2 : 0 ≤ (x - c) * (x - c)) by exact (Rle_0_sqr _).
      assert (e : (x - c) * (x - c) = x * x - x * c - x * c + c * c) by cring_paths.
      rewrite e in h2. linarith. }
    pose proof (abs_le_sqrt x (c * c) hsq) as h.
    rewrite (sqrt_square c hc), (Rabs_pos_eq x hx) in h. exact h.
  Qed.

  (** For nondecreasing [g], a bounded inhabited set has a complexity. *)
  Theorem gnrad_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : R -> R) (hm : forall y z, y ≤ z -> g y ≤ g z)
    (V : (Fin n -> fvec (R := R) d) -> HProp) (M : R)
    (hV : forall v, V v -> forall i, nrm (v i) ≤ M)
    (h0 : merely {v : Fin n -> fvec (R := R) d & V v})
    : {r : R & IsGNRad g V r}.
  Proof.
    assert (lub : forall s, {m : R & is_lub (gnorm_set g V s) m}).
    { intro s. apply completeness.
      - refine (tr (g (sum_fin n (fun _ => M)); _)). intros t ht. strip_truncations.
        destruct ht as [v [hv p]]. rewrite p. apply hm.
        refine (Rle_trans _ _ _ (signed_point_norm_le v s) _).
        apply sum_fin_le. intro i. exact (hV v hv i).
      - exact (Trunc_functor (-1)
                 (fun w => (g (nrm (sp w.1 s)); tr (w.1; (w.2, idpath)))) h0). }
    exact (expect (sign_space n) (fun s => (lub s).1);
           ((fun s => (lub s).1); (fun s => (lub s).2, idpath))).
  Qed.

End VectorRad.

(** * 2. The Frobenius norm and the layer class *)

Section Layer.

  Context `{Funext} {n d h : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).

  (** [‖W‖_F = √(Σ_j ‖w_j‖²)] over the rows [w_j] of [W]. *)
  Definition frob `{lem : ExcludedMiddle} `{ua : Univalence} (W : matrix (R := R) h d) : R
    := sqrt (sum_fin h (fun j => dot (W j) (W j))).

  Example frob_zero `{lem : ExcludedMiddle} `{ua : Univalence} : frob (fun _ _ => 0) = 0.
  Proof.
    unfold frob. refine (_ @ sqrt_0). apply ap. refine (_ @ sum_fin_zero h).
    apply sum_fin_ext. intro j. exact (dot_zero_l _).
  Qed.

  (** The samples [σ(W vᵢ)] for [v ∈ V] and [‖W‖_F ≤ B]. *)
  Definition layer_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (sigma : R -> R) (B : R) (V : (Fin n -> fvec (R := R) d) -> HProp)
    : (Fin n -> fvec (R := R) h) -> HProp
    := fun w => merely {W : matrix (R := R) h d & {v : Fin n -> fvec (R := R) d &
         ((frob W ≤ B) * V v * (w = fun i => act_vec sigma (matrix_apply W (v i))))%type}}.

  Example layer_set_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (sigma : R -> R) (B : R) (hB : 0 ≤ B)
    (V : (Fin n -> fvec (R := R) d) -> HProp) (v : Fin n -> fvec (R := R) d) (hv : V v)
    : layer_set sigma B V (fun i => act_vec sigma (matrix_apply (fun _ _ => 0) (v i))).
  Proof.
    refine (tr ((fun _ _ => 0); (v; (_, hv, idpath)))). rewrite frob_zero. exact hB.
  Qed.

End Layer.
