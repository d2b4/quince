(** Peeling a Frobenius-bounded layer inside a convex nondecreasing
    function: Golowich, Rakhlin and Shamir's Lemma 1. For a sample of
    vectors [vᵢ = f(xᵢ) ∈ Rᵈ], [IsGNRad g V r] says
    [r = E_σ sup_{v ∈ V} g (‖Σ_i σ_i v_i‖)], the vector form of
    [RademacherConvex.IsGRad]. If [σ] is [1]-Lipschitz and positively
    homogeneous and [g ≥ 0] is convex and nondecreasing, then the class
    [σ(W vᵢ)] over [v ∈ V] and matrices [W] of Frobenius norm at most
    [B] satisfies
    [E sup g(‖Σ σᵢ σ(W vᵢ)‖) ≤ 2 E sup g(B ‖Σ σᵢ vᵢ‖)] ([gnrad_peel]).

    The proof follows the paper's. For one sign vector, the rows [w_j]
    of [W] rescaled to norm [‖W‖_F] give one row [u] with
    [‖Σ σᵢ σ(W vᵢ)‖ ≤ |Σ σᵢ σ(u · vᵢ)|] ([peel_point]): positive
    homogeneity turns row [j]'s coordinate into [‖w_j‖ / ‖W‖_F] times
    the rescaled row's, and the row with the largest value bounds the
    rest. Then [g(|z|) ≤ g(z) + g(-z)] and flipping every sign give the
    factor [2], [RademacherConvex.gurad_contract] removes [σ], and
    Cauchy-Schwarz bounds [u · Σ σᵢ vᵢ] by [B ‖Σ σᵢ vᵢ‖]. A bounded
    inhabited set has a complexity ([gnrad_exists]), and the layer's
    samples are bounded by [B M] when [V]'s are by [M]
    ([layer_set_bounded]), so the lemma applies layer after layer.

    Original, following Golowich, Rakhlin and Shamir, "Size-independent
    sample complexity of neural networks", arXiv 1712.06541v5, Lemma 1,
    p. 6, read on the rendered page, and its proof, pp. 6-7, read in the
    LaTeX source. Here [V] is bounded and inhabited, so that each
    supremum exists; the paper's supremum over [‖w‖ = R] is one over
    [‖u‖ ≤ B].

    Contents:
    1. The complexity of a set of vector samples
    2. The Frobenius norm and the layer class
    3. One sign vector: picking a row
    4. The lemma

    Layer: DeepLearning.
    Dependencies: Learning SignAverage, RademacherSet, RademacherSetOps,
    RademacherLinear, RademacherConvex; DeepLearning Feedforward;
    Probability FiniteSpace, Expectation; Analysis Sqrt, FiniteArgmax,
    ConvexFunction; Topology InnerNorm; LinearAlgebra DotProduct,
    EuclideanNorm; Algebra Module, FreeModule, Matrix, MatrixRing;
    Combinatorics FiniteSum, FiniteSumRing, ListSum; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, Completeness; Numbers
    Linarith; Hierarchy FinSets, Operations, Notations, CompleteField;
    HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations CompleteField HPropLattice
  Subsets.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Sqrt FiniteArgmax ConvexFunction.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherSetOps RademacherLinear
  RademacherConvex.
From Quince.DeepLearning Require Import Feedforward.

Local Open Scope hierarchy_scope.

(** * 1. The complexity of a set of vector samples *)

Section VectorRad.

  Context `{Funext} {n d : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).
  Local Notation sp := (signed_point n d).

  (** The values [g (‖Σ_i σ_i v_i‖)] for [v ∈ V]. *)
  Definition gnorm_set (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp)
    (s : Fin n -> Bool) : R -> HProp
    := fun t => merely {v : Fin n -> fvec (R := R) d & (V v * (t = g (nrm (sp v s))))%type}.

  (** [r = E_σ sup_{v ∈ V} g (‖Σ_i σ_i v_i‖)]. *)
  Definition IsGNRad (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r : R) : Type
    := {S : (Fin n -> Bool) -> R & (forall s, is_lub (gnorm_set g V s) (S s))
          * (r = expect (sign_space n) S)}%type.

  (** A bound on each value bounds the complexity. *)
  Lemma gnrad_le_of (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r : R)
    (hr : IsGNRad g V r) (B : (Fin n -> Bool) -> R)
    (hB : forall s v, V v -> g (nrm (sp v s)) ≤ B s)
    : r ≤ expect (sign_space n) B.
  Proof.
    destruct hr as [S [hS e]]. rewrite e. apply expect_le. intro s.
    apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [v [hv p]].
    rewrite p. exact (hB s v hv).
  Qed.

  Corollary gnrad_unique (g : R -> R) (V : (Fin n -> fvec (R := R) d) -> HProp) (r r' : R)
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
  Example gnrad_single (g : R -> R) (v : Fin n -> fvec (R := R) d)
    : IsGNRad g (fun w => merely (w = v)) (expect (sign_space n) (fun s => g (nrm (sp v s)))).
  Proof.
    refine ((fun s => g (nrm (sp v s))); (fun s => (_, _), idpath)).
    - intros t ht. strip_truncations. destruct ht as [w [hw p]]. strip_truncations.
      rewrite p, hw. exact (Rle_refl _).
    - intros b hb. exact (hb _ (tr (v; (tr idpath, idpath)))).
  Qed.

  (** [‖Σ_i σ_i v_i‖ ≤ Σ_i ‖v_i‖]. *)
  Lemma signed_point_norm_le (v : Fin n -> fvec (R := R) d) (s : Fin n -> Bool)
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
      assert (e : (x - c) * (x - c) = x * x - x * c - x * c + c * c) by ring_paths.
      rewrite e in h2. linarith. }
    pose proof (abs_le_sqrt x (c * c) hsq) as h.
    rewrite (sqrt_square c hc), (Rabs_pos_eq x hx) in h. exact h.
  Qed.

  (** For nondecreasing [g], a bounded inhabited set has a complexity. *)
  Theorem gnrad_exists (g : R -> R) (hm : forall y z, y ≤ z -> g y ≤ g z)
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
  Definition frob (W : matrix (R := R) h d) : R
    := sqrt (sum_fin h (fun j => dot (W j) (W j))).

  Example frob_zero : frob (fun _ _ => 0) = 0.
  Proof.
    unfold frob. refine (_ @ sqrt_0). apply ap. refine (_ @ sum_fin_zero h).
    apply sum_fin_ext. intro j. exact (dot_zero_l _).
  Qed.

  (** The samples [σ(W vᵢ)] for [v ∈ V] and [‖W‖_F ≤ B]. *)
  Definition layer_set (sigma : R -> R) (B : R) (V : (Fin n -> fvec (R := R) d) -> HProp)
    : (Fin n -> fvec (R := R) h) -> HProp
    := fun w => merely {W : matrix (R := R) h d & {v : Fin n -> fvec (R := R) d &
         ((frob W ≤ B) * V v * (w = fun i => act_vec sigma (matrix_apply W (v i))))%type}}.

  Example layer_set_zero (sigma : R -> R) (B : R) (hB : 0 ≤ B)
    (V : (Fin n -> fvec (R := R) d) -> HProp) (v : Fin n -> fvec (R := R) d) (hv : V v)
    : layer_set sigma B V (fun i => act_vec sigma (matrix_apply (fun _ _ => 0) (v i))).
  Proof.
    refine (tr ((fun _ _ => 0); (v; (_, hv, idpath)))). rewrite frob_zero. exact hB.
  Qed.

End Layer.

(** * 3. One sign vector: picking a row *)

Section Pick.

  Context `{Funext} {n d : nat} (sigma : R -> R)
    (hhom : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
    (v : Fin n -> fvec (R := R) d) (s : Fin n -> Bool).

  Local Notation nrm := (inner_norm (dot (n := d))).
  (** [Σ_i σ_i σ(u · v_i)] for a row [u]. *)
  Local Notation b u := (signed_sum s (fun i => sigma (dot u (v i)))).

  Lemma sigma_zero : sigma 0 = 0.
  Proof.
    refine (_ @ (hhom 0 0 (Rle_refl 0)) @ _); apply ap || idtac; ring_paths.
  Qed.

  (** A row of norm [0] contributes [0]. *)
  Lemma row_norm_zero (u : fvec (R := R) d) (hu : nrm u = 0) : b u = 0.
  Proof.
    assert (e : u = 0).
    { apply (dot_self_zero _). rewrite <- (inner_norm_square _ u (IsInnerProduct0 := isinnerproduct_dot)).
      rewrite hu. ring_paths. }
    rewrite e. refine (_ @ signed_sum_zero s). apply ap, path_forall. intro i.
    rewrite (dot_zero_l _). exact sigma_zero.
  Qed.

  (** Row [w] rescaled to norm [F]: [F |b w| = ‖w‖ |b u|]. *)
  Lemma row_rescale (w : fvec (R := R) d) (F : R) (hF : 0 ≤ F)
    : {u : fvec (R := R) d & prod (nrm u ≤ F) (F * Rabs (b w) = nrm w * Rabs (b u))}.
  Proof.
    destruct (R_decpaths (nrm w) 0) as [e | ne].
    - exists 0. split.
      + rewrite (inner_norm_zero _ (IsInnerProduct0 := isinnerproduct_dot)). exact hF.
      + rewrite (row_norm_zero w e), e, Rabs_R0. ring_paths.
    - assert (hp : 0 < nrm w).
      { destruct (Rle_lt_dec (nrm w) 0) as [l | l]; [| exact l].
        elim (ne (Rle_antisym _ _ l (inner_norm_nonneg _ _))). }
      set (c := F * / nrm w).
      assert (hc : 0 ≤ c) by exact (Rmult_le_pos _ _ hF (Rlt_le_incl _ _ (Rinv_pos _ hp))).
      assert (ec : nrm w * c = F).
      { unfold c. transitivity ((nrm w * / nrm w) * F); [ring_paths |].
        rewrite (Rinv_l _ ne). ring_paths. }
      exists (scalar c w). split.
      + rewrite (inner_norm_scalar _ c w (IsInnerProduct0 := isinnerproduct_dot)), (Rabs_pos_eq c hc).
        rewrite Rmult_comm, ec. exact (Rle_refl _).
      + assert (eb : b (scalar c w) = c * b w).
        { rewrite <- signed_sum_scale. apply ap, path_forall. intro i.
          rewrite (dot_scalar_l _). exact (hhom c _ hc). }
        rewrite eb, Rabs_mult, (Rabs_pos_eq c hc), <- ec. ring_paths.
  Qed.

  (** Some row [u] with [‖u‖ ≤ B] has [‖Σ σᵢ σ(W vᵢ)‖ ≤ |Σ σᵢ σ(u · vᵢ)|]. *)
  Lemma peel_point {h : nat} (W : matrix (R := R) h d) (B : R) (hW : frob W ≤ B)
    : {u : fvec (R := R) d & ((nrm u ≤ B)
        * (inner_norm (dot (n := h))
             (signed_point n h (fun i => act_vec sigma (matrix_apply W (v i))) s)
           ≤ Rabs (b u)))%type}.
  Proof.
    set (F := frob W).
    assert (hF : 0 ≤ F) by exact (sqrt_pos _).
    set (u := fun j => (row_rescale (W j) F hF).1).
    assert (hu : forall j, nrm (u j) ≤ F) by (intro j; exact (fst (row_rescale (W j) F hF).2)).
    assert (hu2 : forall j, F * Rabs (b (W j)) = nrm (W j) * Rabs (b (u j)))
      by (intro j; exact (snd (row_rescale (W j) F hF).2)).
    assert (e : inner_norm (dot (n := h))
                  (signed_point n h (fun i => act_vec sigma (matrix_apply W (v i))) s)
                = sqrt (sum_fin h (fun j => b (W j) * b (W j))))
      by exact (inner_norm_at _ _).
    rewrite e.
    assert (hsum : 0 ≤ sum_fin h (fun j => dot (W j) (W j)))
      by (apply (sum_fin_nonneg _); intro j; exact (dot_self_nonneg _)).
    assert (eF : F * F = sum_fin h (fun j => dot (W j) (W j))) by exact (sqrt_sqrt _ hsum).
    assert (er : forall j, nrm (W j) * nrm (W j) = dot (W j) (W j))
      by (intro j; exact (inner_norm_square _ _ (IsInnerProduct0 := isinnerproduct_dot))).
    destruct h as [| h'].
    { exists 0. split.
      - rewrite (inner_norm_zero _ (IsInnerProduct0 := isinnerproduct_dot)).
        exact (Rle_trans _ _ _ hF hW).
      - rewrite (sqrt_0 : sqrt (sum_fin 0 _) = 0). exact (Rabs_pos _). }
    destruct (fin_argmax h' (fun j => Rabs (b (u j)))) as [k hk].
    exists (u k). split; [exact (Rle_trans _ _ _ (hu k) hW) |].
    set (K := Rabs (b (u k))).
    assert (hK : 0 ≤ K) by exact (Rabs_pos _).
    refine (Rle_trans _ _ _ _ (Rle_of_eq _ _ (sqrt_square K hK))).
    apply sqrt_le_mono; [apply (sum_fin_nonneg _); intro j; exact (Rle_0_sqr _) |].
    destruct (R_decpaths F 0) as [z | nz].
    - (* Every row has norm [0], so every coordinate is [0]. *)
      assert (hz : forall j, b (W j) = 0).
      { intro j. apply row_norm_zero.
        assert (hj : nrm (W j) * nrm (W j) ≤ 0).
        { rewrite er. refine (Rle_trans _ _ _ (sum_fin_term_le _ _ (fun j => dot_self_nonneg (W j)) j) _).
          rewrite <- eF, z. apply Rle_of_eq. ring_paths. }
        pose proof (abs_le_sqrt _ _ hj) as ha. rewrite sqrt_0, (Rabs_pos_eq _ (inner_norm_nonneg _ _)) in ha.
        exact (Rle_antisym _ _ ha (inner_norm_nonneg _ _)). }
      refine (Rle_trans _ _ _ (Rle_of_eq _ _ (_ @ sum_fin_zero (S h'))) (Rle_0_sqr K)).
      apply sum_fin_ext. intro j. rewrite hz. ring_paths.
    - assert (hp : 0 < F * F).
      { assert (hp1 : 0 < F).
        { destruct (Rle_lt_dec F 0) as [l | l]; [| exact l]. elim (nz (Rle_antisym _ _ l hF)). }
        exact (Rmult_lt_0_compat _ _ hp1 hp1). }
      apply (Rmult_le_reg_l (F * F)); [exact hp |].
      rewrite sum_fin_mult_l.
      refine (Rle_trans _ (sum_fin (S h') (fun j => K * K * dot (W j) (W j))) _ _ _).
      2: { rewrite <- sum_fin_mult_l, <- eF. apply Rle_of_eq. ring_paths. }
      (* [F² b_j² = (‖w_j‖ |b(u_j)|)² ≤ ‖w_j‖² K²]. *)
      apply sum_fin_le. intro j.
      assert (e1 : F * F * (b (W j) * b (W j)) = (F * Rabs (b (W j))) * (F * Rabs (b (W j)))).
      { rewrite <- (Rabs_square (b (W j))). ring_paths. }
      rewrite e1, hu2, <- er.
      assert (h1 : 0 ≤ nrm (W j) * Rabs (b (u j)))
        by exact (Rmult_le_pos _ _ (inner_norm_nonneg _ _) (Rabs_pos _)).
      assert (h2 : nrm (W j) * Rabs (b (u j)) ≤ nrm (W j) * K)
        by exact (Rmult_le_compat_l _ _ _ (inner_norm_nonneg _ _) (hk j)).
      assert (h3 : (nrm (W j) * Rabs (b (u j))) * (nrm (W j) * Rabs (b (u j)))
                   ≤ (nrm (W j) * K) * (nrm (W j) * K)).
      { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ h1 h2) _).
        exact (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ h1 h2) h2). }
      refine (Rle_trans _ _ _ h3 (Rle_of_eq _ _ _)). ring_paths.
  Qed.

End Pick.

(** * 4. The lemma *)

Section Peel.

  Context `{Funext} {n d h : nat}.

  Local Notation nrm := (inner_norm (dot (n := d))).

  (** [g(|z|) ≤ g(z) + g(-z)] for [g ≥ 0] nondecreasing. *)
  Lemma abs_le_both (g : R -> R) (hg : forall y, 0 ≤ g y) (hm : forall y z, y ≤ z -> g y ≤ g z)
    (z : R)
    : g (Rabs z) ≤ g z + g (- z).
  Proof.
    destruct (Rle_lt_dec 0 z) as [l | l].
    - rewrite (Rabs_pos_eq z l). pose proof (hg (- z)). linarith.
    - rewrite (Rabs_left z l). pose proof (hg z). linarith.
  Qed.

  (** Golowich, Rakhlin and Shamir's Lemma 1:
      [E sup g(‖Σ σᵢ σ(W vᵢ)‖) ≤ 2 E sup g(B ‖Σ σᵢ vᵢ‖)] over [v ∈ V] and
      [‖W‖_F ≤ B]. *)
  Theorem gnrad_peel (g : R -> R) (hg : forall y, 0 ≤ g y) (hc : IsConvexOn ⊤ g)
    (hm : forall y z, y ≤ z -> g y ≤ g z)
    (sigma : R -> R) (hhom : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
    (hlip : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
    (B : R) (hB : 0 ≤ B) (V : (Fin n -> fvec (R := R) d) -> HProp) (M : R)
    (hV : forall v, V v -> forall i, nrm (v i) ≤ M)
    (h0 : merely {v : Fin n -> fvec (R := R) d & V v})
    (r r' : R) (hr : IsGNRad (d := h) g (layer_set sigma B V) r)
    (hr' : IsGNRad (fun t => g (B * t)) V r')
    : r ≤ 2 * r'.
  Proof.
    (* The rows [u] with [‖u‖ ≤ B], applied to the samples. *)
    set (U := fun a : Fin n -> R => merely {u : fvec (R := R) d & {v : Fin n -> fvec (R := R) d &
            ((nrm u ≤ B) * V v * (a = fun i => dot u (v i)))%type}}).
    assert (s0 : sigma 0 = 0) by exact (sigma_zero sigma hhom).
    assert (hsa : forall y, Rabs (sigma y) ≤ Rabs y).
    { intro y. pose proof (hlip y 0) as l. rewrite s0 in l.
      rewrite (ap Rabs (ltac:(ring_paths) : sigma y - 0 = sigma y)),
        (ap Rabs (ltac:(ring_paths) : y - 0 = y)) in l. exact l. }
    assert (hU : forall a, U a -> forall i, Rabs (a i) ≤ B * M).
    { intros a ha i. strip_truncations. destruct ha as [u [v [[hu hv] ea]]]. rewrite ea.
      refine (Rle_trans _ _ _ (inner_abs_le_norm _ u (v i) (IsInnerProduct0 := isinnerproduct_dot)) _).
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (inner_norm_nonneg _ _) hu) _).
      exact (Rmult_le_compat_l _ _ _ hB (hV v hv i)). }
    assert (hU0 : merely {a : Fin n -> R & U a}).
    { strip_truncations. destruct h0 as [v hv].
      refine (tr ((fun i => dot 0 (v i)); tr (0; (v; (_, hv, idpath))))).
      rewrite (inner_norm_zero _ (IsInnerProduct0 := isinnerproduct_dot)). exact hB. }
    destruct (gurad_exists g hm (image_set (fun a i => sigma (a i)) U) (B * M)) as [r1 hr1].
    { intros a ha i. strip_truncations. destruct ha as [a0 [ha0 ea]]. rewrite ea.
      exact (Rle_trans _ _ _ (hsa _) (hU a0 ha0 i)). }
    { strip_truncations. destruct hU0 as [a ha]. exact (tr (_; tr (a; (ha, idpath)))). }
    destruct (gurad_exists g hm (image_set (fun a i => 1 * a i) U) (B * M)) as [r2 hr2].
    { intros a ha i. strip_truncations. destruct ha as [a0 [ha0 ea]]. rewrite ea. cbn.
      rewrite Rmult_1_l. exact (hU a0 ha0 i). }
    { strip_truncations. destruct hU0 as [a ha]. exact (tr (_; tr (a; (ha, idpath)))). }
    (* Removing [σ]. *)
    assert (h12 : r1 ≤ r2).
    { refine (gurad_contract g hc hm U (B * M) hU hU0 (fun _ => sigma) 1
                (Rlt_le_incl _ _ Rlt_0_1) (fun _ => s0) _ r2 r1 hr2 hr1).
      intros i y z. rewrite Rmult_1_l. exact (hlip y z). }
    (* One row, and the factor [2] from [g(|z|) ≤ g(z) + g(-z)]. *)
    assert (hb : r ≤ r1 + r1).
    { pose proof hr1 as [S1 [hS1 e1]].
      refine (Rle_trans _ _ _ (gnrad_le_of g _ r hr (fun s => S1 s + S1 (sign_flip s)) _) _).
      - intros s w hw. strip_truncations. destruct hw as [W [v [[hW hv] ew]]]. rewrite ew.
        destruct (peel_point sigma hhom v s W B hW) as [u [hu hle]].
        set (a := fun i => dot u (v i)).
        assert (ha : U a) by exact (tr (u; (v; (hu, hv, idpath)))).
        set (z := signed_sum s (fun i => sigma (a i))).
        assert (hz1 : g z ≤ S1 s)
          by exact (fst (hS1 s) _ (tr ((fun i => sigma (a i)); (tr (a; (ha, idpath)), idpath)))).
        assert (hz2 : g (- z) ≤ S1 (sign_flip s)).
        { unfold z. rewrite <- signed_sum_flip.
          exact (fst (hS1 (sign_flip s)) _
                   (tr ((fun i => sigma (a i)); (tr (a; (ha, idpath)), idpath)))). }
        refine (Rle_trans _ _ _ (hm _ _ hle) _).
        refine (Rle_trans _ _ _ (abs_le_both g hg hm z) _). linarith.
      - rewrite expect_plus, (expect_sign_flip S1), <- e1. exact (Rle_refl _). }
    (* Cauchy-Schwarz: [u · Σ σᵢ vᵢ ≤ B ‖Σ σᵢ vᵢ‖]. *)
    assert (h2' : r2 ≤ r').
    { pose proof hr' as [S' [hS' e']]. rewrite e'.
      apply (gurad_le_of g _ r2 hr2 S'). intros s a ha. strip_truncations.
      destruct ha as [a0 [ha0 ea]]. strip_truncations. destruct ha0 as [u [v [[hu hv] ea0]]].
      rewrite ea, ea0.
      assert (e1 : signed_sum s (fun i => 1 * dot u (v i)) = dot u (signed_point n d v s)).
      { rewrite signed_sum_scale, Rmult_1_l. exact (signed_sum_dot n d v u s). }
      cbn. rewrite e1.
      refine (Rle_trans _ _ _ (hm _ _ _) (fst (hS' s) _ (tr (v; (hv, idpath))))).
      refine (Rle_trans _ _ _ (inner_le_norm _ u _ (IsInnerProduct0 := isinnerproduct_dot)) _).
      exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg _ _) hu). }
    linarith.
  Qed.

  (** The layer's samples are bounded: [‖σ(W vᵢ)‖ ≤ ‖W‖_F ‖vᵢ‖ ≤ B M]. *)
  Lemma layer_set_bounded (sigma : R -> R) (hsa : forall y, Rabs (sigma y) ≤ Rabs y)
    (B : R) (hB : 0 ≤ B) (V : (Fin n -> fvec (R := R) d) -> HProp) (M : R)
    (hV : forall v, V v -> forall i, nrm (v i) ≤ M)
    (w : Fin n -> fvec (R := R) h) (hw : layer_set sigma B V w) (i : Fin n)
    : inner_norm (dot (n := h)) (w i) ≤ B * M.
  Proof.
    strip_truncations. destruct hw as [W [v [[hW hv] ew]]]. rewrite ew.
    set (x := v i). set (F := frob W).
    assert (hF : 0 ≤ F) by exact (sqrt_pos _).
    assert (hx : 0 ≤ nrm x) by exact (inner_norm_nonneg _ _).
    assert (hsum : 0 ≤ sum_fin h (fun j => dot (W j) (W j)))
      by (apply (sum_fin_nonneg _); intro j; exact (dot_self_nonneg _)).
    assert (eF : F * F = sum_fin h (fun j => dot (W j) (W j))) by exact (sqrt_sqrt _ hsum).
    refine (Rle_trans _ (F * nrm x) _ _ _).
    2: { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ hx hW) _).
         exact (Rmult_le_compat_l _ _ _ hB (hV v hv i)). }
    rewrite (inner_norm_at _ _).
    rewrite <- (sqrt_square (F * nrm x) (Rmult_le_pos _ _ hF hx)).
    apply sqrt_le_mono; [exact (dot_self_nonneg _) |].
    assert (e2 : F * nrm x * (F * nrm x)
                 = sum_fin h (fun j => nrm (W j) * nrm (W j) * (nrm x * nrm x))).
    { transitivity ((F * F) * (nrm x * nrm x)); [ring_paths |]. rewrite eF, sum_fin_mult_r.
      apply sum_fin_ext. intro j.
      rewrite (inner_norm_square _ (W j) (IsInnerProduct0 := isinnerproduct_dot)). reflexivity. }
    (* [σ(w_j · x)² ≤ (w_j · x)² ≤ ‖w_j‖² ‖x‖²]. *)
    rewrite e2. apply sum_fin_le. intro j.
    change (sigma (dot (W j) x) * sigma (dot (W j) x) ≤ nrm (W j) * nrm (W j) * (nrm x * nrm x)).
    rewrite <- (Rabs_square (sigma _)).
    assert (h1 : Rabs (sigma (dot (W j) x)) ≤ nrm (W j) * nrm x)
      by exact (Rle_trans _ _ _ (hsa _)
                  (inner_abs_le_norm _ _ _ (IsInnerProduct0 := isinnerproduct_dot))).
    assert (h0 : 0 ≤ Rabs (sigma (dot (W j) x))) by exact (Rabs_pos _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ h0 h1) _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ h0 h1) h1) _).
    apply Rle_of_eq. ring_paths.
  Qed.

End Peel.
