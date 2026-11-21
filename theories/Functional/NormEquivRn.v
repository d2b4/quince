(** All norms on [Rⁿ] are equivalent. A norm [nrm] on [Rⁿ] lies
    between two positive multiples of the Euclidean norm [‖·‖]:
    [nrm v ≤ M ‖v‖] with [M = Σⱼ nrm eⱼ + 1] ([norm_le_euclid]), and
    [m ‖v‖ ≤ nrm v] for some [m > 0] ([euclid_le_norm]), where [m] is
    the minimum of [nrm] on the Euclidean unit sphere, compact by
    Heine–Borel. Hence any two norms on [Rⁿ] bound each other
    ([norms_equiv_rn]), every norm on [Rⁿ] is complete
    ([iscomplete_norm_rn]), and every linear map out of [Rⁿ], under any
    norm, into a normed space is bounded ([isboundedlinear_rn]).

    The results take [ExcludedMiddle] (through Heine–Borel and the
    attained minimum) and, through the reals, [Univalence], but no
    choice.

    Original, following Lebl, *Basic Analysis II*, version 6.3
    (2026-05-15), Proposition 8.2.4 and Exercises 8.2.12–8.2.13
    (pp. 32–33), for [Rⁿ] with its standard basis.

    Contents:
    1. Finite sums
    2. The upper bound
    3. The lower bound
    4. Equivalence, completeness and bounded linear maps
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Order.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module ModuleHom FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import Space Metric RealMetric Compact CompactMin RealContinuous
  InnerNorm Hilbert EuclideanCompact CompleteMetric Filter FilterConstructions
  MetricLimit.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Finite sums *)

(** The norm of a finite sum is at most the sum of the norms. *)
Lemma normed_sum_fin_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R) {hF : IsNormedModule F Rabs nF}
    (k : nat) (w : Fin k -> F)
  : nF (sum_fin k w) ≤ sum_fin k (fun j => nF (w j)).
Proof.
  induction k as [| k IH].
  - exact (Rle_rewrite_l (normed_norm_zero Rabs nF)^ (Rle_refl _)).
  - pose proof (IH (fun j => w (inl j))).
    pose proof (normed_triangle (sum_fin k (fun j => w (inl j))) (w (inr tt))).
    change (nF (sum_fin k (fun j => w (inl j)) + w (inr tt))
            ≤ sum_fin k (fun j => nF (w (inl j))) + nF (w (inr tt))).
    linarith.
Qed.

(** A combination [Σ vⱼ wⱼ] has norm at most [(Σ nF wⱼ) ‖v‖]. *)
Lemma normed_combination_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R) {hF : IsNormedModule F Rabs nF}
    {n : nat} (w : Fin n -> F) (v : fvec (R := R) n)
  : nF (sum_fin n (fun j => scalar (v j) (w j)))
      ≤ sum_fin n (fun j => nF (w j)) * inner_norm dot v.
Proof.
  refine (Rle_trans _ _ _ (normed_sum_fin_le nF n _) _).
  refine (Rle_rewrite_r (sum_fin_mult_r _ _ _)^ _).
  apply sum_fin_le. intro j.
  refine (Rle_rewrite_l (normed_scalar _ _)^ _).
  refine (Rle_rewrite_r (Rmult_comm _ _) _).
  exact (Rmult_le_compat_r _ _ _ (normed_nonneg _) (coord_le_norm v j)).
Qed.

(** * 2. The upper bound *)

Section Rn.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (nrm : fvec (R := R) n -> R)
    {hN : IsNormedModule (fvec (R := R) n) Rabs nrm}.

  (** [Σⱼ nrm eⱼ + 1], positive. *)
  Definition norm_upper : R := sum_fin n (fun j => nrm (fbasis n j)) + 1.

  Lemma norm_upper_pos : 0 < norm_upper.
  Proof.
    assert (h : 0 ≤ sum_fin n (fun j => nrm (fbasis n j))).
    { exact (sum_fin_nonneg n (fun j => nrm (fbasis n j)) (fun j => normed_nonneg (fbasis n j))). }
    unfold norm_upper. pose proof Rlt_0_1. linarith.
  Qed.

  Lemma norm_le_euclid (v : fvec (R := R) n) : nrm v ≤ norm_upper * inner_norm dot v.
  Proof.
    pose proof (normed_combination_le nrm (fbasis n) v) as h.
    rewrite <- (fvec_decompose n v) in h.
    pose proof (inner_norm_nonneg dot v). unfold norm_upper.
    refine (Rle_trans _ _ _ h _). apply Rmult_le_compat_r; [assumption |].
    pose proof Rlt_0_1. linarith.
  Qed.

  #[local] Instance open_euclid : Open (fvec (R := R) n) := open_metric (inner_dist dot).
  #[local] Existing Instance open_R.

  (** [nrm] is continuous for the Euclidean metric. *)
  Lemma continuous_norm_euclid : IsContinuous nrm.
  Proof.
    apply (snd (continuous_real_iff (inner_dist dot) _)). intros x e he.
    pose proof norm_upper_pos as hU.
    refine (tr (e * inv norm_upper; (Rdiv_pos _ _ he hU, fun y hy => _))).
    pose proof (normed_triangle_inv Rabs nrm y x) as h1.
    pose proof (norm_le_euclid (y - x)) as h2.
    assert (h3 : inner_norm dot (y - x) = inner_dist dot x y).
    { unfold inner_dist. exact (normed_minus_sym Rabs (inner_norm dot) y x). }
    rewrite h3 in h2.
    pose proof (Rmult_lt_compat_l _ _ _ hU hy) as h4.
    rewrite (decfield_div_cancel _ _ (Rlt_neq _ hU)) in h4. linarith.
  Qed.

(** * 3. The lower bound *)

  (** The Euclidean unit sphere, compact by Heine–Borel. *)
  Definition euclid_sphere : fvec (R := R) n -> HProp
    := fun v => Build_HProp (inner_norm dot v = 1).

  Lemma euclid_sphere_compact : IsCompact euclid_sphere.
  Proof.
    apply (snd (heine_borel_euclid n euclid_sphere)). split.
    - apply (snd (open_metric_iff (inner_dist dot) _)). intros x hx.
      assert (hne : inner_norm dot x - 1 <> 0).
      { intro p. apply hx. cbn. linarith. }
      refine (tr (Rabs (inner_norm dot x - 1); (Rabs_pos_lt _ hne, fun y hy hs => _))).
      cbn in hs. unfold ball in hy; cbn in hy.
      pose proof (normed_triangle_inv Rabs (inner_norm dot) x y) as h.
      change (inner_norm dot (x - y) < Rabs (inner_norm dot x - 1)) in hy.
      rewrite hs in h. exact (Rlt_irrefl _ (Rle_lt_trans _ _ _ h hy)).
    - refine (tr (1 + 1; fun v hv => _)). cbn in hv. unfold ball; cbn.
      change (inner_norm dot (0 - v) < 1 + 1).
      rewrite (normed_minus_sym Rabs (inner_norm dot) 0 v).
      assert (z : v - 0 = v)
        by (apply path_forall; intro i; change (v i - 0 = v i); cring_paths).
      rewrite z, hv. pose proof Rlt_0_1. linarith.
  Qed.

  (** [nrm] has a positive lower bound on the sphere: its minimum there,
      or [1] when the sphere is empty ([n = 0]). *)
  Lemma norm_sphere_bound
    : merely {m : R & ((0 < m) * (forall u, euclid_sphere u -> m ≤ nrm u))%type}.
  Proof.
    destruct (LEM (merely {u : fvec (R := R) n & euclid_sphere u}) _) as [ne | e].
    - pose proof (compact_attains_min (inner_dist dot) nrm continuous_norm_euclid euclid_sphere
                    euclid_sphere_compact ne) as h.
      strip_truncations. destruct h as [p [sp hp]].
      refine (tr (nrm p; (_, hp))).
      destruct (Rle_lt_dec (nrm p) 0) as [le | lt]; [| exact lt].
      pose proof (normed_nonneg (nrm := nrm) p).
      assert (z : nrm p = 0) by linarith.
      pose proof (normed_zero p z) as zp. cbn in sp. rewrite zp in sp.
      rewrite (normed_norm_zero Rabs (inner_norm dot)) in sp.
      pose proof Rlt_0_1 as h1. rewrite <- sp in h1. exact (Empty_rec (Rlt_irrefl _ h1)).
    - exact (tr (1; (Rlt_0_1, fun u hu => Empty_rec (e (tr (u; hu)))))).
  Qed.

  (** Lebl's Exercise 8.2.13 (a), the lower bound: [m ‖v‖ ≤ nrm v]. *)
  Theorem euclid_le_norm
    : merely {m : R & ((0 < m) * (forall v, m * inner_norm dot v ≤ nrm v))%type}.
  Proof.
    pose proof norm_sphere_bound as h. strip_truncations. destruct h as [m [hm hs]].
    refine (tr (m; (hm, fun v => _))).
    pose proof (inner_norm_nonneg dot v) as h0. pose proof (normed_nonneg (nrm := nrm) v) as h1.
    destruct (Rle_lt_dec (inner_norm dot v) 0) as [le | lt].
    - assert (z : inner_norm dot v = 0) by linarith. rewrite z.
      refine (Rle_rewrite_l _ h1). cring_paths.
    - pose proof (Rinv_pos _ lt) as hc.
      assert (one : inner_norm dot v * inv (inner_norm dot v) = 1)
        by exact (Rinv_l _ (Rlt_neq _ lt)).
      assert (s : euclid_sphere (scalar (inv (inner_norm dot v)) v)).
      { cbn. refine (normed_scalar (nrm := inner_norm dot) _ v @ _).
        rewrite (Rabs_right _ (Rlt_le_incl _ _ hc)). refine (_ @ one). cring_paths. }
      pose proof (hs _ s) as h. rewrite (normed_scalar (nrm := nrm)) in h.
      rewrite (Rabs_right _ (Rlt_le_incl _ _ hc)) in h.
      pose proof (Rmult_le_compat_r _ _ _ h0 h) as h2.
      refine (Rle_rewrite_r _ h2).
      refine (_ @ ap (fun t => nrm v * t) one @ _); cring_paths.
  Qed.

  (** * 4. Equivalence, completeness and bounded linear maps *)

  (** Every norm on [Rⁿ] is complete. *)
  Theorem iscomplete_norm_rn : IsComplete (norm_dist nrm).
  Proof.
    intros u cu. pose proof euclid_le_norm as hm. strip_truncations. destruct hm as [m [hm hl]].
    assert (cu' : IsCauchy (inner_dist dot) u).
    { intros e he. pose proof (cu (m * e) (Rmult_lt_0_compat _ _ hm he)) as c.
      strip_truncations. destruct c as [N hN']. refine (tr (N; fun a b ha hb => _)).
      pose proof (hN' a b ha hb) as h. pose proof (hl (u a - u b)) as h'.
      change (inner_norm dot (u a - u b) < e).
      change (nrm (u a - u b) < m * e) in h.
      apply (Rmult_lt_reg_l m _ _ hm). exact (Rle_lt_trans _ _ _ h' h). }
    pose proof (iscomplete_dot u cu') as l. strip_truncations. destruct l as [x l].
    refine (tr (x; _)).
    apply (snd (is_lim_metric_iff (norm_dist nrm) (IsMetric0 := ismetric_norm_dist Rabs nrm)
                 u eventually x)). intros e he.
    pose proof norm_upper_pos as hU.
    pose proof (fst (is_lim_metric_iff (inner_dist dot) u eventually x) l (e * inv norm_upper)
                  (Rdiv_pos _ _ he hU)) as ev.
    refine (filter_imply _ _ _ ev). intros k hk.
    change (inner_norm dot (x - u k) < e * inv norm_upper) in hk.
    change (nrm (x - u k) < e).
    pose proof (norm_le_euclid (x - u k)) as h1.
    pose proof (Rmult_lt_compat_l _ _ _ hU hk) as h2.
    rewrite (decfield_div_cancel _ _ (Rlt_neq _ hU)) in h2. linarith.
  Qed.

  (** Lebl's Proposition 8.2.4 for [Rⁿ] under any norm: a linear map into
      a normed space is bounded. *)
  Theorem isboundedlinear_rn {F : Type} `{Plus F, Zero F, Neg F, Scalar R F} (nF : F -> R)
      {hF : IsNormedModule F Rabs nF} (A : fvec (R := R) n -> F) `{!IsModuleHom (R := R) A}
    : IsBoundedLinear nrm nF A.
  Proof.
    snapply Build_IsBoundedLinear; [exact _ |].
    pose proof euclid_le_norm as hm. strip_truncations. destruct hm as [m [hm hl]].
    pose (S := sum_fin n (fun j => nF (A (fbasis n j)))).
    assert (hS : 0 ≤ S)
      by exact (sum_fin_nonneg n (fun j => nF (A (fbasis n j)))
                (fun j => normed_nonneg (A (fbasis n j)))).
    pose proof (Rinv_pos _ hm) as hi.
    refine (tr (S * inv m; (Rmult_le_pos _ _ hS (Rlt_le_incl _ _ hi), fun v => _))).
    assert (e : A v = sum_fin n (fun j => scalar (v j) (A (fbasis n j)))).
    { refine (ap A (fvec_decompose n v) @ _).
      refine (sum_fin_hom A (modulehom_zero A) (modulehom_plus A) n _ @ _).
      apply ap. apply path_forall. intro j. exact (modulehom_scalar A _ _). }
    rewrite e. refine (Rle_trans _ _ _ (normed_combination_le nF _ v) _).
    fold S. assert (h : inner_norm dot v ≤ inv m * nrm v).
    { pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hi) (hl v)) as h.
      refine (Rle_rewrite_l _ h).
      refine (_ @ ap (fun t => t * inner_norm dot v) (Rinv_l _ (Rlt_neq _ hm)) @ _);
        cring_paths. }
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ hS h)). cring_paths.
  Qed.

End Rn.

(** Lebl's Exercise 8.2.13 (b) for [Rⁿ]: any two norms bound each other. *)
Theorem norms_equiv_rn `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
    (n1 n2 : fvec (R := R) n -> R) {h1 : IsNormedModule (fvec (R := R) n) Rabs n1}
    {h2 : IsNormedModule (fvec (R := R) n) Rabs n2}
  : merely {a : R & {b : R & ((0 < a) * (0 < b)
      * (forall v, (a * n1 v ≤ n2 v) * (n2 v ≤ b * n1 v)))%type}}.
Proof.
  pose proof (euclid_le_norm n1) as l1. pose proof (euclid_le_norm n2) as l2.
  strip_truncations. destruct l1 as [m1 [hm1 hl1]]. destruct l2 as [m2 [hm2 hl2]].
  pose proof (norm_upper_pos n1) as hU1. pose proof (norm_upper_pos n2) as hU2.
  refine (tr (m2 * inv (norm_upper n1); (norm_upper n2 * inv m1;
    (Rdiv_pos _ _ hm2 hU1, Rdiv_pos _ _ hU2 hm1, fun v => (_, _))))).
  - pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hm2 hU1))
                  (norm_le_euclid n1 v)) as h.
    refine (Rle_trans _ _ _ h (Rle_rewrite_l _ (hl2 v))).
    refine ((_ @ ap (fun t => m2 * t * inner_norm dot v)
                   (Rinv_l _ (Rlt_neq _ hU1)) @ _)^); cring_paths.
  - refine (Rle_trans _ _ _ (norm_le_euclid n2 v) _).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rdiv_pos _ _ hU2 hm1)) (hl1 v)) as h.
    refine (Rle_rewrite_l _ h).
    refine (_ @ ap (fun t => norm_upper n2 * t * inner_norm dot v)
                  (Rinv_l _ (Rlt_neq _ hm1)) @ _); cring_paths.
Qed.

(** * 5. Examples *)

(** On [R⁰] the bound [Σⱼ nrm eⱼ + 1] is the empty sum plus one, by
    computation. *)
Example norm_upper_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (nrm : fvec (R := R) 0 -> R) {hN : IsNormedModule (fvec (R := R) 0) Rabs nrm}
  : norm_upper nrm = 0 + 1
  := idpath.

(** The standard basis vectors lie on the Euclidean unit sphere. *)
Example euclid_sphere_fbasis `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (i : Fin n)
  : euclid_sphere (fbasis n i)
  := norm_fbasis_dot i.

(** The Euclidean norm itself is complete, as a case of
    [iscomplete_norm_rn]. *)
Example iscomplete_euclid `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  : IsComplete (norm_dist (inner_norm (dot (n := n))))
  := iscomplete_norm_rn (inner_norm dot).
