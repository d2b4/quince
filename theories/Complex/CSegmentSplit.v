(** What the primitive along a line gives: on a convex set where [f] is
    continuous, the integrals along segments exist, reversing a segment negates
    its integral, a segment's integral is the sum of its two parts, and round
    three collinear points the integral is zero. Also the bound of an integral
    along a segment, and the integral of a map with a primitive.

    Original, over Complex/CSegment; T. Tao, Math 246A, Notes 3 (2016-10-02),
    for the segments of a triangle.

    Contents:
    1. Reversing, splitting, collinear points
    2. The bound, and a map with a primitive

    Layer: Complex.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Integral Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPathIntegral CPathPrimitive
  CSegment.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Split.

  (** * 1. Reversing, splitting, collinear points *)

  Lemma segment_integral_exists `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z w : C)
    (hf : forall t, 0 ≤ t -> t ≤ 1 -> C_continuous_at f (Csegment z w t))
    : {I : C & has_segment_integral f z w I}.
  Proof. exact (path_integral_exists f _ _ 0 1 nil (IsC1Piece_segment z w) hf). Qed.

  Lemma has_segment_integral_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : C -> C) (z w I J : C)
    (hI : has_segment_integral f z w I) (hJ : has_segment_integral f z w J) : I = J.
  Proof. exact (C_has_integral_unique _ 0 1 I J hI hJ). Qed.

  Lemma line_0 `{ua : Univalence} (a b : C) : a + C_of_R 0 * (b - a) = a.
  Proof. apply path_C; cbn; cring_paths. Qed.

  Lemma line_1 `{ua : Univalence} (a b : C) : a + C_of_R 1 * (b - a) = b.
  Proof. apply path_C; cbn; cring_paths. Qed.

  Section Convex.
    Context (f : C -> C) (D : C -> Type)
      (conv : forall a b t, D a -> D b -> 0 ≤ t -> t ≤ 1 -> D (Csegment a b t)).

    Lemma convex_segment_exists `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z) (a b : C) (ha : D a) (hb : D b)
      : {I : C & has_segment_integral f a b I}.
    Proof.
      exact (segment_integral_exists f a b (fun t t0 t1 => hc _ (conv a b t ha hb t0 t1))).
    Qed.

    (** Three points of a line, given by their parameters in [[0, 1]]. *)
    Lemma segment_primitive_on `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z) (a b : C) (ha : D a) (hb : D b)
      : {G : R -> C & forall u v, 0 ≤ u -> u ≤ 1 -> 0 ≤ v -> v ≤ 1
          -> has_segment_integral f (Csegment a b u) (Csegment a b v) (G v - G u)}.
    Proof.
      exact (segment_line f a (b - a) 0 1 (Rlt_le_incl _ _ Rlt_0_1)
               (fun t t0 t1 => hc _ (conv a b t ha hb t0 t1))).
    Qed.

    Lemma segment_reverse `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z) (a b : C) (I J : C) (ha : D a) (hb : D b)
      (hI : has_segment_integral f a b I) (hJ : has_segment_integral f b a J) : J = - I.
    Proof.
      destruct (segment_primitive_on hc a b ha hb) as [G HG].
      pose proof Rlt_0_1 as P. pose proof (Rlt_le_incl _ _ P) as P'.
      pose proof (HG 0 1 (Rle_refl _) P' P' (Rle_refl _)) as H1.
      pose proof (HG 1 0 P' (Rle_refl _) (Rle_refl _) P') as H2.
      rewrite Csegment_0, Csegment_1 in H1, H2.
      rewrite (has_segment_integral_unique _ _ _ _ _ hI H1),
        (has_segment_integral_unique _ _ _ _ _ hJ H2).
      cring_paths.
    Qed.

    Lemma segment_split `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z)
        (a b : C) (s : R) (I J K : C) (ha : D a) (hb : D b)
      (s0 : 0 ≤ s) (s1 : s ≤ 1)
      (hI : has_segment_integral f a (Csegment a b s) I)
      (hJ : has_segment_integral f (Csegment a b s) b J)
      (hK : has_segment_integral f a b K) : K = I + J.
    Proof.
      destruct (segment_primitive_on hc a b ha hb) as [G HG].
      pose proof Rlt_0_1 as P. pose proof (Rlt_le_incl _ _ P) as P'.
      pose proof (HG 0 s (Rle_refl _) P' s0 s1) as H1.
      pose proof (HG s 1 s0 s1 P' (Rle_refl _)) as H2.
      pose proof (HG 0 1 (Rle_refl _) P' P' (Rle_refl _)) as H3.
      rewrite Csegment_0 in H1, H3. rewrite Csegment_1 in H2, H3.
      rewrite (has_segment_integral_unique _ _ _ _ _ hI H1),
        (has_segment_integral_unique _ _ _ _ _ hJ H2),
        (has_segment_integral_unique _ _ _ _ _ hK H3).
      cring_paths.
    Qed.

    (** Round three points of one line the integral is zero. *)
    Theorem segment_collinear `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z) (a d : C) (t1 t2 : R) (I J K : C)
      (ha : D a) (hb : D (a + C_of_R t1 * d)) (hc' : D (a + C_of_R t2 * d))
      (hI : has_segment_integral f a (a + C_of_R t1 * d) I)
      (hJ : has_segment_integral f (a + C_of_R t1 * d) (a + C_of_R t2 * d) J)
      (hK : has_segment_integral f (a + C_of_R t2 * d) a K)
      : I + J + K = 0.
    Proof.
      pose (l := fun t => a + C_of_R t * d).
      assert (e0 : l 0 = a) by (apply path_C; unfold l; cbn; cring_paths).
      assert (h0 : D (l 0)) by (rewrite e0; exact ha).
      pose (lo := Rmin 0 (Rmin t1 t2)). pose (hi := Rmax 0 (Rmax t1 t2)).
      assert (Dlo : D (l lo)).
      { unfold lo. refine (Rmin_case (fun t => D (l t)) _ _ h0 _).
        exact (Rmin_case (fun t => D (l t)) _ _ hb hc'). }
      assert (Dhi : D (l hi)).
      { unfold hi. refine (Rmax_case (fun t => D (l t)) _ _ h0 _).
        exact (Rmax_case (fun t => D (l t)) _ _ hb hc'). }
      assert (l0 : lo ≤ 0) by exact (Rmin_l _ _).
      assert (l1 : lo ≤ t1) by exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _)).
      assert (l2 : lo ≤ t2) by exact (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _)).
      assert (u0 : 0 ≤ hi) by exact (Rmax_l _ _).
      assert (u1 : t1 ≤ hi) by exact (Rle_trans _ _ _ (Rmax_l _ _) (Rmax_r _ _)).
      assert (u2 : t2 ≤ hi) by exact (Rle_trans _ _ _ (Rmax_r _ _) (Rmax_r _ _)).
      assert (lh : lo ≤ hi) by exact (Rle_trans _ _ _ l0 u0).
      assert (Dl : forall t, lo ≤ t -> t ≤ hi -> D (l t)).
      { intros t t0 t3. destruct (Rle_lt_dec hi lo) as [q | q].
        - assert (et : t = lo) by exact (Rle_antisym _ _ (Rle_trans _ _ _ t3 q) t0).
          rewrite et. exact Dlo.
        - assert (P : 0 < hi - lo) by linarith.
          pose (s := (t - lo) / (hi - lo)).
          assert (et : lo + s * (hi - lo) = t) by (unfold s; cfield_lra).
          assert (es : l (lo + s * (hi - lo)) = Csegment (l lo) (l hi) s).
          { apply path_C; unfold l, Csegment; cbn; cring_paths. }
          rewrite et in es. rewrite es. refine (conv _ _ _ Dlo Dhi _ _).
          + exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ t - lo) (Rlt_le_incl _ _ (Rinv_pos _ P))).
          + assert (e1 : 1 - s = (hi - t) / (hi - lo)) by (unfold s; cfield_lra).
            assert (n1 : 0 ≤ (hi - t) / (hi - lo))
              by exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ hi - t)
                          (Rlt_le_incl _ _ (Rinv_pos _ P))).
            rewrite <- e1 in n1. linarith. }
      destruct (segment_line f a d lo hi lh (fun t t0 t3 => hc _ (Dl t t0 t3))) as [G HG].
      pose proof (HG 0 t1 l0 u0 l1 u1) as H1.
      pose proof (HG t1 t2 l1 u1 l2 u2) as H2.
      pose proof (HG t2 0 l2 u2 l0 u0) as H3.
      assert (e0' : a + C_of_R 0 * d = a) by exact e0.
      rewrite e0' in H1, H3.
      rewrite (has_segment_integral_unique _ _ _ _ _ hI H1),
        (has_segment_integral_unique _ _ _ _ _ hJ H2),
        (has_segment_integral_unique _ _ _ _ _ hK H3).
      cring_paths.
    Qed.

    Corollary segment_collinear_at `{lem : ExcludedMiddle} `{ua : Univalence}
        (hc : forall z, D z -> C_continuous_at f z) (a b c d : C) (t1 t2 : R) (I J K : C)
      (ha : D a) (hb : D b) (hc' : D c)
      (eb : b = a + C_of_R t1 * d) (ec : c = a + C_of_R t2 * d)
      (hI : has_segment_integral f a b I) (hJ : has_segment_integral f b c J)
      (hK : has_segment_integral f c a K) : I + J + K = 0.
    Proof.
      destruct eb^, ec^. exact (segment_collinear hc a d t1 t2 I J K ha hb hc' hI hJ hK).
    Qed.
  End Convex.

  (** * 2. The bound, and a map with a primitive *)

  Lemma segment_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : C -> C) (z w I : C) (M : R) (h : has_segment_integral f z w I)
    (hM : forall t, 0 ≤ t -> t ≤ 1 -> Cmod (f (Csegment z w t)) ≤ M)
    : Cmod I ≤ M * Cmod (w - z).
  Proof.
    assert (P : 0 ≤ 1) by exact (Rlt_le_incl _ _ Rlt_0_1).
    assert (L : path_length (Csegment' z w) 0 1 (Cmod (w - z))).
    { unshelve eexists.
      - exact (Riemann_integrable_const (Cmod (w - z)) 0 1 P).
      - refine (RiemannInt_const (Cmod (w - z)) 0 1 _ @ _). cring_paths. }
    exact (path_integral_bound f _ _ 0 1 M _ I P h L hM).
  Qed.

  Lemma segment_primitive `{lem : ExcludedMiddle} `{ua : Univalence} (F f : C -> C) (z w : C)
    (hF : forall t, 0 ≤ t -> t ≤ 1 -> C_derivable_pt_lim F (Csegment z w t) (f (Csegment z w t)))
    (hf : forall t, 0 ≤ t -> t ≤ 1 -> C_continuous_at f (Csegment z w t))
    : has_segment_integral f z w (F w - F z).
  Proof.
    pose proof (path_integral_primitive F f _ _ 0 1 nil (IsC1Piece_segment z w) hF hf) as Q.
    rewrite Csegment_0, Csegment_1 in Q. exact Q.
  Qed.

  Lemma segment_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (k z w : C) : has_segment_integral (fun _ => k) z w (k * w - k * z).
  Proof.
    assert (hF : forall u, C_derivable_pt_lim (fun v => k * v) u k).
    { intro u. refine (C_limit_value _ _ _ _ _
                         (C_derivable_pt_lim_scal k _ _ _ (C_derivable_pt_lim_id u))).
      cring_paths. }
    exact (segment_primitive (fun u => k * u) (fun _ => k) z w
             (fun t _ _ => hF _) (fun t _ _ => C_limit_const k _)).
  Qed.
End Split.
