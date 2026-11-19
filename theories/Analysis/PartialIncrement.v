(** The increment of a map [Rⁿ → R] bounded through its partial
    derivatives. If at every point [y] of the box
    [{y | |y j - x j| ≤ |h j| for all j}] the partial derivative
    [D y j] of [f] in the [j]-th coordinate exists and is within [η] of
    [c j], then
    [|f (x + h) - f x - Σ c j h j| ≤ η Σ |h j|].
    In one variable this is the mean value theorem
    (Analysis/MeanValue): [φ b - φ 0 = b φ'(ξ)] for some [ξ] between
    [0] and [b]. In [n + 1] variables, [h] is [h'] in the first [n]
    coordinates followed by the last coordinate [h_n]; the step from
    [x] to [x + h'] is the case [n] for [y' ↦ f (x + y')], and the step
    from [x + h'] to [x + h] is one variable along the last coordinate.

    Original; Spivak, *Calculus on Manifolds*, chapter 2 (the proof of
    theorem 2-8), for the argument.

    Contents:
    1. Partial derivatives of real-valued maps; the box
    2. One variable
    3. Embedding the first [n] coordinates
    4. The increment

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist MinMax.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives ExtremeValue MeanValue
  DirectionalDerivative Gradient.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. Partial derivatives of real-valued maps; the box *)

Definition rpartial `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (y : fvec n) (j : Fin n) (l : R)
  : Type
  := derivable_pt_lim (fun t => f (y + scalar t (fbasis n j))) 0 l.

(** Maps equal on a ball [dot k k < r] around [y] have the same
    partials at [y]: the line [t ↦ y + t e_j] stays in the ball while
    [|t| < min 1 r]. *)
Lemma rpartial_local `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f g : fvec (R := R) n -> R) (y : fvec n) (j : Fin n) (l r : R)
  (pr : 0 < r) (h : forall k, dot k k < r -> f (y + k) = g (y + k))
  : rpartial f y j l -> rpartial g y j l.
Proof.
  refine (derivable_pt_lim_local _ _ 0 l (Rmin 1 r) (Rmin_pos _ _ Rlt_0_1 pr) _).
  intros t ht. apply h. rewrite dot_scalar_basis. rewrite Rdist_0_r in ht.
  pose proof (Rlt_le_trans _ _ _ ht (Rmin_l _ _)) as h1.
  pose proof (Rlt_le_trans _ _ _ ht (Rmin_r _ _)) as h2.
  pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos t) (Rlt_le_incl _ _ h1)) as h3.
  assert (e : t * t = Rabs t * Rabs t)
    by (rewrite <- Rabs_mult; exact (Rabs_pos_eq _ (Rle_0_sqr t))^).
  rewrite Rmult_1_r in h3. rewrite e. exact (Rle_lt_trans _ _ _ h3 h2).
Qed.

Definition in_box `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (x h y : fvec (R := R) n) : Type
  := forall j, Rabs (y j - x j) ≤ Rabs (h j).

Example rpartial_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (y : fvec n) (j : Fin n) (l : R)
  : rpartial f y j l = partial (as_vec1 f) y j fin_last l
  := idpath.

Example in_box_at `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (x h y : fvec (R := R) n)
  : in_box x h y = forall j, Rabs (y j - x j) ≤ Rabs (h j)
  := idpath.

Section Increment.

  (** * 2. One variable *)

  Lemma mvt_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (phi : R -> R) (a b c eta : R) (hab : a < b)
    (hd : forall t, a ≤ t -> t ≤ b
          -> {l : R & prod (derivable_pt_lim phi t l) (Rabs (l - c) ≤ eta)})
    : Rabs ((phi b - phi a) / (b - a) - c) ≤ eta.
  Proof.
    assert (hc : continuous_on phi a b).
    { intros t ha hb. exact (derivable_continuous_pt _ _ _ (fst (hd t ha hb).2)). }
    refine (Trunc_rec _ (MVT phi a b hab hc
              (fun t ha hb => ((hd t (Rlt_le_incl _ _ ha) (Rlt_le_incl _ _ hb)).1;
                               fst (hd t (Rlt_le_incl _ _ ha) (Rlt_le_incl _ _ hb)).2)))).
    intros [t [[ha hb] ht]].
    destruct (hd t (Rlt_le_incl _ _ ha) (Rlt_le_incl _ _ hb)) as [l [hl bl]].
    rewrite (uniqueness_limite _ _ _ _ ht hl). exact bl.
  Qed.

  Theorem segment_increment `{lem : ExcludedMiddle} `{ua : Univalence} (phi : R -> R) (b c eta : R)
    (hd : forall t, Rabs t ≤ Rabs b
          -> {l : R & prod (derivable_pt_lim phi t l) (Rabs (l - c) ≤ eta)})
    : Rabs (phi b - phi 0 - b * c) ≤ eta * Rabs b.
  Proof.
    destruct (Rlt_trichotomy b 0) as [[bn | b0] | bp].
    - pose proof (mvt_bound phi b 0 c eta bn (fun t h0 h1 => hd t (Rle_rewrite_r (Rabs_left b bn)^
        (Rle_rewrite_l (Rabs_left1 t h1)^ (Ropp_le_contravar _ _ h0))))) as bd.
      assert (key : phi b - phi 0 - b * c = b * ((phi 0 - phi b) / (0 - b) - c)).
      { cfield_paths. apply Rlt_neq. linarith. }
      rewrite key, Rabs_mult, (Rabs_left b bn).
      exact (Rle_rewrite_r (Rmult_comm _ _)
               (Rmult_le_compat_l _ _ _ (Ropp_0_le _ (Rlt_le_incl _ _ bn)) bd)).
    - rewrite b0. assert (z : phi 0 - phi 0 - 0 * c = 0) by cring_paths.
      rewrite z, Rabs_R0. right. cring_paths.
    - pose proof (Rlt_le_incl _ _ bp) as bp'.
      pose proof (mvt_bound phi 0 b c eta bp (fun t h0 h1 => hd t (Rle_rewrite_r
        (Rabs_pos_eq b bp')^ (Rle_rewrite_l (Rabs_pos_eq t h0)^ h1)))) as bd.
      assert (key : phi b - phi 0 - b * c = b * ((phi b - phi 0) / (b - 0) - c)).
      { cfield_paths. apply Rlt_neq. linarith. }
      rewrite key, Rabs_mult, (Rabs_pos_eq b bp').
      exact (Rle_rewrite_r (Rmult_comm _ _) (Rmult_le_compat_l _ _ _ bp' bd)).
  Qed.

  (** A derivative at [t] is the derivative at [0] of the shifted map. *)
  Lemma derivable_unshift `{lem : ExcludedMiddle} `{ua : Univalence} (p : R -> R) (t l : R)
    (hp : derivable_pt_lim (fun s => p (t + s)) 0 l)
    : derivable_pt_lim p t l.
  Proof.
    refine (limit_ext _ _ 0 l (fun s => _) hp).
    change ((p (t + (0 + s)) - p (t + 0)) / s = (p (t + s) - p t) / s).
    rewrite Rplus_0_l, Rplus_0_r. reflexivity.
  Qed.

  (** * 3. Embedding the first [n] coordinates *)

  Definition embed {n : nat} (y : fvec (R := R) n) : fvec (R := R) n.+1
    := fin_snoc y 0.

  Lemma embed_plus `{ua : Univalence}
      `{H : Funext} {n : nat} (u v : fvec (R := R) n) : embed (u + v) = embed u + embed v.
  Proof. apply path_forall; intros [j | []]; [reflexivity | change (0 = 0 + 0 :> R); cring_paths]. Qed.

  Lemma embed_zero `{H : Funext} {n : nat} : embed (0 : fvec (R := R) n) = 0.
  Proof. apply path_forall; intros [j | []]; reflexivity. Qed.

  Lemma embed_scalar_basis `{ua : Univalence} `{H : Funext} {n : nat} (t : R) (j : Fin n)
    : embed (scalar t (fbasis n j)) = scalar t (fbasis n.+1 (inl j)).
  Proof.
    apply path_forall; intros [i | []].
    - change (t * kronecker n i j = t * kronecker (R := R) n.+1 (inl i) (inl j)).
      rewrite kronecker_inl_inl. reflexivity.
    - change (0 = t * kronecker (R := R) n.+1 (inr tt) (inl j)).
      rewrite kronecker_inr_inl. cring_paths.
  Qed.

  (** The point [x + h' + t e_n] in coordinates. *)
  Lemma last_step_inl `{ua : Univalence}
      {n : nat} (x : fvec (R := R) n.+1) (h' : fvec n) (t : R) (j : Fin n)
    : (x + embed h' + scalar t (fbasis n.+1 (inr tt))) (inl j) = x (inl j) + h' j.
  Proof.
    change (x (inl j) + h' j + t * kronecker (R := R) n.+1 (inl j) (inr tt) = x (inl j) + h' j).
    rewrite kronecker_inl_inr. cring_paths.
  Qed.

  Lemma last_step_inr `{ua : Univalence} {n : nat} (x : fvec (R := R) n.+1) (h' : fvec n) (t : R)
    : (x + embed h' + scalar t (fbasis n.+1 (inr tt))) (inr tt) = x (inr tt) + t.
  Proof.
    change (x (inr tt) + 0 + t * kronecker (R := R) n.+1 (inr tt) (inr tt) = x (inr tt) + t).
    rewrite kronecker_refl. cring_paths.
  Qed.

  Lemma split_last `{ua : Univalence} `{H : Funext} {n : nat} (x h : fvec (R := R) n.+1)
    : x + h = x + embed (fun j => h (inl j)) + scalar (h (inr tt)) (fbasis n.+1 (inr tt)).
  Proof.
    apply path_forall; intros [j | []]; [exact (last_step_inl x _ _ j)^ | exact (last_step_inr x _ _)^].
  Qed.

  (** * 4. The increment *)

  Theorem partial_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (n : nat) (f : fvec (R := R) n -> R) (x h c : fvec n) (eta : R)
    (D : fvec n -> fvec n)
    (hD : forall y, in_box x h y -> forall j, rpartial f y j (D y j))
    (hb : forall y, in_box x h y -> forall j, Rabs (D y j - c j) ≤ eta)
    : Rabs (f (x + h) - f x - dot c h) ≤ eta * sum_fin n (fun j => Rabs (h j)).
  Proof.
    revert f x h c D hD hb. induction n as [| n IH]; intros f x h c D hD hb.
    - assert (e : x + h = x) by (apply path_forall; intros []).
      rewrite e. change (Rabs (f x - f x - 0) ≤ eta * 0).
      assert (z : f x - f x - 0 = 0) by cring_paths. rewrite z, Rabs_R0. right. cring_paths.
    - set (h' := fun j => h (inl j)). set (c' := fun j => c (inl j)).
      set (z := x + embed h').
      set (e := fbasis n.+1 (inr tt)).
      (* from [x] to [z = x + h'], by the case [n] *)
      assert (box1 : forall y', in_box 0 h' y' -> in_box x h (x + embed y')).
      { intros y' hy [j | []].
        - pose proof (hy j) as q. change (Rabs (y' j - 0) ≤ Rabs (h (inl j))) in q.
          change (Rabs (x (inl j) + y' j - x (inl j)) ≤ Rabs (h (inl j))).
          refine (Rle_rewrite_l (ap Rabs _) q). cring_paths.
        - change (Rabs (x (inr tt) + 0 - x (inr tt)) ≤ Rabs (h (inr tt))).
          refine (Rle_rewrite_l (ap Rabs _ @ Rabs_R0)^ (Rabs_pos _)). cring_paths. }
      assert (b1 : Rabs (f z - f x - dot c' h') ≤ eta * sum_fin n (fun j => Rabs (h' j))).
      { pose proof (IH (fun y' => f (x + embed y')) 0 h' c'
                      (fun y' j => D (x + embed y') (inl j))) as ih.
        assert (e0 : (0 : fvec n) + h' = h').
        { apply path_forall; intro i. change (0 + h' i = h' i). cring_paths. }
        assert (e1 : x + embed (0 : fvec n) = x).
        { rewrite embed_zero. apply path_forall; intro i. change (x i + 0 = x i). cring_paths. }
        simpl in ih. rewrite e0, e1 in ih. refine (ih _ _).
        - intros y' hy j.
          pose proof (hD _ (box1 y' hy) (inl j)) as d. unfold rpartial in d.
          refine (derivable_pt_lim_ext _ _ 0 _ (fun t => ap f _) d).
          rewrite embed_plus, embed_scalar_basis.
          apply path_forall; intro i.
          change (x i + embed y' i + scalar t (fbasis n.+1 (inl j)) i
                  = x i + (embed y' i + scalar t (fbasis n.+1 (inl j)) i)).
          cring_paths.
        - intros y' hy j. exact (hb _ (box1 y' hy) (inl j)). }
      (* from [z] to [x + h], along the last coordinate *)
      set (phi := fun t => f (z + scalar t e)).
      assert (box2 : forall t, Rabs t ≤ Rabs (h (inr tt)) -> in_box x h (z + scalar t e)).
      { intros t ht [j | []].
        - unfold z, e. rewrite last_step_inl.
          refine (Rle_rewrite_l (ap Rabs _) (Rle_refl _)).
          change (h (inl j) = x (inl j) + h (inl j) - x (inl j)). cring_paths.
        - unfold z, e. rewrite last_step_inr.
          refine (Rle_rewrite_l (ap Rabs _) ht).
          change (t = x (inr tt) + t - x (inr tt) :> R). cring_paths. }
      assert (b2 : Rabs (phi (h (inr tt)) - phi 0 - h (inr tt) * c (inr tt))
                   ≤ eta * Rabs (h (inr tt))).
      { refine (segment_increment phi _ _ _
                  (fun t ht => (D (z + scalar t e) (inr tt); (_, hb _ (box2 t ht) (inr tt))))).
        pose proof (hD _ (box2 t ht) (inr tt)) as d. unfold rpartial in d.
        refine (derivable_unshift phi t _ (derivable_pt_lim_ext _ _ 0 _ (fun s => ap f _) d)).
        apply path_forall; intro i.
        change (z i + t * e i + s * e i = z i + (t + s) * e i). cring_paths. }
      assert (p0 : phi 0 = f z) by (unfold phi; rewrite add_scalar_zero; reflexivity).
      assert (ph : phi (h (inr tt)) = f (x + h)).
      { unfold phi, z, e. rewrite (split_last x h). reflexivity. }
      change (Rabs (f (x + h) - f x - (dot c' h' + c (inr tt) * h (inr tt)))
              ≤ eta * (sum_fin n (fun j => Rabs (h' j)) + Rabs (h (inr tt)))).
      rewrite <- ph. rewrite <- p0 in b1.
      assert (sp : phi (h (inr tt)) - f x - (dot c' h' + c (inr tt) * h (inr tt))
                   = (phi (h (inr tt)) - phi 0 - h (inr tt) * c (inr tt))
                     + (phi 0 - f x - dot c' h')) by cring_paths.
      rewrite sp. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      refine (Rle_rewrite_r _ (Rplus_le_compat _ _ _ _ b2 b1)). cring_paths.
  Qed.

End Increment.
