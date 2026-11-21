(** The span of the exponentials [x ↦ e^{a · x}] is dense in the
    continuous functions on a box of [R]ᵈ. The box [vec_box lo hi] is a
    compact metric space as a subtype ([box_space], by
    [CompactSubspace]), with the sup metric. A list of pairs [(c, a)]
    stands for [Σ c e^{a · x}] ([exp_sum]); the functions on the box
    given by such a list form a function algebra ([exp_span]), since
    [e^{a · x} e^{a' · x} = e^{(a + a') · x}]; its members are
    continuous, and it separates points: for [x ≠ y] and [v = x - y],
    [v · x - v · y = v · v ≠ 0], so [e^{v · x} ≠ e^{v · y}]. The
    Stone-Weierstrass theorem gives the density ([exp_span_dense]).

    Original, following Telgarsky, *Deep learning theory lecture
    notes*, version 2021-10-27 v0.0-e7150f2d, section 2.2, Lemma 2.3,
    pp. 13-14, stated on [[0, 1]]ᵈ, which separates points by
    [exp ((z - x')ᵀ (x - x') / ‖x - x'‖²)]; here the exponent is
    [(x - y) · z], not normalised, and the box is any [vec_box lo hi].

    Contents:
    1. Finite sums of continuous functions
    2. The box
    3. Sums of exponentials
    4. Density

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteTypes.
From Quince.Reals Require Import Axioms Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp ExpDerivative.
From Quince.Topology Require Import Space Metric RealMetric RealContinuous RealSpace SupMetric
  CompactBox CompactSubspace FunctionAlgebra.
From Quince.Probability Require Import StoneWeierstrass.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.

(** * 1. Finite sums of continuous functions *)

Lemma continuous_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (dX : X -> X -> R) `{!IsMetric dX} (n : nat)
  (h : Fin n -> X -> R) (ch : forall i, @IsContinuous X R (open_metric dX) open_R (h i))
  : @IsContinuous X R (open_metric dX) open_R (fun x => sum_fin n (fun i => h i x)).
Proof.
  induction n as [|n IH].
  - exact (continuous_const (IsTopology0 := istopology_metric dX) 0).
  - exact (continuous_space_plus (H0 := istopology_metric dX) _ _
             (IH (fun i => h (inl i)) (fun i => ch (inl i)))
             (ch (inr tt))).
Qed.

(** * 2. The box *)

Section Box.

  Context {d : nat} (lo hi : fvec (R := R) d).

  Definition box_space `{ua : Univalence} : Type := {x : fvec (R := R) d & vec_box lo hi x}.

  Definition box_dist `{lem : ExcludedMiddle} `{ua : Univalence}
      : box_space -> box_space -> R := sub_dist sup_dist (vec_box lo hi).

  Example box_dist_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : box_space) : box_dist x y = sup_dist x.1 y.1 := idpath.

  #[local] Instance open_box `{lem : ExcludedMiddle} `{ua : Univalence}
      : Open box_space := open_metric box_dist.

  Lemma continuous_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : Fin d) : IsContinuous (fun x : box_space => x.1 i).
  Proof.
    apply (continuous_real_iff box_dist). intros x e he. apply tr. exists e. split; [exact he|].
    intros y hy. pose proof (coord_le_sup_dist y.1 x.1 i) as k.
    rewrite (dist_sym y.1 x.1) in k. unfold Rdist in k. cbn in hy. unfold box_dist, sub_dist in hy.
    linarith.
  Qed.

  Lemma continuous_dot `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : fvec (R := R) d) : IsContinuous (fun x : box_space => dot a x.1).
  Proof.
    exact (continuous_sum_fin box_dist d (fun i x => a i * x.1 i)
             (fun i => continuous_real_scal box_dist (a i) _ (continuous_coord i))).
  Qed.

  (** * 3. Sums of exponentials *)

  Fixpoint exp_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : list (R * fvec (R := R) d)) (x : fvec (R := R) d) : R
    := match l with
       | nil => 0
       | (c, a) :: l' => c * exp (dot a x) + exp_sum l' x
       end.

  Example exp_sum_one `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (a x : fvec (R := R) d)
    : exp_sum ((c, a) :: nil) x = c * exp (dot a x) + 0
    := idpath.

  Definition exp_span `{lem : ExcludedMiddle} `{ua : Univalence} (g : box_space -> R) : HProp
    := Build_HProp (merely {l : list (R * fvec (R := R) d) & forall x, g x = exp_sum l x.1}).

  Lemma exp_sum_app `{lem : ExcludedMiddle} `{ua : Univalence}
      (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
    : exp_sum (l1 ++ l2) x = exp_sum l1 x + exp_sum l2 x.
  Proof.
    induction l1 as [|[c a] l1 IH]; cbn.
    - cring_paths.
    - rewrite IH. cring_paths.
  Qed.

  (** Each term of [l] multiplied by [c e^{a · x}]. *)
  Fixpoint exp_scale (c : R) (a : fvec (R := R) d) (l : list (R * fvec (R := R) d))
    : list (R * fvec (R := R) d)
    := match l with
       | nil => nil
       | (c', a') :: l' => (c * c', a + a') :: exp_scale c a l'
       end.

  Example exp_scale_nil (c : R) (a : fvec (R := R) d) : exp_scale c a nil = nil := idpath.

  Fixpoint exp_pairs (l1 l2 : list (R * fvec (R := R) d)) : list (R * fvec (R := R) d)
    := match l1 with
       | nil => nil
       | (c, a) :: l1' => exp_scale c a l2 ++ exp_pairs l1' l2
       end.

  Example exp_pairs_nil (l2 : list (R * fvec (R := R) d)) : exp_pairs nil l2 = nil := idpath.

  Lemma exp_sum_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (a : fvec (R := R) d) (l : list (R * fvec (R := R) d))
    (x : fvec (R := R) d)
    : exp_sum (exp_scale c a l) x = c * exp (dot a x) * exp_sum l x.
  Proof.
    induction l as [|[c' a'] l IH]; cbn.
    - cring_paths.
    - rewrite IH, dot_plus_l, exp_plus. cring_paths.
  Qed.

  Lemma exp_sum_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
    : exp_sum l1 x * exp_sum l2 x = exp_sum (exp_pairs l1 l2) x.
  Proof.
    induction l1 as [|[c a] l1 IH]; cbn.
    - cring_paths.
    - rewrite exp_sum_app, exp_sum_scale, <- IH. cring_paths.
  Qed.

  Global Instance isfunctionalgebra_exp_span `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsFunctionAlgebra exp_span.
  Proof.
    constructor.
    - intro c. apply tr. exists ((c, 0) :: nil). intro x. cbn.
      rewrite dot_zero_l, exp_0. cring_paths.
    - intros f g hf hg. strip_truncations. destruct hf as [l1 e1], hg as [l2 e2].
      apply tr. exists (l1 ++ l2). intro x. rewrite exp_sum_app, e1, e2. reflexivity.
    - intros f g hf hg. strip_truncations. destruct hf as [l1 e1], hg as [l2 e2].
      apply tr. exists (exp_pairs l1 l2). intro x. rewrite <- exp_sum_mult, e1, e2.
      reflexivity.
  Qed.

  Lemma continuous_exp_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : list (R * fvec (R := R) d))
    : IsContinuous (fun x : box_space => exp_sum l x.1).
  Proof.
    induction l as [|[c a] l IH]; cbn.
    - exact (continuous_const (IsTopology0 := istopology_metric box_dist) 0).
    - refine (continuous_space_plus (H0 := istopology_metric box_dist) _ _ _ IH).
      refine (continuous_real_scal box_dist c _ _).
      exact (@continuous_compose box_space R R _ _ _ (fun x : box_space => dot a x.1) exp (continuous_dot a)
               (fst (continuity_iff exp) continuity_exp)).
  Qed.

  Lemma exp_span_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : box_space -> R) (hg : exp_span g) : IsContinuous g.
  Proof.
    (* Open sets of a metric space are a mere proposition, so continuity is. *)
    assert (hp : forall U : box_space -> HProp, IsHProp (is_open U)).
    { intro U. rewrite (open_metric_at box_dist U). exact _. }
    assert (IsHProp (IsContinuous g)) by (unfold IsContinuous; exact _).
    revert hg. apply Trunc_rec. intros [l e].
    rewrite (path_forall _ _ e). exact (continuous_exp_sum l).
  Qed.

  (** [x ≠ y] is told apart by [e^{(x - y) · z}]. *)
  Lemma exp_span_separates `{lem : ExcludedMiddle} `{ua : Univalence} : separates_points exp_span.
  Proof.
    intros x y hxy. apply tr.
    set (v := x.1 - y.1).
    exists (fun z : box_space => exp (dot v z.1)). split.
    - apply tr. exists ((1, v) :: nil). intro z. cbn. cring_paths.
    - intro e. apply hxy. apply path_sigma_hprop.
      pose proof (exp_inv _ _ e) as e1.
      assert (e2 : dot v v = 0).
      { unfold v at 2. rewrite dot_plus_r, dot_neg_r, e1. cring_paths. }
      pose proof (dot_self_zero v e2) as e3.
      apply path_forall. intro i. pose proof (ap (fun u => u i) e3) as e4. cbn in e4.
      unfold v in e4. change (x.1 i - y.1 i = 0) in e4. linarith.
  Qed.

  (** * 4. Density *)

  Theorem exp_span_dense `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : box_space -> R) (cf : IsContinuous f)
    : uniform_closure exp_span f.
  Proof.
    (* The compactness term is given inline: as a lemma of its own its
       universes fail to unify with [stone_weierstrass]'s. *)
    exact (stone_weierstrass box_dist (compact_subspace sup_dist (vec_box lo hi) (compact_box d lo hi))
             exp_span exp_span_continuous exp_span_separates f cf).
  Qed.

End Box.
