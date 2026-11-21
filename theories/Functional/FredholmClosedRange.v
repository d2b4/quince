(** For a compact [T] on a real Hilbert space and [α ≠ 0], the range of
    [T − α] is closed ([compact_closed_range]). On the way: a bounded
    linear map bounded below on a set of vectors that reaches its whole
    range has a sequentially closed range
    ([range_closed_of_bounded_below]), which [FredholmSurjective]
    applies to the powers of [T − α]; and the null space of a bounded
    linear map is closed ([closed_null]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 10.77 and its proof, p. 317. As there, each [f]
    is replaced by its component [f − P f] orthogonal to
    [null(T − αI)], with [P] the orthogonal projection
    ([OrthoProjection.ortho_proj]) onto that closed subspace; on those
    components [T − α] is bounded below
    ([FredholmLowerBound.compact_lower_bound]); preimages of a Cauchy
    sequence of the range, chosen by countable choice, form a Cauchy
    sequence, whose limit maps to the limit. The space is complete; [T]
    is bounded as an argument.

    Contents:
    1. [T − α] is bounded linear
    2. Closed ranges and null spaces
    3. The range of [T − α]

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import Projective.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import KernelImage.
From Quince.Algebra Require Import Submodule.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import Filter.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import ClosedLimit.
From Quince.Topology Require Import Compact.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import OrthoProjection.
From Quince.Topology Require Import LinearFunctional.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BoundedLinear.
From Quince.Functional Require Import CompactOperator.
From Quince.Functional Require Import FredholmLowerBound.

Local Open Scope hierarchy_scope.

(** * 1. [T − α] is bounded linear *)

Lemma isboundedlinear_shift `{lem : ExcludedMiddle} `{ua : Univalence}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsInnerProduct V ip}
    (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T} (a : R)
  : IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) (fun v => T v - scalar a v).
Proof.
  pose proof (isnormed_inner ip).
  pose proof (isboundedlinear_idmap (K := R) (inner_norm ip)).
  pose proof (isboundedlinear_scalar Rabs (inner_norm ip) (inner_norm ip) a idmap).
  exact _.
Qed.

Section ClosedRange.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  #[local] Instance open_range_V : Open V := open_metric (norm_dist (inner_norm ip)).

  (** * 2. Closed ranges and null spaces *)

  (** If every value of [B] is [B g] for a [g] in [Q], [Q] is closed
      under differences, and [‖g‖ ≤ r ‖B g‖] on [Q], then a limit of
      values of [B] is a value of [B]. *)
  Theorem range_closed_of_bounded_below (B : V -> V)
      `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) B} (Q : V -> HProp)
      (hQ : forall f g, Q f -> Q g -> Q (f - g)) (r : R) (hr : 0 ≤ r)
      (hb : forall g, Q g -> inner_norm ip g ≤ r * inner_norm ip (B g))
      (cover : forall f, merely {g : V & prod (Q g) (B g = B f)})
      (u : nat -> V) (y : V) (hu : forall n, image B (u n)) (l : is_lim u eventually y)
    : image B y.
  Proof.
    pose (C := fun n => {g : V & prod (Q g) (B g = u n)}).
    pose proof (ishset_metric (norm_dist (inner_norm ip))).
    assert (hC : forall n, IsHSet (C n)) by (intros n; exact _).
    assert (pick : forall n, merely (C n)).
    { intros n. pose proof (hu n) as h. strip_truncations. destruct h as [f p].
      refine (Trunc_functor (-1) (fun g => (g.1; (fst g.2, snd g.2 @ p))) (cover f)). }
    pose proof (hasochoice C hC pick) as c. strip_truncations.
    pose (g := fun n => (c n).1).
    assert (cg : IsCauchy (inner_dist ip) g).
    { intros e he.
      assert (hr1 : 0 < r + 1) by linarith.
      pose proof (cauchy_of_lim (norm_dist (inner_norm ip)) u y l _ (Rdiv_pos _ _ he hr1)) as h.
      strip_truncations. destruct h as [N h]. refine (tr (N; fun m n hm hn => _)).
      pose proof (hb _ (hQ _ _ (fst (c m).2) (fst (c n).2))) as b.
      rewrite (modulehom_minus (R := R) B), (snd (c m).2), (snd (c n).2) in b.
      exact (Rle_lt_trans _ _ _ b (mult_lt_of_lt_div r e _ hr he (h m n hm hn))). }
    destruct (lim_complete (inner_dist ip) g cg) as [x lx].
    pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) B g x lx) as m.
    pose proof (transport (fun w => is_lim w eventually (B x))
                  (path_forall _ _ (fun n => snd (c n).2)) m) as m'.
    exact (tr (x; lim_unique (norm_dist (inner_norm ip)) u _ _ m' l)).
  Qed.

  (** The null space of a bounded linear map is closed. *)
  Lemma closed_null (B : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) B}
    : closed (fun u => Build_HProp (B u = 0)).
  Proof.
    apply (closed_of_lim (norm_dist (inner_norm ip))). intros u y hu l.
    pose proof (is_lim_bounded_image Rabs (inner_norm ip) (inner_norm ip) B u y l) as m.
    pose proof (transport (fun w => is_lim w eventually (B y)) (path_forall _ _ hu) m) as m'.
    exact (lim_unique (norm_dist (inner_norm ip)) _ _ _ m' (is_lim_const eventually (0 : V))).
  Qed.

  (** * 3. The range of [T − α] *)

  Context (T : V -> V) `{!IsBoundedLinear (K := R) (inner_norm ip) (inner_norm ip) T}
    (a : R) (ha : a <> 0).

  Local Notation A := (fun v => T v - scalar a v).

  (** The null space of [T − α], as a closed subspace. *)
  Definition shift_null (u : V) : HProp := Build_HProp (T u - scalar a u = 0).

  Example shift_null_zero : shift_null 0.
  Proof.
    pose proof (isboundedlinear_shift ip T a).
    exact (modulehom_zero (R := R) (fun v => T v - scalar a v)).
  Qed.

  #[export] Instance issubmodule_shift_null : IsSubmodule (R := R) shift_null.
  Proof.
    pose proof (isboundedlinear_shift ip T a).
    exact (issubmodule_kernel (R := R) (fun v => T v - scalar a v)).
  Qed.

  Lemma closed_shift_null : closed shift_null.
  Proof. pose proof (isboundedlinear_shift ip T a). exact (closed_null A). Qed.

  (** Axler's 10.77. *)
  Theorem compact_closed_range (cT : IsCompactOperator (inner_norm ip) (inner_norm ip) T)
    : closed (fun w => Build_HProp (image A w)).
  Proof.
    pose proof (isboundedlinear_shift ip T a).
    apply (closed_of_lim (norm_dist (inner_norm ip))). intros u y hu l.
    pose proof (compact_lower_bound ip T a ha cT) as b. strip_truncations.
    destruct b as [r [hr b]].
    pose (Q := fun f => Build_HProp (forall z, T z = scalar a z -> ip f z = 0)).
    refine (range_closed_of_bounded_below A Q _ r (Rlt_le_incl _ _ hr) b _ u y hu l).
    - intros f g hf hg z hz. cbn.
      rewrite (inner_plus_l ip), (inner_neg_l ip), (hf z hz), (hg z hz). cring_paths.
    - intros f. apply tr.
      pose (p := ortho_proj ip shift_null closed_shift_null f).
      refine (f - p; (_, _)).
      + intros z hz. cbn.
        refine (ortho_proj_perp ip shift_null closed_shift_null f z _).
        cbn. rewrite hz. exact (group_inv_r _).
      + cbn. rewrite (modulehom_minus (R := R) A).
        rewrite (ortho_proj_mem ip shift_null closed_shift_null f : A p = 0).
        exact (ap _ (group_inv_unit (op := plus)) @ monoid_unit_r (op := plus) _).
  Qed.

End ClosedRange.
