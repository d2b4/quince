(** Multiplication of a class in [L²(0, 1)] by a function [a] continuous
    on [[0, 1]] ([mult_l2]). The class [[f]] goes to [[x ↦ a(x) f(x)]],
    with [a] read through [clamp 0 1], so that only its values on [[0, 1]]
    matter and the product is dominated by [sup |a| · |f|]. The map is
    linear ([mult_l2_plus], [mult_l2_scalar]) and symmetric for the inner
    product ([mult_l2_sym]); [⟨a g, g⟩ ≥ 0] when [a ≥ 0]
    ([mult_l2_nonneg]) and [⟨a g, g⟩ ≥ θ ‖g‖²] when [a ≥ θ]
    ([mult_l2_ge]) on [[0, 1]]; and [‖a g‖ ≤ M ‖g‖] when [|a| ≤ M]
    ([mult_l2_norm_le]), so [|⟨a g, h⟩| ≤ M ‖g‖ ‖h‖]
    ([mult_l2_inner_bound]). Example: the product of a class of a continuous
    function is the class of the product.

    Written here, for the coefficients of J. K. Hunter, *Notes on Partial
    Differential Equations* (UC Davis, revised 2014-06-18), (4.20),
    p. 102, there in [L^∞(Ω)], here continuous on [[0, 1]]. Page
    rendered and read.

    Contents:
    1. The coefficient and the product
    2. Linearity and symmetry
    3. Positivity and the bound
    4. Examples

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Colimits.Quotient.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import Sqrt.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Measure Require Import Borel.
From Quince.Measure Require Import MeasurableReal.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import AlmostEverywhere.
From Quince.Measure Require Import LpIntegrable.
From Quince.Measure Require Import SimpleDense.
From Quince.Measure Require Import LpSpace.
From Quince.Measure Require Import L2Inner.
From Quince.Measure Require Import L2Hilbert.
From Quince.Measure Require Import IntervalMeasure.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The coefficient and the product *)

(** [a] read on [[0, 1]]: [a(clamp 0 1 x)]. *)
Definition coef01 `{lem : ExcludedMiddle} `{ua : Univalence} (a : R -> R) (x : R) : R
  := a (clamp 0 1 x).

Lemma clamp01_in `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : (0 ≤ clamp 0 1 x) * (clamp 0 1 x ≤ 1).
Proof. exact (clamp_lo 0 1 x, clamp_hi 0 1 x (Rlt_le_incl _ _ Rlt_0_1)). Qed.

Lemma continuity_pt_coef01 `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R -> R) (ha : continuous_on a 0 1) (x : R)
  : continuity_pt (coef01 a) x.
Proof.
  exact (continuity_pt_comp (clamp 0 1) a x (continuity_pt_clamp 0 1 x)
           (ha _ (fst (clamp01_in x)) (snd (clamp01_in x)))).
Qed.

Lemma coef01_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R -> R) (ha : continuous_on a 0 1)
  : merely {M : R & forall x, Rabs (coef01 a x) ≤ M}.
Proof.
  refine (Trunc_functor (-1) _ (continuous_on_Rabs_bound a 0 1 (Rlt_le_incl _ _ Rlt_0_1) ha)).
  intros [M hM]. exact (M; fun x => hM _ (fst (clamp01_in x)) (snd (clamp01_in x))).
Qed.

Section MultiplicationL2.

  Context `{HasTrChoice 0 nat}.

  Local Notation mu := (interval_measure 0 1).
  Local Notation N := (inner_norm (l2_qinner mu)).

  Lemma islp_coef01_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (f : LpFun mu 2)
    : IsLp mu 2 (fun x => coef01 a x * f x).
  Proof.
    pose proof (measurable_of_continuity_pt _ (continuity_pt_coef01 a ha)).
    pose proof (@lp_measurable _ _ mu _ _ 2 f _).
    refine (Trunc_rec _ (coef01_bound a ha)). intros [M hM].
    refine (islp_dominated mu 2 _ (fun x => M * f x) _ (fun x => _)).
    - pose proof Rlt_0_1. linarith.
    - rewrite !Rabs_mult. apply Rmult_le_compat_r; [exact (Rabs_pos _) |].
      exact (Rle_trans _ _ _ (hM x) (Rle_abs M)).
  Qed.

  (** [[f] ↦ [a f]]. *)
  Definition mult_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) : Lp mu 2 -> Lp mu 2
    := Quotient_rec (lp_rel mu 2) (Lp mu 2)
         (fun f => lp_class mu 2
                     (Build_LpFun mu 2 (fun x => coef01 a x * f x) (islp_coef01_mult a ha f)))
         (fun f f' e => qglue (ae_mono mu _ _ (fun x q => ap (fun t => coef01 a x * t) q) e)).

  (** * 2. Linearity and symmetry *)

  Lemma mult_l2_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (g h : Lp mu 2)
    : mult_l2 a ha (g + h) = mult_l2 a ha g + mult_l2 a ha h.
  Proof.
    revert g h. srapply Quotient_ind2_hprop. intros f f'.
    apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. cring_paths.
  Qed.

  Lemma mult_l2_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (r : R) (g : Lp mu 2)
    : mult_l2 a ha (scalar r g) = scalar r (mult_l2 a ha g).
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. cring_paths.
  Qed.

  Lemma mult_l2_sym `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (g h : Lp mu 2)
    : l2_qinner mu (mult_l2 a ha g) h = l2_qinner mu g (mult_l2 a ha h).
  Proof.
    revert g h. srapply Quotient_ind2_hprop. intros f f'.
    change (l2_inner mu (fun x => coef01 a x * f x) f'
            = l2_inner mu f (fun x => coef01 a x * f' x)).
    rewrite !l2_inner_at. apply ap, path_forall. intros x. cring_paths.
  Qed.

  (** Three identities from pointwise ones on [[0, 1]]. *)
  Lemma mult_l2_sub_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (s a : R -> R) (hs : continuous_on s 0 1) (ha : continuous_on a 0 1) (r : R)
      (e : forall x, 0 ≤ x -> x ≤ 1 -> s x = a x - r) (g : Lp mu 2)
    : mult_l2 s hs g = mult_l2 a ha g - scalar r g.
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. unfold coef01.
    rewrite (e _ (fst (clamp01_in x)) (snd (clamp01_in x))). cring_paths.
  Qed.

  Lemma mult_l2_const_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      (s a : R -> R) (hs : continuous_on s 0 1) (ha : continuous_on a 0 1) (r : R)
      (e : forall x, 0 ≤ x -> x ≤ 1 -> s x = r - a x) (g : Lp mu 2)
    : mult_l2 s hs g = scalar r g - mult_l2 a ha g.
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. unfold coef01.
    rewrite (e _ (fst (clamp01_in x)) (snd (clamp01_in x))). cring_paths.
  Qed.

  Lemma mult_l2_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (s a b : R -> R) (hs : continuous_on s 0 1) (ha : continuous_on a 0 1)
      (hb : continuous_on b 0 1) (e : forall x, 0 ≤ x -> x ≤ 1 -> s x = a x * b x) (g : Lp mu 2)
    : mult_l2 s hs g = mult_l2 a ha (mult_l2 b hb g).
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    apply lp_class_eq. refine (ae_of_all mu _ (fun x => _)). cbn. unfold coef01.
    rewrite (e _ (fst (clamp01_in x)) (snd (clamp01_in x))). cring_paths.
  Qed.

  (** * 3. Positivity and the bound *)

  Lemma mult_l2_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (hp : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ a x)
      (g : Lp mu 2)
    : 0 ≤ l2_qinner mu (mult_l2 a ha g) g.
  Proof.
    revert g. srapply Quotient_ind_hprop. intros f.
    change (0 ≤ l2_inner mu (fun x => coef01 a x * f x) f). rewrite l2_inner_at.
    refine (integral_nonneg mu _ (fun x => _)).
    pose proof (hp _ (fst (clamp01_in x)) (snd (clamp01_in x))) as p.
    assert (e : coef01 a x * f x * f x = coef01 a x * (f x * f x)) by cring_paths.
    rewrite e. exact (Rmult_le_pos _ _ p (Rle_0_sqr _)).
  Qed.

  (** [⟨a g, g⟩ ≥ θ ‖g‖²] when [a ≥ θ] on [[0, 1]]. *)
  Theorem mult_l2_ge `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (th : R)
      (hp : forall x, 0 ≤ x -> x ≤ 1 -> th ≤ a x) (g : Lp mu 2)
    : th * l2_qinner mu g g ≤ l2_qinner mu (mult_l2 a ha g) g.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    set (s := fun x => a x - th).
    assert (hs : continuous_on s 0 1)
      by (intros x l u; exact (continuity_pt_minus _ _ x (ha x l u) (continuity_pt_const th x))).
    assert (sp : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ s x)
      by (intros x l u; pose proof (hp x l u); unfold s; linarith).
    pose proof (mult_l2_nonneg s hs sp g) as n.
    rewrite (mult_l2_sub_const s a hs ha th (fun _ _ _ => idpath)),
      (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
      (inner_scalar_l (l2_qinner mu)) in n.
    linarith.
  Qed.

  (** [‖a g‖ ≤ M ‖g‖] when [|a| ≤ M] on [[0, 1]]. *)
  Theorem mult_l2_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (M : R) (hM : 0 ≤ M)
      (hb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (a x) ≤ M) (g : Lp mu 2)
    : N (mult_l2 a ha g) ≤ M * N g.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    assert (sq : l2_qinner mu (mult_l2 a ha g) (mult_l2 a ha g) ≤ M * M * l2_qinner mu g g).
    { set (s := fun x => M * M - a x * a x).
      assert (haa : continuous_on (fun x => a x * a x) 0 1)
        by (intros x l u; exact (continuity_pt_mult _ _ x (ha x l u) (ha x l u))).
      assert (hs : continuous_on s 0 1)
        by (intros x l u; exact (continuity_pt_minus _ _ x (continuity_pt_const _ x) (haa x l u))).
      assert (sp : forall x, 0 ≤ x -> x ≤ 1 -> 0 ≤ s x)
        by (intros x l u; pose proof (sq_le_of_abs_le _ _ (hb x l u)); unfold s; linarith).
      pose proof (mult_l2_nonneg s hs sp g) as n.
      rewrite (mult_l2_const_sub s _ hs haa (M * M) (fun _ _ _ => idpath)),
        (mult_l2_mult _ a a haa ha ha (fun _ _ _ => idpath)),
        (inner_plus_l (l2_qinner mu)), (inner_neg_l (l2_qinner mu)),
        (inner_scalar_l (l2_qinner mu)), mult_l2_sym in n.
      linarith. }
    unfold inner_norm, ip_norm.
    rewrite <- (sqrt_square (M * N g) (Rmult_le_pos _ _ hM (inner_norm_nonneg _ g))).
    refine (sqrt_le_mono _ _ (inner_self_nonneg (l2_qinner mu) _) _).
    assert (e : M * N g * (M * N g) = M * M * (N g * N g)) by cring_paths.
    rewrite e, (inner_norm_square (l2_qinner mu)). exact sq.
  Qed.

  (** [|⟨a g, h⟩| ≤ M ‖g‖ ‖h‖] when [|a| ≤ M] on [[0, 1]]. *)
  Corollary mult_l2_inner_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : R -> R) (ha : continuous_on a 0 1) (M : R) (hM : 0 ≤ M)
      (hb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (a x) ≤ M) (g h : Lp mu 2)
    : Rabs (l2_qinner mu (mult_l2 a ha g) h) ≤ M * N g * N h.
  Proof.
    pose proof (isinnerproduct_l2 mu) as ip.
    refine (Rle_trans _ _ _ (inner_abs_le_norm (l2_qinner mu) _ h) _).
    exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg _ h) (mult_l2_norm_le a ha M hM hb g)).
  Qed.

End MultiplicationL2.

(** * 4. Examples *)

Example coef01_at `{lem : ExcludedMiddle} `{ua : Univalence} (a : R -> R) (x : R)
  : coef01 a x = a (clamp 0 1 x)
  := idpath.

Example mult_l2_class `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    (a : R -> R) (ha : continuous_on a 0 1) (f : LpFun (interval_measure 0 1) 2)
  : mult_l2 a ha (lp_class _ 2 f)
    = lp_class _ 2 (Build_LpFun _ 2 (fun x => coef01 a x * f x) (islp_coef01_mult a ha f))
  := idpath.
