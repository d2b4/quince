(** The order laws of the conditional expectation in [L²]. Two classes
    of [L²] are equal only when their representatives agree almost
    everywhere, since the norm of their difference vanishes. The
    conditional expectation of a class with an almost everywhere
    non-negative representative has only almost everywhere non-negative
    representatives: for a [G]-measurable representative [g] of it, the
    negative part [g⁻] is [G]-measurable, so [∫ f g⁻ = ∫ g g⁻ = - ∫ g⁻²],
    which is non-negative only when [g⁻] vanishes almost everywhere.
    Hence it is monotone, [|E u| ≤ E |u|], and it is self-adjoint.

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([conditional_expectation_L2fun_nonneg],
    [conditional_expectation_L2fun_le]; the module names no author;
    IBM's FormalML project).
    Changes: over any [[0, ∞]]-valued measure, so the test function is
    the negative part itself rather than the indicator of the set where
    it is positive, which need not have finite measure; stated for
    every representative of the conditional expectation.

    Contents:
    1. Classes and representatives
    2. Non-negativity and monotonicity
    3. Self-adjointness

    Layer: Measure.
    Dependencies: CondExpL2, L2Sub, L2Hilbert, L2Inner, IntegralAE,
    HolderLinf, LpSpace, LpIntegrable, IntegralLinear, Integrable, AlmostEverywhere,
    MeasurableReal, Measure, Borel, MeasurableMap, SigmaAlgebra,
    ExtendedReal; Topology InnerProduct; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs, MinMax; Analysis RealPower; Algebra
    Module; Hierarchy Operations, Notations, Orders, OrderedRing; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Projective,
    Colimits.Quotient.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import InnerProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal AlmostEverywhere Integrable IntegralLinear IntegralAE HolderLinf LpIntegrable LpSpace L2Inner
  L2Hilbert L2Sub CondExpL2.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section CondExpOrder.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type} `{Measurable X}
    `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U).

  Local Notation E := (cond_exp mu G sG sub).

  (** * 1. Classes and representatives *)

  Theorem ae_eq_of_lp_class (f g : LpFun mu 2) (e : lp_class mu 2 f = lp_class mu 2 g)
    : ae_eq mu f g.
  Proof.
    pose (d := fun u => lp_qnorm mu 2 (lp_plus mu 2 one_le_two u (lp_neg mu 2 (lp_class mu 2 g)))).
    assert (z : d (lp_class mu 2 f) = 0).
    { rewrite e. exact (lp_norm_of_ae_zero mu 2 _ (ae_of_all mu _ (fun x => Rplus_opp_r (g x)))). }
    pose proof (ae_zero_of_lp_norm mu 2 Rlt_0_2 (lpf_plus mu 2 one_le_two f (lpf_neg mu 2 g)) z) as a.
    refine (ae_mono mu _ _ _ a). intros x q. cbn in q.
    assert (r : f x - g x ≤ 0) by (rewrite q; exact (Rle_refl 0)).
    assert (r' : 0 ≤ f x - g x) by (rewrite q; exact (Rle_refl 0)).
    apply Rle_antisym; linarith.
  Qed.

  Definition neg_part (f : X -> R) (x : X) : R := Rmax (- f x) 0.

  Example neg_part_at (f : X -> R) (x : X) : neg_part f x = Rmax (- f x) 0 := idpath.

  Lemma neg_part_nonneg (f : X -> R) (x : X) : 0 ≤ neg_part f x.
  Proof. exact (Rmax_r _ _). Qed.

  Lemma neg_part_half (f : X -> R) (x : X) : neg_part f x = / 2 * (Rabs (f x) + - f x).
  Proof.
    unfold neg_part. destruct (Rle_lt_dec 0 (f x)) as [l | l].
    - assert (l' : - f x ≤ 0) by linarith. rewrite (Rabs_pos_eq _ l), (Rmax_right _ _ l'). ring_paths.
    - assert (l' : 0 ≤ - f x) by linarith. rewrite (Rabs_left _ l), (Rmax_left _ _ l').
      field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  Qed.

  Global Instance islp_neg_part (f : X -> R) `{!IsLp mu 2 f} : IsLp mu 2 (neg_part f).
  Proof.
    assert (e : neg_part f = fun x => / 2 * (Rabs (f x) - f x))
      by (apply path_forall; intros x; exact (neg_part_half f x)).
    rewrite e. pose proof (islp_minus mu 2 one_le_two (fun x => Rabs (f x)) f). exact _.
  Qed.

  Definition lpf_neg_part (f : LpFun mu 2) : LpFun mu 2 := Build_LpFun mu 2 (neg_part f) _.

  Lemma l2_sub_neg_part (f : LpFun mu 2) (h : l2_sub mu G (lp_class mu 2 f))
    : l2_sub mu G (lp_class mu 2 (lpf_neg_part f)).
  Proof.
    apply (snd (l2_sub_iff mu G _)). apply (fst (l2_sub_iff mu G _)) in h.
    strip_truncations. destruct h as [k [mk ek]].
    refine (tr (lpf_neg_part k; (_, _))).
    - pose proof (measurable_real_opp (H1 := G) k). pose proof (measurable_real_const (H1 := G) 0).
      exact (measurable_real_max (H1 := G) (fun x => - k x) (fun _ => 0)).
    - apply lp_class_eq. refine (ae_mono mu _ _ _ (ae_eq_of_lp_class _ _ ek)). intros x q.
      unfold lpf_neg_part, neg_part. cbn. rewrite q. reflexivity.
  Qed.

  (** * 2. Non-negativity and monotonicity *)

  Theorem cond_exp_nonneg (f g : LpFun mu 2) (hf : ae mu (fun x => 0 ≤ f x))
    (hg : lp_class mu 2 g = E (lp_class mu 2 f))
    : ae mu (fun x => 0 ≤ g x).
  Proof.
    assert (hm : l2_sub mu G (lp_class mu 2 g)) by (rewrite hg; exact (cond_exp_mem mu G sG sub _)).
    pose proof (cond_exp_inner mu G sG sub (lp_class mu 2 f) _ (l2_sub_neg_part g hm)) as ci.
    rewrite <- hg in ci. change (l2_inner mu f (neg_part g) = l2_inner mu g (neg_part g)) in ci.
    assert (L : 0 ≤ l2_inner mu f (neg_part g)).
    { rewrite <- (integral_zero mu). unfold l2_inner.
      refine (integral_mono_ae mu _ _ (ae_mono mu _ _ _ hf)). intros x q.
      exact (Rmult_le_pos _ _ q (neg_part_nonneg g x)). }
    assert (e : (fun x => g x * neg_part g x) = fun x => - (neg_part g x * neg_part g x)).
    { apply path_forall. intros x. unfold neg_part. destruct (Rle_lt_dec 0 (g x)) as [l | l].
      - assert (l' : - g x ≤ 0) by linarith. rewrite (Rmax_right _ _ l'). ring_paths.
      - assert (l' : 0 ≤ - g x) by linarith. rewrite (Rmax_left _ _ l'). ring_paths. }
    unfold l2_inner in ci, L. rewrite ci, e, integral_opp in L.
    assert (z : lp_integral mu 2 (neg_part g) = 0).
    { unfold lp_integral. rewrite (path_forall _ _ (fun x => power_abs_two (neg_part g x))).
      pose proof (integral_nonneg mu _
                    (fun x => Rmult_le_pos _ _ (neg_part_nonneg g x) (neg_part_nonneg g x))).
      apply Rle_antisym; linarith. }
    refine (ae_mono mu _ _ _ (ae_zero_of_lp_integral mu 2 Rlt_0_2 (neg_part g) z)). intros x q.
    unfold neg_part in q. destruct (Rle_lt_dec 0 (g x)) as [l | l]; [exact l |].
    assert (l' : 0 ≤ - g x) by linarith. rewrite (Rmax_left _ _ l') in q.
    assert (r : - g x ≤ 0) by (rewrite q; exact (Rle_refl 0)). linarith.
  Qed.

  Theorem cond_exp_mono (f f' g g' : LpFun mu 2) (h : ae mu (fun x => f x ≤ f' x))
    (hg : lp_class mu 2 g = E (lp_class mu 2 f)) (hg' : lp_class mu 2 g' = E (lp_class mu 2 f'))
    : ae mu (fun x => g x ≤ g' x).
  Proof.
    pose (F := lpf_plus mu 2 one_le_two f' (lpf_scal mu 2 (- (1 : R)) f)).
    pose (D := lpf_plus mu 2 one_le_two g' (lpf_scal mu 2 (- (1 : R)) g)).
    assert (hD : lp_class mu 2 D = E (lp_class mu 2 F)).
    { change (lp_class mu 2 g' + scalar (- (1 : R)) (lp_class mu 2 g)
              = E (lp_class mu 2 f' + scalar (- (1 : R)) (lp_class mu 2 f))).
      rewrite (cond_exp_plus mu G sG sub), (cond_exp_scalar mu G sG sub), hg, hg'. reflexivity. }
    assert (hF : ae mu (fun x => 0 ≤ F x)).
    { refine (ae_mono mu _ _ _ h). intros x q. cbn. linarith. }
    refine (ae_mono mu _ _ _ (cond_exp_nonneg F D hF hD)). intros x q. cbn in q. linarith.
  Qed.

  Definition lpf_abs (f : LpFun mu 2) : LpFun mu 2 := Build_LpFun mu 2 (fun x => Rabs (f x)) _.

  Example lpf_abs_at (f : LpFun mu 2) (x : X) : lpf_abs f x = Rabs (f x) := idpath.

  Theorem cond_exp_abs (f g k : LpFun mu 2) (hg : lp_class mu 2 g = E (lp_class mu 2 f))
    (hk : lp_class mu 2 k = E (lp_class mu 2 (lpf_abs f)))
    : ae mu (fun x => Rabs (g x) ≤ k x).
  Proof.
    pose proof (cond_exp_mono f (lpf_abs f) g k (ae_of_all mu _ (fun x => Rle_abs (f x))) hg hk) as a.
    assert (hn : lp_class mu 2 (lpf_scal mu 2 (- (1 : R)) g)
                 = E (lp_class mu 2 (lpf_scal mu 2 (- (1 : R)) f))).
    { change (scalar (- (1 : R)) (lp_class mu 2 g) = E (scalar (- (1 : R)) (lp_class mu 2 f))).
      rewrite (cond_exp_scalar mu G sG sub), hg. reflexivity. }
    assert (hl : forall x, lpf_scal mu 2 (- (1 : R)) f x ≤ lpf_abs f x).
    { intros x. cbn. pose proof (Rle_abs (- f x)) as r. rewrite Rabs_Ropp in r. linarith. }
    pose proof (cond_exp_mono _ (lpf_abs f) _ k (ae_of_all mu _ hl) hn hk) as b.
    refine (ae_mono mu _ _ _ (ae_and mu _ _ a b)). intros x [p q]. cbn in q. apply Rabs_le; linarith.
  Qed.

  (** * 3. Self-adjointness *)

  Theorem cond_exp_self_adjoint (u v : Lp mu 2) : l2_qinner mu (E u) v = l2_qinner mu u (E v).
  Proof.
    rewrite (cond_exp_inner mu G sG sub u (E v) (cond_exp_mem mu G sG sub v)).
    rewrite (inner_sym (l2_qinner mu) (E u) v), (inner_sym (l2_qinner mu) (E u) (E v)).
    exact (cond_exp_inner mu G sG sub v (E u) (cond_exp_mem mu G sG sub u)).
  Qed.

End CondExpOrder.
