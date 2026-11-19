(** Representations of simple functions. The value of a measurable
    representation is a measurable function into [[0, ∞]], and the set
    where one measurable function into [[0, ∞]] lies below another is
    measurable, through the grid points between their values.
    Representations can be scaled by a non-negative real, restricted to
    a subset and concatenated.

    Original; Folland, *Real Analysis*, sections 2.1 and 2.2, for the
    statements.

    Contents:
    1. Measurable values
    2. Comparison sets
    3. Scaling, restriction and concatenation

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra Borel MeasurableMap ExtendedReal
  ExtendedSeries RealDense MeasurableReal MeasurableExtended SimpleFunction
  SimpleApproximation SimpleIntegral.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** Scaling by [a] and restriction to [E], studied in section 3. *)

Fixpoint srep_scale `{ua : Univalence} {X : Type} (a : nonneg_real) (l : srep X) : srep X
  := match l with
     | nil => nil
     | (c, A) :: l => ((a.1 * c.1; Rmult_le_pos _ _ a.2 c.2), A) :: srep_scale a l
     end.

Fixpoint srep_restrict {X : Type} (E : X -> HProp) (l : srep X) : srep X
  := match l with
     | nil => nil
     | (c, A) :: l => (c, A ⊓ E) :: srep_restrict E l
     end.

Example srep_restrict_nil {X : Type} (E : X -> HProp) : srep_restrict E (nil : srep X) = nil
  := idpath.

Example srep_scale_nil `{ua : Univalence}
    {X : Type} (a : nonneg_real) : srep_scale a (nil : srep X) = nil
  := idpath.

Section Representations.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. Measurable values *)

  Lemma measurable_le_e `{ua : Univalence} (g : X -> ennreal) `{!IsMeasurableMap g} (a : ennreal)
    : is_measurable (fun x => Build_HProp (g x ≤ a)).
  Proof.
    destruct a as [t | []].
    - (* Not [exact]: on the cuts the predicate of [measurable_ennreal_le]
         lives in the fixed universe of [Rle], and [transport] moves it. *)
      refine (transport is_measurable _ (measurable_ennreal_le g t)).
      apply path_subset; intros x; exact idmap.
    - exact (measurable_ext ⊤ _ (fun x _ => le_infty _) (fun _ _ => tt) measurable_top).
  Qed.

  Global Instance measurable_const_e `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : ennreal) : IsMeasurableMap (fun _ : X => a).
  Proof.
    apply measurable_ennreal_of_le. intros t.
    destruct (LEM (a ≤ inl t) _) as [p | n].
    - exact (measurable_ext ⊤ _ (fun _ _ => p) (fun _ _ => tt) measurable_top).
    - exact (measurable_ext ⊥ _ (fun _ e => Empty_rec e) (fun _ p => n p) measurable_bot).
  Qed.

  Lemma measurable_scaled_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : nonneg_real) (A : X -> HProp) (mA : is_measurable A)
    : IsMeasurableMap (fun x => inl c * indicator A x).
  Proof.
    apply measurable_ennreal_of_le. intros t.
    destruct (Rle_lt_dec c.1 t.1) as [ct | tc].
    - refine (measurable_ext ⊤ _ (fun x _ => _) (fun _ _ => tt) measurable_top).
      change (inl c * indicator A x ≤ inl t).
      destruct (LEM (A x) _) as [a | na].
      + rewrite (indicator_in A x a), ennreal_mult_one_r. exact ct.
      + rewrite (indicator_out A x na), ennreal_mult_zero_r. exact (zero_le _).
    - refine (measurable_ext (complement A) _ _ _ (measurable_compl _ mA)).
      + intros x na. change (inl c * indicator A x ≤ inl t).
        rewrite (indicator_out A x na), ennreal_mult_zero_r. exact (zero_le _).
      + intros x le a. change (inl c * indicator A x ≤ inl t) in le.
        rewrite (indicator_in A x a), ennreal_mult_one_r in le.
        exact (Rlt_not_le _ _ tc le).
  Qed.

  Theorem measurable_srep_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : srep X) (ml : srep_measurable l)
    : IsMeasurableMap (srep_value l).
  Proof.
    induction l as [| [c A] l IH]; [exact (measurable_const_e 0) |].
    destruct ml as [mA ml].
    pose proof (measurable_scaled_indicator c A mA). pose proof (IH ml).
    exact (measurable_ennreal_plus (fun x => inl c * indicator A x) (srep_value l)).
  Qed.

  (** * 2. Comparison sets *)

  Lemma measurable_below_real `{lem : ExcludedMiddle} `{ua : Univalence}
      (h : X -> ennreal) `{!IsMeasurableMap h} (q : R)
    : is_measurable (fun x => Build_HProp (~ (of_real q ≤ h x))).
  Proof.
    destruct (Rle_lt_dec q 0) as [l | l].
    - refine (measurable_ext ⊥ _ (fun _ e => Empty_rec e) (fun x n => Empty_rec (n _))
                measurable_bot).
      rewrite (of_real_nonpos q l). exact (zero_le _).
    - exact (measurable_not_ge h q l).
  Qed.

  Theorem measurable_le_fun `{lem : ExcludedMiddle} `{ua : Univalence}
      (g h : X -> ennreal) `{!IsMeasurableMap g} `{!IsMeasurableMap h}
    : is_measurable (fun x => Build_HProp (g x ≤ h x)).
  Proof.
    pose (V := sup (fun i => (fun x => Build_HProp (~ (of_real (grid_point i) ≤ h x)))
                           ⊓ (fun x => Build_HProp (~ (g x ≤ of_real (grid_point i)))))).
    refine (measurable_complement_of V _ _ _).
    - apply measurable_sup. intros i. apply measurable_meet.
      + exact (measurable_below_real h _).
      + exact (measurable_compl _ (measurable_le_e g _)).
    - intros x. split.
      + intros le v. strip_truncations. destruct v as [i [nh ng]].
        exact (nh (transitivity (ennreal_not_le _ _ ng) le)).
      + intros nv. destruct (LEM (g x ≤ h x) _) as [le | nle]; [exact le |]. apply Empty_rec.
        apply nv. pose proof (ennreal_not_le _ _ nle) as hg.
        change (merely {i : nat & (~ (of_real (grid_point i) ≤ h x))
                                  * (~ (g x ≤ of_real (grid_point i)))}%type).
        clear nv hg. destruct (h x) as [y | []]; [| elim (nle (le_infty _))].
        assert (key : forall q, y.1 < q -> (~ (of_real q ≤ inl y)) * (0 ≤ q)).
        { intros q yq. split.
          - intros le. exact (Rlt_not_le _ _ yq (fst (of_real_le_iff q y) le)).
          - exact (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ y.2 yq)). }
        destruct (g x) as [z | []].
        { destruct (Rle_lt_dec z.1 y.1) as [l | l]; [elim (nle l) |].
          pose proof (grid_point_between _ _ l) as gp. strip_truncations.
          destruct gp as [i [yi iz]]. destruct (key _ yi) as [k1 k2].
          refine (tr (i; (k1, _))). rewrite (of_real_fin _ k2). intros le.
          exact (Rlt_not_le _ _ iz le). }
        { pose proof (grid_point_above y.1) as gp. strip_truncations. destruct gp as [i yi].
          destruct (key _ yi) as [k1 k2].
          refine (tr (i; (k1, _))). rewrite (of_real_fin _ k2). exact idmap. }
  Qed.

  (** * 3. Scaling, restriction and concatenation *)

  Lemma srep_measurable_scale `{ua : Univalence}
      (a : nonneg_real) (l : srep X) (ml : srep_measurable l)
    : srep_measurable (srep_scale a l).
  Proof.
    induction l as [| [c A] l IH]; [exact tt | exact (fst ml, IH (snd ml))].
  Qed.

  Lemma srep_value_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nonneg_real) (l : srep X) (x : X)
    : srep_value (srep_scale a l) x = inl a * srep_value l x.
  Proof.
    induction l as [| [c A] l IH]; [exact (ennreal_mult_zero_r _)^ |].
    cbn [srep_scale srep_value]. rewrite IH, ennreal_mult_plus_distr_l, ennreal_mult_assoc.
    reflexivity.
  Qed.

  Lemma srep_integral_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (mu : (X -> HProp) -> ennreal) (a : nonneg_real) (l : srep X)
    : srep_integral mu (srep_scale a l) = inl a * srep_integral mu l.
  Proof.
    unfold srep_integral.
    induction l as [| [c A] l IH]; [exact (ennreal_mult_zero_r _)^ |].
    cbn [srep_scale srep_integral_on]. rewrite IH, ennreal_mult_plus_distr_l, ennreal_mult_assoc.
    reflexivity.
  Qed.

  Lemma srep_measurable_restrict `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X -> HProp) (mE : is_measurable E) (l : srep X)
    (ml : srep_measurable l) : srep_measurable (srep_restrict E l).
  Proof.
    induction l as [| [c A] l IH]; [exact tt |].
    exact (measurable_meet _ _ (fst ml) mE, IH (snd ml)).
  Qed.

  Lemma srep_value_restrict_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X -> HProp) (l : srep X) (x : X) (e : E x)
    : srep_value (srep_restrict E l) x = srep_value l x.
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    cbn [srep_restrict srep_value]. rewrite IH.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (indicator_in (A ⊓ E) x (a, e)), (indicator_in A x a). reflexivity.
    - rewrite (indicator_out (A ⊓ E) x (fun w => na (fst w))), (indicator_out A x na).
      reflexivity.
  Qed.

  Lemma srep_value_restrict_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : X -> HProp) (l : srep X) (x : X) (ne : ~ E x)
    : srep_value (srep_restrict E l) x = 0.
  Proof.
    induction l as [| [c A] l IH]; [reflexivity |].
    cbn [srep_restrict srep_value].
    rewrite IH, (indicator_out (A ⊓ E) x (fun w => ne (snd w))), ennreal_mult_zero_r.
    exact (ennreal_plus_zero_l 0).
  Qed.

  Lemma srep_measurable_app (l l' : srep X) (ml : srep_measurable l)
    (ml' : srep_measurable l') : srep_measurable (l ++ l').
  Proof.
    induction l as [| [c A] l IH]; [exact ml' |]. exact (fst ml, IH (snd ml)).
  Qed.

  Lemma srep_value_app `{lem : ExcludedMiddle} `{ua : Univalence} (l l' : srep X) (x : X)
    : srep_value (l ++ l') x = srep_value l x + srep_value l' x.
  Proof.
    induction l as [| [c A] l IH]; [exact (ennreal_plus_zero_l _)^ |].
    cbn [srep_integral_on srep_value app]. rewrite IH. exact (ennreal_plus_assoc _ _ _).
  Qed.

  Lemma srep_integral_app `{lem : ExcludedMiddle} `{ua : Univalence}
      (mu : (X -> HProp) -> ennreal) (l l' : srep X)
    : srep_integral mu (l ++ l') = srep_integral mu l + srep_integral mu l'.
  Proof.
    unfold srep_integral.
    induction l as [| [c A] l IH]; [exact (ennreal_plus_zero_l _)^ |].
    cbn [srep_integral_on srep_value app]. rewrite IH. exact (ennreal_plus_assoc _ _ _).
  Qed.

End Representations.
