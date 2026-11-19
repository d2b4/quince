(** The real indicator of a subset. [rind A x] is [1] on [A] and [0] off
    it, decided by excluded middle, so it lies in [[0, 1]], equals its
    square, and multiplies as the meet of sets; it is monotone in the
    set, [χ_(U ∪ V) = χ_U + χ_V - χ_(U ∩ V)] ([rind_join]), and
    [|χ_A - χ_E|] is at most [χ] of the symmetric difference
    ([rind_sym_diff]); [of_real] of it is the
    [[0, ∞]]-valued indicator of SimpleIntegral. For measurable [A] it is
    measurable, by the ray criterion: the set where it is at most [t] is
    empty, the complement of [A], or everything. Its integral is the
    measure of [A], so it is integrable when that is finite, and then so
    is the product of [rind A] with a measurable function bounded on [A].

    Original; Folland, *Real Analysis*, sections 2.1 and 2.2 (characteristic
    functions and their integrals), for the statements.

    Contents:
    1. The real indicator
    2. Measurability
    3. The integral of an indicator
    4. Bounded functions on a finite measure

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Reals Require Import Positivity.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel
  ExtendedReal ExtendedSeries Measure MeasurableReal MeasurableExtended
  SimpleFunction SimpleIntegral SimpleRep Integral IntegralAdditive IntegralScaling
  Integrable IntegralLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

Section Indicator.

  Context {X : Type}.

  (** * 1. The real indicator *)

  Definition rind `{lem : ExcludedMiddle} (A : X -> HProp) (x : X) : R
    := match LEM (A x) _ with inl _ => 1 | inr _ => 0 end.

  Example rind_at `{lem : ExcludedMiddle} (A : X -> HProp) (x : X)
    : rind A x = match LEM (A x) _ with inl _ => 1 | inr _ => 0 end := idpath.

  Lemma rind_in `{lem : ExcludedMiddle} (A : X -> HProp) (x : X) (a : A x) : rind A x = 1.
  Proof. unfold rind. destruct (LEM (A x) _) as [_ | n]; [reflexivity | elim (n a)]. Qed.

  Lemma rind_out `{lem : ExcludedMiddle} (A : X -> HProp) (x : X) (n : ~ A x) : rind A x = 0.
  Proof. unfold rind. destruct (LEM (A x) _) as [a | _]; [elim (n a) | reflexivity]. Qed.

  Lemma rind_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : 0 ≤ rind A x.
  Proof.
    unfold rind. destruct (LEM (A x) _); [exact (Rlt_le_incl _ _ Rlt_0_1) | exact (Rle_refl 0)].
  Qed.

  Lemma rind_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : rind A x ≤ 1.
  Proof.
    unfold rind. destruct (LEM (A x) _); [exact (Rle_refl _) | exact (Rlt_le_incl _ _ Rlt_0_1)].
  Qed.

  Lemma rind_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : Rabs (rind A x) ≤ 1.
  Proof. rewrite (Rabs_pos_eq _ (rind_nonneg A x)). exact (rind_le_one A x). Qed.

  Lemma rind_square `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : rind A x * rind A x = rind A x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - rewrite (rind_in A x a). cring_paths.
    - rewrite (rind_out A x na). cring_paths.
  Qed.

  Lemma rind_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : X -> HProp) (x : X) : rind A x * rind B x = rind (A ⊓ B) x.
  Proof.
    destruct (LEM (A x) _) as [a | na].
    - destruct (LEM (B x) _) as [b | nb].
      + rewrite (rind_in A x a), (rind_in B x b), (rind_in (A ⊓ B) x (a, b)). cring_paths.
      + rewrite (rind_in A x a), (rind_out B x nb), (rind_out (A ⊓ B) x (fun ab => nb (snd ab))). cring_paths.
    - rewrite (rind_out A x na), (rind_out (A ⊓ B) x (fun ab => na (fst ab))). cring_paths.
  Qed.

  (** [χ] of a union is the sum less [χ] of the meet. *)
  Lemma rind_join `{lem : ExcludedMiddle} `{ua : Univalence} (U V : X -> HProp) (x : X)
    : rind (U ⊔ V) x = rind U x + rind V x - rind (U ⊓ V) x.
  Proof.
    destruct (LEM (U x) _) as [u | u], (LEM (V x) _) as [v | v].
    - rewrite (rind_in _ x (tr (inl u))), (rind_in U x u), (rind_in V x v),
        (rind_in (U ⊓ V) x (u, v)).
      cring_paths.
    - rewrite (rind_in _ x (tr (inl u))), (rind_in U x u), (rind_out V x v),
        (rind_out (U ⊓ V) x (fun w => v (snd w))).
      cring_paths.
    - rewrite (rind_in _ x (tr (inr v))), (rind_out U x u), (rind_in V x v),
        (rind_out (U ⊓ V) x (fun w => u (fst w))).
      cring_paths.
    - rewrite (rind_out (U ⊔ V) x), (rind_out U x u), (rind_out V x v),
        (rind_out (U ⊓ V) x (fun w => u (fst w))).
      1: cring_paths.
      intro w. strip_truncations. destruct w as [w | w]; [exact (u w) | exact (v w)].
  Qed.

  Lemma rind_ext `{lem : ExcludedMiddle}
      (U V : X -> HProp) (x : X) (f : U x -> V x) (g : V x -> U x)
    : rind U x = rind V x.
  Proof.
    destruct (LEM (U x) _) as [u | u].
    - rewrite (rind_in U x u). exact (rind_in V x (f u))^.
    - rewrite (rind_out U x u). exact (rind_out V x (fun v => u (g v)))^.
  Qed.

  Lemma rind_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      (U V : X -> HProp) (x : X) (f : U x -> V x) : rind U x ≤ rind V x.
  Proof.
    destruct (LEM (U x) _) as [u | u].
    - rewrite (rind_in U x u), (rind_in V x (f u)). exact (Rle_refl 1).
    - rewrite (rind_out U x u). exact (rind_nonneg V x).
  Qed.

  (** [|χ_A - χ_E| ≤ χ_(A Δ E)]. *)
  Lemma rind_sym_diff `{lem : ExcludedMiddle} `{ua : Univalence} (A E : X -> HProp) (x : X)
    : Rabs (rind A x - rind E x) ≤ rind ((A ⊓ complement E) ⊔ (E ⊓ complement A)) x.
  Proof.
    destruct (LEM (A x) _) as [a | a], (LEM (E x) _) as [e | e].
    - rewrite (rind_in A x a), (rind_in E x e).
      assert (z : (1 : R) - 1 = 0) by cring_paths. rewrite z, Rabs_R0. exact (rind_nonneg _ x).
    - rewrite (rind_in A x a), (rind_out E x e), (rind_in _ x (tr (inl (a, e)))).
      assert (z : (1 : R) - 0 = 1) by cring_paths.
      rewrite z, (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl 1).
    - rewrite (rind_out A x a), (rind_in E x e), (rind_in _ x (tr (inr (e, a)))).
      assert (z : (0 : R) - 1 = - 1) by cring_paths. rewrite z, Rabs_Ropp.
      rewrite (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl 1).
    - rewrite (rind_out A x a), (rind_out E x e).
      assert (z : (0 : R) - 0 = 0) by cring_paths. rewrite z, Rabs_R0. exact (rind_nonneg _ x).
  Qed.


  Lemma of_real_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : of_real (rind A x) = indicator A x.
  Proof.
    unfold rind, indicator. destruct (LEM (A x) _).
    - exact (of_real_fin 1 _).
    - exact of_real_zero.
  Qed.

  (** * 2. Measurability *)

  Context `{Measurable X} `{!IsSigmaAlgebra X}.

  Lemma measurable_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (mA : is_measurable A) : IsMeasurableMap (rind A).
  Proof.
    apply measurable_real_of_le. intros t.
    destruct (Rle_lt_dec 1 t) as [l1 | l1].
    { refine (measurable_ext ⊤ _ _ _ measurable_top); [| intros x _; exact tt].
      intros x _. change (rind A x ≤ t). unfold rind.
      destruct (LEM (A x) _); [exact l1 | linarith]. }
    destruct (Rle_lt_dec 0 t) as [l0 | l0].
    - refine (measurable_ext (complement A) _ _ _ (measurable_compl A mA)).
      + intros x n. change (rind A x ≤ t). rewrite (rind_out A x n). exact l0.
      + intros x p a. change (rind A x ≤ t) in p. rewrite (rind_in A x a) in p. linarith.
    - refine (measurable_ext ⊥ _ _ _ measurable_bot); [intros x [] |].
      intros x p. change (rind A x ≤ t) in p.
      exact (Empty_rec (Rlt_not_le _ _ l0 (Rle_trans _ _ _ (rind_nonneg A x) p))).
  Qed.

  (** * 3. The integral of an indicator *)

  Context (mu : (X -> HProp) -> ennreal).

  Lemma lintegral_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A)
    : lintegral mu (fun x => of_real (rind A x)) = mu A.
  Proof.
    rewrite (lintegral_ext mu _ (srep_value (((1; Rlt_le_incl _ _ Rlt_0_1) : nonneg_real, A) :: nil))).
    - rewrite (lintegral_indicator mu _ A mA). exact (ennreal_mult_one_l _).
    - intros x. rewrite of_real_rind. cbn [srep_value].
      rewrite ennreal_plus_zero_r. exact (ennreal_mult_one_l _)^.
  Qed.

  Lemma integrable_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) (h : mu A <> infty)
    : IsIntegrable mu (rind A).
  Proof.
    pose proof (measurable_rind A mA). split; [exact _ |].
    rewrite (lintegral_ext mu _ (fun x => of_real (rind A x))).
    - rewrite (lintegral_rind A mA). exact h.
    - intros x. rewrite (Rabs_pos_eq _ (rind_nonneg A x)). reflexivity.
  Qed.

  Lemma integral_rind `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A)
    : integral mu (rind A) = to_real (mu A).
  Proof. rewrite (integral_nonneg_eq mu _ (rind_nonneg A)). exact (ap to_real (lintegral_rind A mA)). Qed.

  Lemma integrable_rind_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} (A : X -> HProp) (mA : is_measurable A) (h : mu A <> infty)
    (f : X -> R) `{!IsMeasurableMap f} (B : R) (hB : forall x, A x -> Rabs (f x) ≤ B)
    : IsIntegrable mu (fun x => rind A x * f x).
  Proof.
    pose proof (measurable_rind A mA). pose proof (integrable_rind A mA h).
    refine (integrable_dominated mu _ (fun x => B * rind A x) _). intros x.
    destruct (LEM (A x) _) as [a | n].
    - rewrite (rind_in A x a). refine (Rle_trans _ _ _ _ (Rle_abs _)).
      assert (e : 1 * f x = f x) by cring_paths. assert (e' : B * 1 = B) by cring_paths.
      rewrite e, e'. exact (hB x a).
    - rewrite (rind_out A x n). assert (e : 0 * f x = 0) by cring_paths. rewrite e, Rabs_R0.
      exact (Rabs_pos _).
  Qed.

End Indicator.

(** [rind_nonneg] takes excluded middle and univalence once [R] is the
    cuts, which its conclusion does not determine, so [auto] would drop
    a [Hint Resolve] of it. *)
#[export] Hint Extern 1 (le zero (rind _ _)) => simple apply rind_nonneg : positivity.

Example positivity_rind `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} (A : X -> HProp) (x : X)
  : 0 ≤ rind A x * rind A x + rind A x.
Proof. positivity. Qed.

(** * 4. Bounded functions on a finite measure

    Outside the section, so that the lemma has its own universes. *)

(** A bounded measurable function is integrable against a finite
    measure, as [rind ⊤ * F]. *)
Lemma integrable_bounded_finite `{lem : ExcludedMiddle} `{ua : Univalence}
    {Y : Type} `{IsSigmaAlgebra Y}
  (lam : (Y -> HProp) -> ennreal) `{!IsMeasure lam} (hl : lam ⊤ <> infty)
  (F : Y -> R) `{!IsMeasurableMap F} (B : R) (hB : forall y, Rabs (F y) ≤ B)
  : IsIntegrable lam F.
Proof.
  pose proof (integrable_rind_mult lam ⊤ measurable_top hl F B (fun y _ => hB y)) as i.
  refine (transport (IsIntegrable lam) _ i). apply path_forall. intros y.
  rewrite (rind_in ⊤ y tt). cring_paths.
Qed.
