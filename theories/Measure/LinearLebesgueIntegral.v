(** The linear change of variables for the Lebesgue integral on [Rⁿ]:
    for an invertible matrix [A] with inverse [B] and an [f : Rⁿ -> [0, ∞]]
    measurable for the Lebesgue σ-algebra, the completion of the Borel
    one ([LinearLebesgue]), [∫ f(A x) dλ̄ⁿ = |det A|⁻¹ ∫ f dλ̄ⁿ]
    ([lintegral_linear_complete]) and [∫ f(B x) dλ̄ⁿ = |det A| ∫ f dλ̄ⁿ]
    ([lintegral_linear_complete_image]). The proof is that of
    [LinearIntegral]'s Borel form, run at the completed σ-algebra: the
    integral of [f ∘ A] is that of [f] against the pushforward of [λ̄ⁿ]
    along [A] ([ChangeOfVariables]), which on Lebesgue measurable sets is
    [|det A|⁻¹ λ̄ⁿ] ([LinearLebesgue]'s [lebesgue_vec_complete_linear]);
    [MeasureAgree] replaces one by the other and [IntegralScaling] takes
    the constant out. No Borel representative of [f] is needed.

    The integral against the completion of any measure [mu] is the
    integral against [mu], for every [f : X -> [0, ∞]]
    ([lintegral_completion]): a simple function measurable for the
    completion lies above one measurable for [mu] with the same integral,
    each set replaced by a measurable set inside it that agrees with it
    off a null set ([Completion]'s [inner_rep]). So for Borel [f] the
    integrals against [λ̄ⁿ] and [λⁿ] agree
    ([lintegral_lebesgue_vec_complete]), and the theorems here extend
    [LinearIntegral]'s.

    Original, following Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; author's preliminary
    version), Exercise 1.3.16, p. 66 (read on the rendered page
    2026-11-14), for both forms of the statement, with Tao's Lebesgue
    measurable [f] read as measurable for the completion of [λⁿ]. Tao's
    Lebesgue σ-algebra is defined through the outer measure; that it is
    the completion (his Exercise 1.4.27, p. 94) is not proved here. Under
    [Univalence], [ExcludedMiddle] and [HasTrChoice 0 nat].

    Contents:
    1. Integrals against a completion
    2. Lebesgue measurable maps under a matrix
    3. The change of variables

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import Fin Notations Orders Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Algebra Require Import Matrix MatrixRing.
From Quince.LinearAlgebra Require Import Determinant LinearMap.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedSeries ExtendedArith Measure
  MeasurableExtended SimpleIntegral Integral IntegralScaling ChangeOfVariables VecSigma LebesgueVec
  AlmostEverywhere MeasureAgree Completion LinearLebesgue LinearIntegral.

Local Open Scope hierarchy_scope.

(** * 1. Integrals against a completion *)

(** A simple function measurable for the completion lies above one measurable
    for [mu] with the same integral: each set is replaced by a measurable set
    inside it that agrees with it off a null set. *)
Lemma srep_completion_inner `{lem : ExcludedMiddle} `{ua : Univalence}
  {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
  (l : srep X) (ml : @srep_measurable X (measurable_completion mu) l)
  : merely {l' : srep X & ((srep_measurable l' * (forall x, srep_value l' x ≤ srep_value l x))
                           * (srep_integral mu l' = srep_integral (completion_measure mu) l))%type}.
Proof.
  unfold srep_integral. induction l as [| [c E] l IH].
  - refine (tr (Hierarchy.List.nil; ((tt, fun x => _), idpath))). ennreal_solve.
  - destruct ml as [mE ml]. pose proof (IH ml) as r. clear IH. strip_truncations.
    destruct mE as [F [mF a]]. destruct r as [l' [[ml' hl'] el']].
    refine (tr (Hierarchy.List.cons (c, inner_rep mu E F a) l';
                (((measurable_inner_rep mu E F mF a, ml'), _), _))).
    + intros x. cbn [srep_value]. apply ennreal_plus_le_compat; [| exact (hl' x)].
      apply ennreal_mult_le_compat_l.
      destruct (LEM (inner_rep mu E F a x) _) as [i | ni].
      * rewrite (indicator_in _ x i), (indicator_in _ x (inner_rep_subset mu E F a x i)).
        ennreal_solve.
      * rewrite (indicator_out _ x ni). exact (zero_le _).
    + cbn [srep_integral_on]. rewrite el'. apply (ap (fun t => t + _)), ap. symmetry.
      refine (completion_measure_eq mu (E ⊓ ⊤) _
                (measurable_meet _ _ (measurable_inner_rep mu E F mF a) measurable_top) _).
      refine (ae_mono mu _ _ _ (inner_rep_ae mu E F a)).
      intros x [p q]. split; intros [u v]; [exact (p u, v) | exact (q u, v)].
Qed.

(** A simple function measurable for [mu] is measurable for its completion. *)
Lemma srep_measurable_completion `{ua : Univalence} {X : Type} `{IsSigmaAlgebra X}
  (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (l : srep X) (ml : srep_measurable l)
  : @srep_measurable X (measurable_completion mu) l.
Proof.
  induction l as [| [c E] l IH]; [exact tt |].
  exact (completion_of_measurable mu E (fst ml), IH (snd ml)).
Qed.

(** The integral against the completion is the integral against [mu], for
    every [f : X -> [0, ∞]]. *)
Theorem lintegral_completion `{lem : ExcludedMiddle} `{ua : Univalence} {X : Type}
  `{IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (f : X -> ennreal)
  : @lintegral _ _ X (measurable_completion mu) (completion_measure mu) f = lintegral mu f.
Proof.
  apply (HoTT.Basics.Classes.antisymmetry (≤)).
  - refine (@lintegral_le _ _ X (measurable_completion mu) (completion_measure mu) f _ _).
    intros l ml hl.
    pose proof (srep_completion_inner mu l ml) as r. strip_truncations.
    destruct r as [l' [[ml' hl'] e]]. rewrite <- e.
    exact (le_lintegral mu f l' ml' (fun x => HoTT.Basics.Overture.transitivity (hl' x) (hl x))).
  - apply lintegral_le. intros l ml hl.
    rewrite (srep_integral_agree mu (completion_measure mu)
               (fun U mU => (completion_measure_measurable mu U mU)^) l ml).
    exact (@le_lintegral _ _ X (measurable_completion mu) (completion_measure mu) f l
             (srep_measurable_completion mu l ml) hl).
Qed.

(** On [Rⁿ]: the integral against [λ̄ⁿ] is the integral against [λⁿ]. *)
Corollary lintegral_lebesgue_vec_complete `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat}
  (n : nat)
  (f : (Fin n -> R) -> ennreal)
  : @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n) f
    = lintegral (lebesgue_vec n) f.
Proof. exact (lintegral_completion (lebesgue_vec n) f (IsMeasure0 := ismeasure_lebesgue_vec n)). Qed.

(** * 2. Lebesgue measurable maps under a matrix *)

(** An invertible matrix is measurable from the Lebesgue σ-algebra to itself. *)
Lemma measurable_lebesgue_matrix_apply `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat}
  (n : nat) (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  : @IsMeasurableMap (Fin n -> R) (Fin n -> R) (measurable_lebesgue_vec n)
      (measurable_lebesgue_vec n) (fun x => matrix_apply A x).
Proof. intros E mE. exact (fst (lebesgue_vec_complete_linear n A B inv E mE)). Qed.

(** * 3. The change of variables *)

(** Tao's Exercise 1.3.16, second form: [∫ f(A x) dx = |det A|⁻¹ ∫ f]. *)
Theorem lintegral_linear_complete `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat} (n : nat)
  (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (f : (Fin n -> R) -> ennreal)
  (mf : @IsMeasurableMap _ _ (measurable_lebesgue_vec n) measurable_ennreal f)
  : @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n) (fun x => f (matrix_apply A x))
    = of_real (/ Rabs (det A))
      * @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n) f.
Proof.
  refine ((_ : @lintegral _ _ _ (measurable_lebesgue_vec n)
                 (epushforward (fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))
                    (lebesgue_vec_complete n)) f
               = @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n)
                   (fun x => f (matrix_apply A x)))^
          @ (_ : _ = @lintegral _ _ _ (measurable_lebesgue_vec n)
                       (fun E => of_real (/ Rabs (det A)) * lebesgue_vec_complete n E) f) @ _).
  - exact (@lintegral_pushforward _ _ _ _ (measurable_lebesgue_vec n)
             (issigmaalgebra_lebesgue_vec n) (measurable_lebesgue_vec n)
             (issigmaalgebra_lebesgue_vec n) (fun x : Fin n -> R => (matrix_apply A x : Fin n -> R))
             (measurable_lebesgue_matrix_apply n A B inv) (lebesgue_vec_complete n)
             (ismeasure_lebesgue_vec_complete n) f mf).
  - exact (@lintegral_agree _ _ _ (measurable_lebesgue_vec n) (issigmaalgebra_lebesgue_vec n) _ _
             (fun E mE => snd (lebesgue_vec_complete_linear n A B inv E mE)) f).
  - pose proof (Rlt_le_incl _ _ (Rinv_pos _ (abs_det_invertible_pos A B inv))) as hc.
    rewrite (of_real_fin _ hc).
    exact (@lintegral_measure_scale _ _ _ (measurable_lebesgue_vec n)
             (issigmaalgebra_lebesgue_vec n) (lebesgue_vec_complete n)
             (ismeasure_lebesgue_vec_complete n) (_; hc) f mf).
Qed.

(** Tao's Exercise 1.3.16, first form: [∫ f(B x) dx = |det A| ∫ f] for the
    inverse [B] of [A]. *)
Corollary lintegral_linear_complete_image `{lem : ExcludedMiddle} `{ua : Univalence}
  `{HasTrChoice 0 nat}
  (n : nat) (A B : matrix (R := R) n n) (inv : matrix_inverse A B)
  (f : (Fin n -> R) -> ennreal)
  (mf : @IsMeasurableMap _ _ (measurable_lebesgue_vec n) measurable_ennreal f)
  : @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n)
      (fun x => f (matrix_apply B x))
    = of_real (Rabs (det A))
      * @lintegral _ _ _ (measurable_lebesgue_vec n) (lebesgue_vec_complete n) f.
Proof.
  refine (lintegral_linear_complete n B A (snd inv, fst inv) f mf @ _).
  pose proof (abs_det_invertible_pos B A (snd inv, fst inv)) as hB.
  assert (p : Rabs (det A) * Rabs (det B) = 1).
  { rewrite <- Rabs_mult, (det_inverse_mult A B inv). exact Rabs_R1. }
  apply (ap (fun r => of_real r * _)).
  transitivity (/ Rabs (det B) * (Rabs (det A) * Rabs (det B))).
  - rewrite p. cring_paths.
  - cfield_paths. intros q. rewrite q in hB. exact (Rlt_irrefl _ hB).
Qed.
