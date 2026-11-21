(** Fisher information and the Cramér–Rao bound for a one-parameter
    model. A regular model ([IsRegularModel]) is a family of positive
    densities [p θ] over a measure [μ], each of integral [1] and
    derivable in [θ] with derivative [p' θ]; positivity, in place of a
    support free of [θ], makes the score [p'/p] ([score]) total. With
    [E_θ T = ∫ T p θ] ([model_expect]) the Fisher information is
    [I(θ) = E_θ (score²)] ([fisher_info]).

    Where [|p' s| ≤ g] near [θ] for an integrable [g], differentiating
    [∫ p s = 1] under the integral (Measure/DerivableIntegral) gives
    [∫ p' θ = 0], so the score has mean [0] ([score_mean]). Where also
    [|T p' s| ≤ g_T], the derivative of [s ↦ E_s T] at [θ] is
    [∫ T p' θ = E_θ ((T - E_θ T) score)] ([score_covariance]). The
    Cauchy–Schwarz inequality for the weight [p θ]
    ([weighted_cauchy_schwarz]), from [0 ≤ ∫ (u - l v)² w] for every [l]
    ([quadratic_cauchy_schwarz]), then gives the Cramér–Rao bound
    [(d/dθ E_θ T)² ≤ Var_θ T · I(θ)] ([cramer_rao]), stated as a product
    so that [I(θ) = 0] needs no case.

    Original, following Gentle, *Theory of Statistics* (the PDF
    ©2000–2025), (1.83) for the Fisher information and Theorem 3.7
    (the information inequality, (3.39), p. 234) for the bound, read for
    the statements, in one parameter; the proof is the covariance
    inequality route that Gentle mentions after the theorem.

    Contents:
    1. Regular models
    2. A weighted Cauchy–Schwarz inequality
    3. The score
    4. The Cramér–Rao bound
    5. Examples

    Layer: Statistics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Derivatives.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integral Integrable IntegralLinear DerivableIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** [C² ≤ A B] when [A - 2 l C + l² B ≥ 0] for every [l] and [B ≥ 0]. *)
Lemma quadratic_cauchy_schwarz `{lem : ExcludedMiddle} `{ua : Univalence} (A B C : R) (hB : 0 ≤ B)
  (h : forall l, 0 ≤ A - 2 * l * C + l * l * B)
  : C * C ≤ A * B.
Proof.
  destruct (Rle_lt_dec B 0) as [b | b].
  - assert (e : B = 0) by exact (Rle_antisym _ _ b hB). rewrite e.
    assert (z : A * 0 = 0) by cring_paths. rewrite z.
    destruct (Rle_lt_dec (C * C) 0) as [c | c]; [exact c |].
    assert (cn : C <> 0).
    { intro q. rewrite q in c. assert (z' : (0 : R) * 0 = 0) by cring_paths. rewrite z' in c.
      exact (Rlt_irrefl _ c). }
    pose proof (h ((A + 1) / (2 * C))) as k. rewrite e in k.
    assert (q : A - 2 * ((A + 1) / (2 * C)) * C + (A + 1) / (2 * C) * ((A + 1) / (2 * C)) * 0
                = - 1).
    { cfield_paths. split; [apply Rlt_neq; exact Rlt_0_2 | exact cn]. }
    rewrite q in k. pose proof Rlt_0_1. linarith.
  - pose proof (h (C / B)) as k.
    assert (q : A - 2 * (C / B) * C + C / B * (C / B) * B = (A * B - C * C) / B).
    { cfield_paths. exact (Rlt_neq _ b). }
    rewrite q in k.
    pose proof (Rmult_le_compat_r B _ _ (Rlt_le_incl _ _ b) k) as k'.
    assert (q' : (A * B - C * C) / B * B = A * B - C * C).
    { cfield_paths. exact (Rlt_neq _ b). }
    assert (z : 0 * B = 0) by cring_paths.
    rewrite q', z in k'. linarith.
Qed.

Section Fisher.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal).

  (** * 1. Regular models *)

  Class IsRegularModel `{lem : ExcludedMiddle} `{ua : Univalence} (p p' : R -> X -> R) := {
    regular_measurable' : forall th, IsMeasurableMap (p' th) ;
    regular_pos : forall th x, 0 < p th x ;
    regular_integrable : forall th, IsIntegrable mu (p th) ;
    regular_total : forall th, integral mu (p th) = 1 ;
    regular_derivative : forall th x, derivable_pt_lim (fun s => p s x) th (p' th x) }.

  (** The score [∂ log p / ∂θ = p' / p]. *)
  Definition score `{lem : ExcludedMiddle} `{ua : Univalence}
    (p p' : R -> X -> R) (th : R) (x : X) : R := p' th x / p th x.

  (** [E_θ T = ∫ T p θ dμ]. *)
  Definition model_expect `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R -> X -> R) (th : R) (T : X -> R) : R
    := integral mu (fun x => T x * p th x).

  (** [I(θ) = E_θ (score²)]. *)
  Definition fisher_info `{lem : ExcludedMiddle} `{ua : Univalence}
    (p p' : R -> X -> R) (th : R) : R
    := model_expect p th (fun x => score p p' th x * score p p' th x).

  (** * 2. A weighted Cauchy–Schwarz inequality *)

  Section CauchySchwarz.

    Context (u v w : X -> R) (hw : forall x, 0 ≤ w x).

    Lemma integrable_weighted_cross `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      `{IsMeasurableMap0 : !IsMeasurableMap (fun x => u x * v x * w x)}
      `{IsIntegrable0 : !IsIntegrable mu (fun x => u x * u x * w x)}
      `{IsIntegrable1 : !IsIntegrable mu (fun x => v x * v x * w x)}
      : IsIntegrable mu (fun x => u x * v x * w x).
    Proof.
      refine (integrable_dominated mu _ (fun x => u x * u x * w x + v x * v x * w x) _).
      intro x. refine (Rle_trans _ _ _ _ (Rle_abs _)).
      rewrite !Rabs_mult, (Rabs_pos_eq (w x) (hw x)).
      assert (s : Rabs (u x) * Rabs (u x) = u x * u x).
      { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr _)). }
      assert (t : Rabs (v x) * Rabs (v x) = v x * v x).
      { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr _)). }
      pose proof (Rle_0_sqr (Rabs (u x) - Rabs (v x))) as q.
      pose proof (Rmult_le_pos _ _ (Rmult_le_pos _ _ (Rabs_pos (u x)) (Rabs_pos (v x))) (hw x)).
      pose proof (Rmult_le_compat_r (w x) _ _ (hw x)
                    (Rle_trans _ _ _ (Rle_refl (Rabs (u x) * Rabs (v x))) (Rle_refl _))).
      assert (d : u x * u x * w x + v x * v x * w x - Rabs (u x) * Rabs (v x) * w x
                  = ((Rabs (u x) - Rabs (v x)) * (Rabs (u x) - Rabs (v x))) * w x
                    + Rabs (u x) * Rabs (v x) * w x).
      { rewrite <- s, <- t. cring_paths. }
      pose proof (Rmult_le_pos _ _ q (hw x)). linarith.
    Qed.

    (** [(∫ u v w)² ≤ ∫ u² w · ∫ v² w]. *)
    Theorem weighted_cauchy_schwarz `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu}
      `{IsMeasurableMap0 : !IsMeasurableMap (fun x => u x * v x * w x)}
      `{IsIntegrable0 : !IsIntegrable mu (fun x => u x * u x * w x)}
      `{IsIntegrable1 : !IsIntegrable mu (fun x => v x * v x * w x)}
      : integral mu (fun x => u x * v x * w x) * integral mu (fun x => u x * v x * w x)
        ≤ integral mu (fun x => u x * u x * w x) * integral mu (fun x => v x * v x * w x).
    Proof.
      pose proof integrable_weighted_cross.
      refine (quadratic_cauchy_schwarz _ _ _
                (integral_nonneg mu _ (fun x => Rmult_le_pos _ _ (Rle_0_sqr _) (hw x))) _).
      intro l.
      refine (Rle_trans _ _ _
                (integral_nonneg mu (fun x => (u x - l * v x) * (u x - l * v x) * w x)
                   (fun x => Rmult_le_pos _ _ (Rle_0_sqr _) (hw x))) (Rle_of_eq _ _ _)).
      assert (ef : (fun x => (u x - l * v x) * (u x - l * v x) * w x)
                   = (fun x => u x * u x * w x + ((- (2 * l)) * (u x * v x * w x)
                                                  + (l * l) * (v x * v x * w x)))).
      { apply path_forall. intro x. cring_paths. }
      rewrite ef.
      rewrite (integral_plus mu (fun x => u x * u x * w x)
                 (fun x => - (2 * l) * (u x * v x * w x) + l * l * (v x * v x * w x))).
      rewrite (integral_plus mu (fun x => - (2 * l) * (u x * v x * w x))
                 (fun x => l * l * (v x * v x * w x))).
      rewrite (integral_scal mu (- (2 * l)) (fun x => u x * v x * w x)),
        (integral_scal mu (l * l) (fun x => v x * v x * w x)).
      cring_paths.
    Qed.

  End CauchySchwarz.

  (** * 3. The score *)

  Context `{HasTrChoice 0 nat} (p p' : R -> X -> R).

  Lemma score_times `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (th : R) (x : X) : score p p' th x * p th x = p' th x.
  Proof. unfold score. cfield_paths. exact (Rlt_neq _ (regular_pos th x)). Qed.

  (** [∫ p' θ = 0], differentiating [∫ p s = 1]. *)
  Lemma integral_derivative_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (th : R) (g : X -> R) `{!IsIntegrable mu g} (delta : R)
    (hdelta : 0 < delta) (hdom : forall s x, Rabs (s - th) < delta -> Rabs (p' s x) ≤ g x)
    : IsIntegrable mu (p' th) * (integral mu (p' th) = 0).
  Proof.
    destruct (derivable_integral mu p p' th (fun s => regular_integrable s)
                (fun s x => regular_derivative s x) g delta hdelta hdom) as [ip d].
    refine (ip, _).
    refine (uniqueness_limite _ th _ _ d _).
    exact (derivable_pt_lim_ext (fun _ => 1) _ th 0 (fun s => (regular_total s)^)
             (derivable_pt_lim_const 1 th)).
  Qed.

  (** The score has mean [0]. *)
  Theorem score_mean `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (th : R) (g : X -> R) `{!IsIntegrable mu g} (delta : R)
    (hdelta : 0 < delta) (hdom : forall s x, Rabs (s - th) < delta -> Rabs (p' s x) ≤ g x)
    : model_expect p th (score p p' th) = 0.
  Proof.
    unfold model_expect. rewrite (ap (integral mu) (path_forall _ _ (score_times th))).
    exact (snd (integral_derivative_zero th g delta hdelta hdom)).
  Qed.

  (** [d/dθ E_θ T = E_θ ((T - E_θ T) score)]. *)
  Theorem score_covariance `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (T : X -> R) `{!IsMeasurableMap T} (th : R)
    (hT : forall s, IsIntegrable mu (fun x => T x * p s x))
    (g gT : X -> R) `{!IsIntegrable mu g} `{!IsIntegrable mu gT} (delta : R) (hdelta : 0 < delta)
    (hdom : forall s x, Rabs (s - th) < delta -> Rabs (p' s x) ≤ g x)
    (hdomT : forall s x, Rabs (s - th) < delta -> Rabs (T x * p' s x) ≤ gT x)
    : derivable_pt_lim (fun s => model_expect p s T) th
        (model_expect p th (fun x => (T x - model_expect p th T) * score p p' th x)).
  Proof.
    destruct (integral_derivative_zero th g delta hdelta hdom) as [ip z].
    destruct (derivable_integral mu (fun s x => T x * p s x) (fun s x => T x * p' s x) th hT
                (fun s x => derivable_pt_lim_scal (T x) _ s _ (regular_derivative s x))
                gT delta hdelta hdomT) as [iT d].
    refine (transport (derivable_pt_lim _ th) _ d).
    set (m := model_expect p th T). unfold model_expect.
    assert (ef : (fun x => (T x - m) * score p p' th x * p th x)
                 = (fun x => T x * p' th x + (- m) * p' th x)).
    { apply path_forall. intro x. unfold score. cfield_paths.
      exact (Rlt_neq _ (regular_pos th x)). }
    rewrite ef, (integral_plus mu (fun x => T x * p' th x) (fun x => - m * p' th x)),
      (integral_scal mu (- m) (p' th)), z.
    cring_paths.
  Qed.

  (** * 4. The Cramér–Rao bound *)

  (** [(d/dθ E_θ T)² ≤ Var_θ T · I(θ)]. *)
  Theorem cramer_rao `{lem : ExcludedMiddle} `{ua : Univalence} `{IsMeasure0 : !IsMeasure mu}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (T : X -> R) `{!IsMeasurableMap T} (th e : R)
    (hT : forall s, IsIntegrable mu (fun x => T x * p s x))
    (g gT : X -> R) `{!IsIntegrable mu g} `{!IsIntegrable mu gT} (delta : R) (hdelta : 0 < delta)
    (hdom : forall s x, Rabs (s - th) < delta -> Rabs (p' s x) ≤ g x)
    (hdomT : forall s x, Rabs (s - th) < delta -> Rabs (T x * p' s x) ≤ gT x)
    `{!IsIntegrable mu (fun x => T x * T x * p th x)}
    `{!IsIntegrable mu (fun x => score p p' th x * score p p' th x * p th x)}
    (he : derivable_pt_lim (fun s => model_expect p s T) th e)
    : e * e ≤ model_expect p th (fun x => (T x - model_expect p th T) * (T x - model_expect p th T))
              * fisher_info p p' th.
  Proof.
    pose proof (uniqueness_limite _ th _ _ he
                  (score_covariance T th hT g gT delta hdelta hdom hdomT)) as ee.
    rewrite ee. set (m := model_expect p th T).
    pose proof (fun s => regular_integrable s).
    pose proof (regular_measurable' th).
    assert (hw : forall x, 0 ≤ p th x) by (intro x; exact (Rlt_le_incl _ _ (regular_pos th x))).
    assert (mc : IsMeasurableMap (fun x => (T x - m) * score p p' th x * p th x)).
    { refine (transport IsMeasurableMap
                (path_forall (fun x => (T x - m) * p' th x) _ (fun x => _)) _).
      unfold score. cfield_paths. exact (Rlt_neq _ (regular_pos th x)). }
    assert (iu : IsIntegrable mu (fun x => (T x - m) * (T x - m) * p th x)).
    { refine (integrable_dominated mu _ (fun x => 2 * (T x * T x * p th x) + (2 * (m * m)) * p th x)
                _).
      intro x. pose proof (Rmult_le_pos _ _ (Rle_0_sqr (T x - m)) (hw x)) as a.
      pose proof (Rmult_le_pos _ _ (Rle_0_sqr (T x + m)) (hw x)) as b.
      rewrite (Rabs_pos_eq _ a). refine (Rle_trans _ _ _ _ (Rle_abs _)).
      assert (d : 2 * (T x * T x * p th x) + 2 * (m * m) * p th x - (T x - m) * (T x - m) * p th x
                  = (T x + m) * (T x + m) * p th x) by cring_paths.
      linarith. }
    exact (weighted_cauchy_schwarz (fun x => T x - m) (score p p' th) (p th) hw).
  Qed.

  (** * 5. Examples *)

  Example score_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (th : R) (x : X) : score p p' th x = p' th x / p th x := idpath.

  Example fisher_info_at `{lem : ExcludedMiddle} `{ua : Univalence} (th : R)
    : fisher_info p p' th
      = integral mu (fun x => score p p' th x * score p p' th x * p th x) := idpath.

  (** Under a regular model, [E_θ 1 = 1]. *)
  Example model_expect_one `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsRegularModel0 : !IsRegularModel p p'}
    (th : R) : model_expect p th (fun _ => 1) = 1.
  Proof.
    unfold model_expect.
    rewrite (ap (integral mu) (path_forall (fun x => 1 * p th x) (p th) (fun x => Rmult_1_l _))).
    exact (regular_total th).
  Qed.

End Fisher.
