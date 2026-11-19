(** Test variations for the calculus of variations: a [C¹] plateau on [[c, d]].

    For [ε > 0], [rise c ε] is the primitive from [c] of the tent
    [Measure/Tent.tent c (c + ε) (ε / 2)]: [0] up to [c], increasing on [[c, c + ε]] to a value
    [m > 0], and [m] from [c + ε] on ([rise_left], [rise_right], [rise_le], [rise_top_pos]).

    For [c + ε ≤ d - ε], the plateau [var_plateau], [η x = rise x · rise (c + d - x)], is [0]
    outside [[c, d]], equal to [m · rise x] on [[c, c + ε]], and at most [m²]. It is
    differentiable everywhere with the continuous derivative [var_plateau_deriv], by the product
    and chain rules, since a primitive of a continuous function is differentiable; no corner
    needs a separate argument. So it is a variation on any [[a, b]] containing [[c, d]]
    ([isvariation_plateau]). On [[c, c + ε]] it climbs by [m²], so [∫_c^(c+ε) η'² ≥ m⁴ / ε]
    ([plateau_deriv_sq]): integrate [η'² ≥ 2 k η' - k²], with [k = m² / ε], by the fundamental
    theorem of calculus.

    Original. D. Liberzon, *Calculus of Variations and Optimal Control Theory*, the author's
    preliminary copy of the Princeton book, 2.6.1, p. 48 and Figure 2.12, p. 49, draws such a
    test function, with pulses of width [ε] and height about [1 / ε], and gives no formula; the
    formula here is this file's.

    Legendre's condition, which uses it, is in Differential/Legendre.

    Contents:
    1. The rising step
    2. The plateau

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Continuity Derivatives ChainRule Integral
  IntegralLinear IntegralAdditive IntegralContinuous IntegralPositive ImproperShift
  Primitive FTC.
From Quince.Measure Require Import Tent.
From Quince.Differential Require Import FundamentalLemma.
Local Open Scope hierarchy_scope.

(** * 1. The rising step *)

(** The primitive from [c] of the tent on [[c, c + ε]]. *)
Definition rise `{lem : ExcludedMiddle} `{ua : Univalence} (c e : R) : R -> R
  := primitive (tent c (c + e) (e / 2)) (continuity_pt_tent c (c + e) (e / 2)) c.

Example rise_at_start `{lem : ExcludedMiddle} `{ua : Univalence} (c e : R) : rise c e c = 0
  := primitive_a _ _ c.

Section Rise.

  Context (c e : R) (pe : 0 < e).

  Local Definition pw `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < e / 2 := Rhalf_pos e pe.

  Local Definition ti `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (uv : u ≤ v) : Riemann_integrable (tent c (c + e) (e / 2)) u v
    := continuity_implies_RiemannInt _ u v uv (fun x _ _ => continuity_pt_tent _ _ _ x).

  Lemma tent_left `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : x ≤ c) : tent c (c + e) (e / 2) x = 0.
  Proof. exact (tent_out c (c + e) (e / 2) pw x (inl hx)). Qed.

  Lemma tent_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : c + e ≤ x) : tent c (c + e) (e / 2) x = 0.
  Proof. exact (tent_out c (c + e) (e / 2) pw x (inr hx)). Qed.

  Lemma derivable_rise `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : derivable_pt_lim (rise c e) x (tent c (c + e) (e / 2) x).
  Proof. exact (derivable_pt_lim_primitive _ _ c x). Qed.

  Lemma rise_left `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : x ≤ c) : rise c e x = 0.
  Proof.
    destruct (Rle_lt_dec c x) as [cx | xc].
    - rewrite (Rle_antisym _ _ hx cx). exact (primitive_a _ _ c).
    - unfold rise. rewrite (primitive_lt _ _ c x xc (ti x c (Rlt_le_incl _ _ xc))).
      rewrite (RiemannInt_ext_on _ (fun _ => 0) x c _
                 (Riemann_integrable_const 0 x c (Rlt_le_incl _ _ xc))
                 (fun t _ t2 => tent_left t t2)).
      rewrite RiemannInt_const. cring_paths.
  Qed.

  Lemma rise_mid `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : c ≤ x) : rise c e x = RiemannInt _ c x (ti c x hx).
  Proof. exact (primitive_le _ _ c x hx _). Qed.

  Lemma rise_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ rise c e x.
  Proof.
    destruct (Rle_lt_dec x c) as [xc | cx].
    - rewrite (rise_left x xc). exact (Rle_refl 0).
    - rewrite (rise_mid x (Rlt_le_incl _ _ cx)).
      pose proof (fst (RiemannInt_bounds _ c x 0 1 (ti c x (Rlt_le_incl _ _ cx))
                         (fun t _ _ => tent_nonneg _ _ _ t) (fun t _ _ => tent_le_one _ _ _ t)))
        as B.
      assert (z : 0 * (x - c) = 0) by cring_paths. rewrite z in B. exact B.
  Qed.

  Lemma rise_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (hx : c + e ≤ x) : rise c e x = rise c e (c + e).
  Proof.
    assert (ce : c ≤ c + e) by linarith.
    rewrite (rise_mid x (Rle_trans _ _ _ ce hx)), (rise_mid (c + e) ce).
    rewrite <- (RiemannInt_Chasles _ c (c + e) x (ti c (c + e) ce) (ti (c + e) x hx)).
    rewrite (RiemannInt_ext_on _ (fun _ => 0) (c + e) x _ (Riemann_integrable_const 0 _ x hx)
               (fun t t1 _ => tent_right t t1)).
    rewrite RiemannInt_const. cring_paths.
  Qed.

  Lemma rise_le `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : rise c e x ≤ rise c e (c + e).
  Proof.
    destruct (Rle_lt_dec x c) as [xc | cx].
    { rewrite (rise_left x xc). exact (rise_nonneg (c + e)). }
    destruct (Rle_lt_dec (c + e) x) as [ex | xe].
    { rewrite (rise_right x ex). exact (Rle_refl _). }
    assert (ce : c ≤ c + e) by linarith.
    rewrite (rise_mid x (Rlt_le_incl _ _ cx)), (rise_mid (c + e) ce).
    rewrite <- (RiemannInt_Chasles _ c x (c + e) (ti c x (Rlt_le_incl _ _ cx))
                  (ti x (c + e) (Rlt_le_incl _ _ xe))).
    pose proof (fst (RiemannInt_bounds _ x (c + e) 0 1 (ti x (c + e) (Rlt_le_incl _ _ xe))
                       (fun t _ _ => tent_nonneg _ _ _ t) (fun t _ _ => tent_le_one _ _ _ t)))
      as B.
    assert (z : 0 * (c + e - x) = 0) by cring_paths. rewrite z in B. linarith.
  Qed.

  Lemma rise_top_pos `{lem : ExcludedMiddle} `{ua : Univalence} : 0 < rise c e (c + e).
  Proof.
    destruct (Rle_lt_dec (rise c e (c + e)) 0) as [n | p]; [| exact p].
    apply Empty_rec.
    assert (ce : c < c + e) by linarith.
    pose proof (Rle_antisym _ _ n (rise_nonneg (c + e))) as Z.
    rewrite (rise_mid (c + e) (Rlt_le_incl _ _ ce)) in Z.
    pose proof (Rhalf_sum e) as hs.
    assert (m1 : c ≤ c + e / 2) by (pose proof pw; linarith).
    assert (m2 : c + e / 2 ≤ c + e) by (pose proof pw; linarith).
    pose proof (RiemannInt_nonneg_zero _ c (c + e) ce
                  (fun x _ _ => continuity_pt_tent _ _ _ x) (fun t _ _ => tent_nonneg _ _ _ t)
                  _ Z (c + e / 2) m1 m2) as T.
    assert (i1 : c + e / 2 ≤ c + e / 2) by exact (Rle_refl _).
    assert (i2 : c + e / 2 ≤ c + e - e / 2) by linarith.
    rewrite (tent_in c (c + e) (e / 2) pw _ i1 i2) in T.
    pose proof Rlt_0_1 as one0. rewrite T in one0. exact (Rlt_irrefl 0 one0).
  Qed.

End Rise.

(** * 2. The plateau *)

(** [rise x · rise (c + d - x)]: [0] outside [[c, d]]. *)
Definition var_plateau `{lem : ExcludedMiddle} `{ua : Univalence}
    (c d e x : R) : R := rise c e x * rise c e (c + d - x).

Definition var_plateau_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (c d e x : R) : R
  := tent c (c + e) (e / 2) x * rise c e (c + d - x)
     - rise c e x * tent c (c + e) (e / 2) (c + d - x).

Example plateau_at_start `{lem : ExcludedMiddle} `{ua : Univalence}
    (c d e : R) : var_plateau c d e c = 0.
Proof. unfold var_plateau. rewrite rise_at_start. cring_paths. Qed.

Example plateau_deriv_at_start `{lem : ExcludedMiddle} `{ua : Univalence} (c d e : R) (pe : 0 < e)
  : var_plateau_deriv c d e c = 0.
Proof.
  unfold var_plateau_deriv. rewrite rise_at_start, (tent_left c e pe c (Rle_refl c)). cring_paths.
Qed.

Section Plateau.

  Context (c d e : R) (pe : 0 < e) (hcd : c + e ≤ d - e).

  (** The height of the plateau is [m²], with [m = rise c ε (c + ε)]. *)
  Local Notation m := (rise c e (c + e)).

  Lemma derivable_rise_reflect `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : derivable_pt_lim (fun t => rise c e (c + d - t)) x (- tent c (c + e) (e / 2) (c + d - x)).
  Proof.
    pose proof (derivable_pt_lim_affine (rise c e) (c + d) (- 1) x _ (derivable_rise c e _)) as D.
    assert (ex : c + d + x * - 1 = c + d - x) by cring_paths. rewrite ex in D.
    refine (derivable_pt_lim_ext _ _ x _ (fun t => ap (rise c e) _)
              (transport (derivable_pt_lim _ x) _ D)).
    - cring_paths.
    - cring_paths.
  Qed.

  Lemma derivable_plateau `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : derivable_pt_lim (var_plateau c d e) x (var_plateau_deriv c d e x).
  Proof.
    refine (transport (derivable_pt_lim _ x) _
              (derivable_pt_lim_mult _ _ x _ _ (derivable_rise c e x) (derivable_rise_reflect x))).
    unfold var_plateau_deriv. cring_paths.
  Qed.

  Lemma continuity_plateau_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : continuity_pt (var_plateau_deriv c d e) x.
  Proof.
    pose proof (fun x => derivable_continuous_pt _ x _ (derivable_rise c e x)) as cr.
    pose proof (derivable_continuous_pt _ x _ (derivable_rise_reflect x)) as crr.
    assert (ct : continuity_pt (fun t => tent c (c + e) (e / 2) (c + d - t)) x).
    { refine (continuity_pt_comp (fun t => c + d - t) _ x _ (continuity_pt_tent _ _ _ _)).
      exact (continuity_pt_minus _ _ x (continuity_pt_const _ x) (continuity_pt_id x)). }
    exact (continuity_pt_minus _ _ x
             (continuity_pt_mult _ _ x (continuity_pt_tent _ _ _ x) crr)
             (continuity_pt_mult _ _ x (cr x) ct)).
  Qed.

  Lemma plateau_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h : (x ≤ c) + (d ≤ x)) : var_plateau c d e x = 0.
  Proof.
    unfold var_plateau. destruct h as [xc | dx].
    - rewrite (rise_left c e pe x xc). cring_paths.
    - assert (r : c + d - x ≤ c) by linarith. rewrite (rise_left c e pe _ r). cring_paths.
  Qed.

  Lemma plateau_deriv_out `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h : (x ≤ c) + (d ≤ x)) : var_plateau_deriv c d e x = 0.
  Proof.
    unfold var_plateau_deriv. destruct h as [xc | dx].
    - assert (r : c + e ≤ c + d - x) by linarith.
      rewrite (tent_left c e pe x xc), (tent_right c e pe _ r). cring_paths.
    - assert (l : c + e ≤ x) by linarith. assert (r : c + d - x ≤ c) by linarith.
      rewrite (tent_right c e pe x l), (tent_left c e pe _ r). cring_paths.
  Qed.

  Lemma plateau_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : Rabs (var_plateau c d e x) ≤ m * m.
  Proof.
    unfold var_plateau.
    pose proof (rise_nonneg c e pe x) as r1. pose proof (rise_nonneg c e pe (c + d - x)) as r2.
    rewrite (Rabs_pos_eq _ (Rmult_le_pos _ _ r1 r2)).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ r2 (rise_le c e pe x)) _).
    exact (Rmult_le_compat_l _ _ _ (rise_nonneg c e pe _) (rise_le c e pe _)).
  Qed.

  Lemma plateau_rising `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) (h1 : c ≤ x) (h2 : x ≤ c + e)
    : var_plateau c d e x = rise c e x * m.
  Proof.
    unfold var_plateau. assert (r : c + e ≤ c + d - x) by linarith.
    rewrite (rise_right c e pe _ r). reflexivity.
  Qed.

  Theorem isvariation_plateau `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ac : a ≤ c) (db : d ≤ b)
    : IsVariation a b (var_plateau c d e) (var_plateau_deriv c d e).
  Proof.
    exact ((derivable_plateau, fun x _ _ => continuity_plateau_deriv x),
           (plateau_out a (inl ac), plateau_out b (inr db))).
  Qed.

  (** On [[c, c + ε]], [∫ η'² ≥ m⁴ / ε]. *)
  Lemma plateau_deriv_sq `{lem : ExcludedMiddle} `{ua : Univalence}
    (pr : Riemann_integrable (fun x => var_plateau_deriv c d e x * var_plateau_deriv c d e x) c (c + e))
    : m * m * (m * m) / e ≤ RiemannInt _ c (c + e) pr.
  Proof.
    assert (ce : c ≤ c + e) by linarith.
    set (k := m * m / e).
    pose (F := fun x => 2 * k * var_plateau c d e x - k * k * x).
    pose (f := fun x => 2 * k * var_plateau_deriv c d e x - k * k).
    assert (hF : forall x, c ≤ x -> x ≤ c + e -> derivable_pt_lim F x (f x)).
    { intros x _ _.
      refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_minus _ _ x _ _
                   (derivable_pt_lim_scal (2 * k) _ x _ (derivable_plateau x))
                   (derivable_pt_lim_scal (k * k) _ x _ (derivable_pt_lim_id x)))).
      unfold f. cring_paths. }
    pose (pf := continuity_implies_RiemannInt f c (c + e) ce
                  (fun x _ _ => continuity_pt_minus _ _ x
                                  (continuity_pt_scal _ _ x (continuity_plateau_deriv x))
                                  (continuity_pt_const _ x))).
    pose proof (FTC_Riemann F f c (c + e) pf hF) as I.
    unfold F in I.
    rewrite (plateau_rising (c + e) ce (Rle_refl _)), (plateau_rising c (Rle_refl c) ce) in I.
    rewrite (rise_at_start c e) in I.
    assert (L : RiemannInt f c (c + e) pf ≤ RiemannInt _ c (c + e) pr).
    { refine (RiemannInt_le _ _ c (c + e) pf pr (fun x _ _ => _)).
      unfold f. pose proof (Rle_0_sqr (var_plateau_deriv c d e x - k)) as S.
      assert (E : (var_plateau_deriv c d e x - k) * (var_plateau_deriv c d e x - k)
                  = var_plateau_deriv c d e x * var_plateau_deriv c d e x
                    - (2 * k * var_plateau_deriv c d e x - k * k)) by cring_paths.
      rewrite E in S. linarith. }
    assert (V : 2 * k * (m * m) - k * k * (c + e) - (2 * k * (0 * m) - k * k * c)
                = m * m * (m * m) / e)
      by (unfold k; cfield_paths; repeat split; positivity).
    rewrite I, V in L. exact L.
  Qed.

End Plateau.
