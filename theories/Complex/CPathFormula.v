(** The general Cauchy integral formula along a closed path. Let [γ] be a closed piecewise
    C¹ path in [U] on which every function holomorphic on [U] integrates to [0], [z₀] a
    point off [γ] with a disc about it in [U], and [W = ∫_γ dz / (z - z₀)]. Then for [f]
    holomorphic on [U], [∫_γ f(z) / (z - z₀) dz = W f(z₀)] ([cauchy_formula_winding]),
    and [∫_γ f(z) / (z - z₀)ᵏ⁺¹ dz = W aₖ], where [2πi aₖ] is the same integral round a
    small circle about [z₀] ([coefficient_winding]). The hypothesis on [U] holds on a disc
    ([coefficient_winding_disc]) and on an open star-shaped set
    ([coefficient_winding_star]).

    The slope [f₁] of [f] at [z₀] is holomorphic on [U], and off [z₀]
    [f(z) / (z - z₀)ᵏ⁺² = f₁(z) / (z - z₀)ᵏ⁺¹ + f(z₀) / (z - z₀)ᵏ⁺²], whose last term has a
    primitive off [z₀]. So the formula for [k + 1] and [f] follows from the one for [k] and
    [f₁], along the path and round the circle alike: a partial Taylor expansion, one term
    at a time.

    Written here, following T. Tao, Math 246A Notes 3, "Cauchy's theorem and its
    consequences" (2016, the web page, read 2026-11-20): Definition 40, (6), the winding
    number [W_γ(z₀) = (1/2πi) ∫_γ dz / (z - z₀)]; Theorem 41, the general Cauchy integral
    formula; Exercise 42, its higher order form, with the exercise's first hint. Tao takes
    [U] simply connected and any closed curve, and states Exercise 42 with [f⁽ⁿ⁾(z₀) / n!];
    here [γ] is piecewise C¹, [U] is replaced by the hypothesis that every holomorphic
    function integrates to [0] along [γ], [z₀] has a disc about it in [U], [W] is
    the integral itself, not divided by [2πi], and the coefficient [aₖ] stands for
    [f⁽ᵏ⁾(z₀) / k!].

    Contents:
    1. Negative powers, and the slope step
    2. The formula along a closed path
    3. On a disc and on a star-shaped open set

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations DecField Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Analysis Require Import Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPath
  CPathIntegral CPathPrimitive CCircle CWinding CCoefficient CIntegralFormula CDiscPrimitive
  CPrincipalPart CLaurent CStarTube CStarPrimitive.
Local Open Scope hierarchy_scope.

(** * 1. Negative powers, and the slope step *)

(** If [F - v = s w] and [w ≠ 0], then [F / wᵏ⁺² = s / wᵏ⁺¹ + v / wᵏ⁺²]. *)
Lemma slope_split `{lem : ExcludedMiddle} `{ua : Univalence} (F s v w : C) (k : nat)
  (hw : w <> 0) (e : F - v = s * w)
  : F / npow w (S (S k)) = s / npow w (S k) + v / npow w (S (S k)).
Proof.
  assert (eF : F = s * w + v).
  { refine ((_ : F = (F - v) + v) @ ap (fun x => x + v) e). cring_paths. }
  rewrite eF. change (npow w (S (S k))) with (w * npow w (S k)).
  cfield_paths. exact (hw, npow_nonzero _ hw (S k)).
Qed.

Lemma slope_split_0 `{lem : ExcludedMiddle} `{ua : Univalence} (F s v w : C)
  (hw : w <> 0) (e : F - v = s * w)
  : F / w = s + v / w.
Proof.
  assert (eF : F = s * w + v).
  { refine ((_ : F = (F - v) + v) @ ap (fun x => x + v) e). cring_paths. }
  rewrite eF. cfield_paths. exact hw.
Qed.

(** [1 / (z - z₀)ᵏ⁺²] has a primitive off [z₀], so it integrates to [0] along a closed path
    off [z₀]. *)
Lemma closed_path_inv_npow `{lem : ExcludedMiddle} `{ua : Univalence}
  (g g' : R -> C) (a b : R) (ts : list R)
  (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a) (z0 : C)
  (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0) (k : nat)
  : has_path_integral (fun z => / npow (z - z0) (S (S k))) g g' a b 0.
Proof.
  exact (path_integral_primitive_closed _ _ g g' a b ts hg hcl
           (fun t t0 t1 => Cinv_npow_primitive z0 _ k (hoff t t0 t1))
           (fun t t0 t1 => C_derivable_continuous _ _ _
                             (C_derivable_inv_npow_sub z0 _ (S (S k)) (hoff t t0 t1)))).
Qed.

(** If the slope [f₁] of [f] at [z₀] has [∫_γ f₁(z) / (z - z₀)ᵏ⁺¹ dz = I], then
    [∫_γ f(z) / (z - z₀)ᵏ⁺² dz = I]. *)
Lemma slope_coefficient_step `{lem : ExcludedMiddle} `{ua : Univalence}
  (g g' : R -> C) (a b : R) (ts : list R)
  (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a) (z0 : C)
  (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0) (f : C -> C) (m : C) (k : nat) (I : C)
  (hI : has_path_integral (fun z => C_slope f z0 m z / npow (z - z0) (S k)) g g' a b I)
  : has_path_integral (fun z => f z / npow (z - z0) (S (S k))) g g' a b I.
Proof.
  pose proof (path_integral_linear _ _ (f z0) g g' a b I 0 hI
                (closed_path_inv_npow g g' a b ts hg hcl z0 hoff k)) as H.
  assert (eI : I + f z0 * 0 = I) by cring_paths.
  rewrite eI in H.
  refine (C_has_integral_agree_open _ _ a b I (IsPiecewiseC1_le g g' ts a b hg) _ H).
  intros t t0 t1. apply (ap (fun x => x * g' t)).
  exact (slope_split _ _ _ _ k (C_sub_neq _ _ (hoff t (Rlt_le_incl _ _ t0) (Rlt_le_incl _ _ t1)))
           (C_slope_mult f z0 m (g t))).
Qed.

Lemma two_pi_i_cancel `{lem : ExcludedMiddle} `{ua : Univalence} (x y : C)
  (e : C_of_R (2 * pi) * Ci * x = C_of_R (2 * pi) * Ci * y) : x = y.
Proof.
  pose proof two_pi_i_neq_0 as n.
  set (p := C_of_R (2 * pi) * Ci) in *.
  transitivity (/ p * (p * x)); [cfield_paths; exact n |].
  rewrite e. cfield_paths. exact n.
Qed.

Lemma Cnpow_1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : C) : npow x 1 = x.
Proof. cbn. cring_paths. Qed.

Lemma Ccircle_in_disc `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (r rho t : R)
  (hr : 0 < r) (hrr : r < rho) : Cdisc c rho (Ccircle c r t).
Proof. unfold Cdisc. rewrite (Ccircle_dist c r t (Rlt_le_incl _ _ hr)). exact hrr. Qed.

(** * 2. The formula along a closed path *)

Section Winding.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : C -> Type) (g g' : R -> C) (a b : R) (ts : list R)
    (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
    (cauchy : forall h h' : C -> C, holomorphic_on U h h' -> has_path_integral h g g' a b 0)
    (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> U w)
    (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
    (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W).

  (** Tao's Theorem 41. *)
  Theorem cauchy_formula_winding (f f' : C -> C) (hf : holomorphic_on U f f')
    : has_path_integral (fun z => f z / (z - z0)) g g' a b (W * f z0).
  Proof.
    destruct (C_slope_holomorphic U f f' z0 rho prho hb hf) as [h1' hh1].
    pose proof (path_integral_linear _ _ (f z0) g g' a b 0 W (cauchy _ h1' hh1) hW) as H.
    assert (eI : 0 + f z0 * W = W * f z0) by cring_paths.
    rewrite eI in H.
    refine (C_has_integral_agree_open _ _ a b _ (IsPiecewiseC1_le g g' ts a b hg) _ H).
    intros t t0 t1. apply (ap (fun x => x * g' t)).
    exact (slope_split_0 _ _ _ _ (C_sub_neq _ _ (hoff t (Rlt_le_incl _ _ t0) (Rlt_le_incl _ _ t1)))
             (C_slope_mult f z0 (f' z0) (g t))).
  Qed.

  (** Tao's Exercise 42, with the coefficient [aₖ] of a circle about [z₀]. The statement
      quantifies over [f] after [k], since the induction uses it for the slope of [f]. *)
  Theorem coefficient_winding (k : nat)
    : forall (f f' : C -> C) (hf : holomorphic_on U f f') (r : R) (hr : 0 < r) (hrr : r < rho)
        (ak : C)
        (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
                 (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak)),
      has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).
  Proof.
    induction k as [|k IH]; intros f f' hf r hr hrr ak hak.
    - pose proof (cauchy_integral_formula_center f f' z0 rho r hr hrr
                    (fun w hw => hf w (hb w hw))) as Hc.
      assert (hak' : has_path_integral (fun z => f z / (z - z0)) (Ccircle z0 r)
                       (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak)).
      { refine (C_has_integral_ext _ _ 0 (2 * pi) _ _ hak).
        intro t. cbn beta. rewrite Cnpow_1. reflexivity. }
      pose proof (two_pi_i_cancel _ _ (C_has_integral_unique _ _ _ _ _ Hc hak')) as e.
      rewrite <- e.
      refine (C_has_integral_ext _ _ a b _ _ (cauchy_formula_winding f f' hf)).
      intro t. cbn beta. rewrite Cnpow_1. reflexivity.
    - destruct (C_slope_holomorphic U f f' z0 rho prho hb hf) as [h1' hh1].
      pose (f1 := C_slope f z0 (f' z0)).
      assert (cont : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at f1 (Ccircle z0 r t)).
      { intros t _ _. exact (C_derivable_continuous _ _ _
                               (hh1 _ (hb _ (Ccircle_in_disc z0 r rho t hr hrr)))). }
      destruct (Ccircle_coef f1 z0 r hr cont k) as [a1 H1].
      pose proof (slope_coefficient_step (Ccircle z0 r) (Ccircle' r) 0 (2 * pi) nil
                    (Ccircle_piecewise z0 r) (Ccircle_closed z0 r) z0
                    (fun t _ _ => Ccircle_center_neq z0 r t hr) f (f' z0) k _ H1) as H2.
      pose proof (two_pi_i_cancel _ _ (C_has_integral_unique _ _ _ _ _ H2 hak)) as e.
      rewrite <- e.
      exact (slope_coefficient_step g g' a b ts hg hcl z0 hoff f (f' z0) k _
               (IH f1 h1' hh1 r hr hrr a1 H1)).
  Qed.

End Winding.

(** * 3. On a disc and on a star-shaped open set *)

Corollary coefficient_winding_disc `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : C) (R0 : R) (f f' : C -> C) (hf : holomorphic_on (Cdisc c R0) f f')
  (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
  (hin : forall t, a ≤ t -> t ≤ b -> Cdisc c R0 (g t))
  (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> Cdisc c R0 w)
  (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
  (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W)
  (k : nat) (r : R) (hr : 0 < r) (hrr : r < rho) (ak : C)
  (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
           (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak))
  : has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).
Proof.
  pose proof (hin a (Rle_refl a) (IsPiecewiseC1_le g g' ts a b hg)) as ha.
  refine (coefficient_winding (Cdisc c R0) g g' a b ts hg hcl _ z0 rho prho hb hoff W hW
            k f f' hf r hr hrr ak hak).
  intros h h' hh.
  exact (cauchy_disc h h' c (g a) R0 (fun z hz _ => hh z hz)
           (C_derivable_continuous _ _ _ (hh _ ha)) g g' a b ts hg hcl hin).
Qed.

Corollary coefficient_winding_star `{lem : ExcludedMiddle} `{ua : Univalence}
  (U : C -> Type) (c : C)
  (hopen : C_open U) (hstar : C_star_shaped U c) (f f' : C -> C) (hf : holomorphic_on U f f')
  (g g' : R -> C) (a b : R) (ts : list R) (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
  (hin : forall t, a ≤ t -> t ≤ b -> U (g t))
  (z0 : C) (rho : R) (prho : 0 < rho) (hb : forall w, Cdisc z0 rho w -> U w)
  (hoff : forall t, a ≤ t -> t ≤ b -> g t <> z0)
  (W : C) (hW : has_path_integral (fun z => / (z - z0)) g g' a b W)
  (k : nat) (r : R) (hr : 0 < r) (hrr : r < rho) (ak : C)
  (hak : has_path_integral (fun z => f z / npow (z - z0) (S k)) (Ccircle z0 r)
           (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * ak))
  : has_path_integral (fun z => f z / npow (z - z0) (S k)) g g' a b (W * ak).
Proof.
  refine (coefficient_winding U g g' a b ts hg hcl _ z0 rho prho hb hoff W hW
            k f f' hf r hr hrr ak hak).
  intros h h' hh. exact (cauchy_star U h h' c hopen hstar hh g g' a b ts hg hcl hin).
Qed.
