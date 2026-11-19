(** The Poincaré lemma on a star-shaped open set. For an open
    [U ⊆ R]ⁿ star-shaped about [x₀] and a [(k+1)]-form [w] of class
    [C¹] on [U], Differential/HomotopyOp's operator [K] satisfies the
    homotopy formula

      [d (K w) + K (d w) = w]  on [U]

    ([homotopy_formula]). So for a closed form [w] of degree [k + 1] on
    [U], [w = d η] with [η = K w] ([poincare_lemma]): [η] has partials
    at each point of [U], from which [d η] is computed, but the lemma
    does not state that [η] is a form or of class [C¹], so it does not
    give Differential/ClosedForms' [IsExactOn]. Sjamaar's exactness asks
    a smooth primitive; Differential/DeRhamStar gives it for smooth
    [w].

    The proof: at [x] and [v], with [γ t = x₀ + t (x - x₀)] and
    [h = x - x₀], both sides are integrals over [[0, 1]]. The partials
    of [K w] (Differential/HomotopyOpForm) and the expansion of [d] in
    the standard basis (Differential/ExtDerivExpand) make the integrand
    of [d (K w) + K (d w)] at [t] equal to

      [(k + 1) tᵏ w (γ t) v + tᵏ⁺¹ Σⱼ hⱼ ∂ⱼ w (γ t) v],

    the terms with [h] in a slot of [∂ⱼ w] cancelling
    ([ext_deriv_prepend]) and the terms [w (γ t) (vᵢ, v without i)]
    adding to [(k + 1) w (γ t) v] ([prepend_basis_sum], from
    Differential/PrependAlternating). That is the derivative of
    [t ↦ tᵏ⁺¹ w (γ t) v] ([radial_power_deriv]), and the fundamental
    theorem of calculus gives [w x v].

    Original, following Sjamaar, *Manifolds and Differential Forms*,
    revised edition (2017): Lemma 10.7 (p. 128) and Theorem 10.8
    (p. 129), the homotopy formula, and Theorem 10.17 (p. 131), the
    Poincaré lemma, specialised to the radial contraction of a
    star-shaped set (Exercise 10.3, p. 136), for [w] of class [C¹]
    where Sjamaar's forms are smooth, and with the weaker conclusion
    above; the computation in coordinates is worked out here.

    Contents:
    1. [d] at a prepended vector
    2. The derivative along the ray
    3. The homotopy formula
    4. The Poincaré lemma

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives ChainRule Integral IntegralLinear IntegralRel FTC
  RadialIntegral OpenVec OpenSubsets PartialIncrement LineDerivative.
From Quince.Tensor Require Import Multilinear Alternating WedgeOne.
From Quince.Differential Require Import Forms FormPartials FormSums ExtDeriv ExtDerivExpand
  VecPrepend PrependAlternating HomotopyOp HomotopyOpForm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. [d] at a prepended vector *)

Section Prepend.

  (** [d D y (a, v) = Σⱼ aⱼ D j y v - Σᵢ (-1)ⁱ Σⱼ vᵢⱼ D j y (a, v without i)]. *)
  Lemma ext_deriv_prepend `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} {k : nat} (U : fvec (R := R) n -> HProp) (D : Fin n -> form n k.+1)
    (hD : forall j, IsFormOn U (D j)) (y : fvec (R := R) n) (uy : U y) (a : fvec (R := R) n)
    (v : Fin k.+1 -> fvec (R := R) n)
    : ext_deriv D y (fprepend a v)
      = sum_fin n (fun j => a j * D j y v)
        - sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i)
            * sum_fin n (fun j => v i j * D j y (fprepend a (fun q => v (fskip k i q))))).
  Proof.
    rewrite (ext_deriv_expand U D hD y uy), sum_fin_first, fprepend_zero, path_nat_fin_zero.
    assert (e0 : (fun l => fprepend a v (fskip k.+1 fin_zero l)) = v)
      by (apply path_forall; intro l; apply fprepend_skip).
    rewrite e0.
    (** The place after [i] carries [vᵢ], with the opposite sign. *)
    assert (e1 : forall i, pow (-1) (fin_to_nat (fskip k.+1 fin_zero i))
                   * sum_fin n (fun j => fprepend a v (fskip k.+1 fin_zero i) j
                       * D j y (fun l => fprepend a v (fskip k.+1 (fskip k.+1 fin_zero i) l)))
                 = - (pow (-1) (fin_to_nat i)
                      * sum_fin n (fun j => v i j * D j y (fprepend a (fun q => v (fskip k i q)))))).
    { intro i. rewrite fin_to_nat_fskip_zero, fprepend_skip.
      assert (e : (fun l => fprepend a v (fskip k.+1 (fskip k.+1 fin_zero i) l))
                  = fprepend a (fun q => v (fskip k i q)))
        by (apply path_forall; intro l; apply fprepend_skip_skip).
      rewrite e, pow_S. cring_paths. }
    rewrite (sum_fin_ext _ _ _ e1), sum_fin_neg. change (pow (-1) 0) with (1 : R). cring_paths.
  Qed.

  (** [Σᵢ (-1)ⁱ Σⱼ vᵢⱼ b (eⱼ, v without i) = (k + 1) b v]. *)
  Lemma prepend_basis_sum `{ua : Univalence}
      `{H : Funext} {n : nat} {k : nat} (b : (Fin k.+1 -> fvec (R := R) n) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) b} `{!IsAlternating b}
    (v : Fin k.+1 -> fvec (R := R) n)
    : sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i)
        * sum_fin n (fun j => v i j * b (fprepend (fbasis n j) (fun q => v (fskip k i q)))))
      = INR k.+1 * b v.
  Proof.
    rewrite <- (alternating_prepend_sum b v).
    apply sum_fin_ext; intro i. rewrite (multilinear_fprepend b (v i)). reflexivity.
  Qed.

End Prepend.

Section Homotopy.

  (** * 2. The derivative along the ray *)

  Lemma radial_power_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (x : fvec (R := R) n) (ux : U x) (v : Fin k.+1 -> fvec (R := R) n)
    (t : R) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    : derivable_pt_lim (fun s => pow s k.+1 * w (radial_point x0 x s) v) t
        (INR k.+1 * pow t k * w (radial_point x0 x t) v
         + pow t k.+1 * sum_fin n (fun j => (x - x0) j * P [j] (radial_point x0 x t) v)).
  Proof.
    pose proof (snd sU x ux t h0 h1) as ut.
    assert (hD : forall y, U y -> forall i, rpartial (fun z => w z v) y i (P [i] y v)).
    { intros y uy i.
      exact (rpartial_eq_on U oU (fun z => P nil z v) _ y uy i _
               (fun z uz => fst (fst (hP v)) z uz) (snd (fst (hP v)) nil _ y uy i)). }
    pose proof (grad_of_partials_on U oU (fun z => w z v) (fun y i => P [i] y v) hD
                  (fun y uy => snd (hP v) nil _ y uy) _ ut) as g.
    pose proof (line_deriv (fun z => w z v) x0 (x - x0) _ t g) as d.
    pose proof (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_pow t k) d) as e.
    refine (transport (derivable_pt_lim _ t) _ e).
    unfold dot. cbn beta. change (line_point x0 (x - x0) t) with (radial_point x0 x t).
    apply ap. apply ap. apply sum_fin_ext; intro j. cring_paths.
  Qed.

  (** * 3. The homotopy formula *)

  (** [d (K w) + K (d w) = w] on [U], for any [Q] giving [K w]'s partials. *)
  Theorem homotopy_formula `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1) (hw : IsFormOn U w)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (Kw : form n k) (hK : IsHomotopyOp U x0 w Kw)
    (Q : Fin n -> form n k)
    (hQ : forall x, U x -> forall v j, rpartial (fun y => Kw y v) x j (Q j x v))
    (Kdw : form n k.+1) (hKd : IsHomotopyOp U x0 (ext_deriv (fun j => P [j])) Kdw)
    : forall x, U x -> forall v, ext_deriv Q x v + Kdw x v = w x v.
  Proof.
    intros x ux v.
    assert (h01 : (0 : R) ≤ 1) by linarith.
    pose proof (homotopy_op_partials_value U oU x0 sU w hw P hP Kw hK Q hQ) as hQv.
    rewrite (ext_deriv_expand U Q (homotopy_op_partials_isform U oU x0 sU w hw P hP Q hQv) x ux v).
    (** [d (K w) x v] is the integral of [A], [K (d w) x v] that of [B]. *)
    pose proof (fun i => homotopy_op_partial_integrable U oU x0 sU w P hP x ux
                           (fun q => v (fskip k i q))) as pI.
    pose proof (fun i => is_integral_sum_fin n
       (fun j t => v i j * homotopy_op_partial_integrand x0 w P j x (fun q => v (fskip k i q)) t) 0 1
       (fun j => v i j * Q j x (fun q => v (fskip k i q))) h01
       (fun j => Riemann_integrable_scal _ _ 0 1 (pI i j))
       (fun j => is_integral_scal _ _ 0 1 _ (pI i j) (hQv x ux _ j))) as inner.
    destruct (is_integral_sum_fin k.+1
       (fun i t => pow (-1) (fin_to_nat i) * sum_fin n (fun j => v i j
          * homotopy_op_partial_integrand x0 w P j x (fun q => v (fskip k i q)) t)) 0 1
       (fun i => pow (-1) (fin_to_nat i) * sum_fin n (fun j => v i j * Q j x (fun q => v (fskip k i q))))
       h01 (fun i => Riemann_integrable_scal _ _ 0 1 (fst (inner i)))
       (fun i => is_integral_scal _ _ 0 1 _ (fst (inner i)) (snd (inner i)))) as [pA hA].
    pose proof (radial_integrable U x0 sU
       (fun z => ext_deriv (fun j => P [j]) z (fprepend (x - x0) v)) k.+1
       (fun y uy => continuous_at_vec_ext_deriv (m := 1) (fun _ j => P [j]) y (fprepend (x - x0) v)
                      (fun j u => continuous_at_form_partial_on U w P hP j u y uy)) x ux) as pB.
    pose proof (is_integral_plus _ _ 0 1 _ _ pA pB hA (hKd x ux v)) as hS.
    pose proof (Riemann_integrable_plus _ _ 0 1 pA pB) as pS.
    (** [A + B] is the derivative of [t ↦ tᵏ⁺¹ w (γ t) v]. *)
    refine (is_integral_unique _ 0 1 _ _ pS hS _).
    refine (transport (is_integral _ 0 1) _ (RiemannInt_is_integral _ 0 1 pS)).
    rewrite (FTC_Riemann (fun s => pow s k.+1 * w (radial_point x0 x s) v) _ 0 1 pS).
    1: { assert (e1 : radial_point x0 x 1 = x)
           by (apply path_forall; intro i; change (x0 i + 1 * (x i + - x0 i) = x i); cring_paths).
         rewrite e1, pow_1_l, pow_S. cring_paths. }
    clear hS pS hA pA pB inner pI hK hKd.
    intros t h0 h1.
    refine (transport (derivable_pt_lim _ t) _ (radial_power_deriv U oU x0 sU w P hP x ux v t h0 h1)).
    pose proof (snd sU x ux t h0 h1) as ut.
    set (y := radial_point x0 x t) in *.
    rewrite (ext_deriv_prepend U (fun j => P [j]) (fun j => isformon_partials U oU 1 w P hw hP [j] _)
               y ut).
    destruct (hw y ut) as [mw aw].
    set (X := sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i)
                * sum_fin n (fun j => v i j * P [j] y (fprepend (x - x0) (fun q => v (fskip k i q)))))).
    set (W := sum_fin k.+1 (fun i => pow (-1) (fin_to_nat i)
                * sum_fin n (fun j => v i j * w y (fprepend (fbasis n j) (fun q => v (fskip k i q)))))).
    (** [A t = tᵏ⁺¹ X + tᵏ W]; [X] cancels against [B], and [W = (k + 1) w y v]. *)
    assert (eA : sum_fin k.+1 (fun l => pow (-1) (fin_to_nat l) * sum_fin n (fun j => v l j
                   * homotopy_op_partial_integrand x0 w P j x (fun q => v (fskip k l q)) t))
                 = pow t k.+1 * X + pow t k * W).
    { unfold X, W. rewrite !sum_fin_mult_l, <- sum_fin_plus. apply sum_fin_ext; intro l.
      unfold homotopy_op_partial_integrand.
      transitivity (pow (-1) (fin_to_nat l)
        * (pow t k.+1 * sum_fin n (fun j => v l j * P [j] y (fprepend (x - x0) (fun q => v (fskip k l q))))
           + pow t k * sum_fin n (fun j => v l j * w y (fprepend (fbasis n j) (fun q => v (fskip k l q))))));
        [| cring_paths].
      apply ap. rewrite !sum_fin_mult_l, <- sum_fin_plus. apply sum_fin_ext; intro j.
      rewrite pow_S. change (radial_point x0 x t) with y. cring_paths. }
    rewrite eA. unfold W. rewrite (prepend_basis_sum (w y) v). cring_paths.
  Qed.

  (** * 4. The Poincaré lemma *)

  (** For a closed [(k+1)]-form on [U], [w = d η] with [η = K w], [d η]
      computed from [η]'s partials [Q]; [η] is not stated to be a form
      or of class [C¹]. *)
  Theorem poincare_lemma `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1) (hw : IsFormOn U w)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
    (closed : forall x, U x -> ext_deriv (fun j => P [j]) x = fun _ => 0)
    : {eta : form n k & {Q : Fin n -> form n k
        & prod (forall x, U x -> forall v j, rpartial (fun y => eta y v) x j (Q j x v))
               (forall x, U x -> ext_deriv Q x = w x)}}.
  Proof.
    destruct (homotopy_op_exists U oU x0 sU w P hP) as [Kw hK].
    destruct (homotopy_op_partials_exist U oU x0 sU w P hP) as [Q hQ].
    pose proof (fun x ux v j => homotopy_op_partials U oU x0 sU w P hP hw Kw hK x ux v j _
                                  (hQ x ux v j)) as dK.
    refine (Kw; (Q; (dK, _))).
    (** [K (d w) = 0]: its integrand vanishes on [[0, 1]]. *)
    assert (hKd : IsHomotopyOp U x0 (ext_deriv (fun j => P [j])) (fun _ _ => 0)).
    { intros x ux v. assert (h01 : (0 : R) ≤ 1) by linarith.
      pose proof (radial_integrable U x0 sU
         (fun z => ext_deriv (fun j => P [j]) z (fprepend (x - x0) v)) k.+1
         (fun y uy => continuous_at_vec_ext_deriv (m := 1) (fun _ j => P [j]) y (fprepend (x - x0) v)
                        (fun j u => continuous_at_form_partial_on U w P hP j u y uy)) x ux) as pB.
      refine (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_const 0 0 1 h01) pB _
                is_integral_zero).
      intros t h0 h1. cbn beta. rewrite (closed _ (snd sU x ux t h0 h1)). cring_paths. }
    intros x ux. apply path_forall; intro v.
    pose proof (homotopy_formula U oU x0 sU w hw P hP Kw hK Q dK (fun _ _ => 0) hKd x ux v) as e.
    rewrite <- e. cring_paths.
  Qed.

End Homotopy.
