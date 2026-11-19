(** Laurent series: a map holomorphic on an annulus around [c] is the sum of a
    power series in [z - c] and a power series in [1 / (z - c)], whose
    coefficients are integrals around any circle in the annulus ([laurent]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 8.3.5 (pp. 129-131),
    read in the authors' PDF on the rendered pages. Beck starts from Cauchy's
    integral formula on a path around the annulus and moves the coefficient
    integrals by the homotopy form of Cauchy's theorem. Here both of those are
    replaced by Complex/CCircleRadius, applied to the slope
    [(f w - f z) / (w - z)]. That the slope has a derivative at [z] comes without
    a series: it has a primitive on a disc by Goursat with an exceptional point,
    and a derivative is holomorphic. The series [b] is indexed from [0], so
    [b k] is Beck's [c_{-k-1}].

    Contents:
    1. The slope on the annulus
    2. Powers of [w - c]
    3. The two circles
    4. The Laurent series

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field Power CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexSeries ComplexPowerSeries.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPathIntegral
  CCircle CWinding CDiscPrimitive CIntegralFormula CCoefficient CAnalytic CAnalyticDeriv CAnnulus
  CCircleRadius CSeriesOutside.
Local Open Scope hierarchy_scope.

(** The derivative of [w ↦ (w - c)ᵏ]. *)
Definition npow_sub_deriv (c : C) (k : nat) (w : C) : C
  := match k with
     | O => 0
     | S j => C_of_R (INR (S j)) * npow (w - c) j * 1
     end.

Example npow_sub_deriv_0 (c w : C) : npow_sub_deriv c 0 w = 0 := idpath.

Example npow_sub_deriv_1 (c w : C) : npow_sub_deriv c 1 w = C_of_R (INR 1) * 1 * 1 := idpath.

Lemma C_derivable_sub `{lem : ExcludedMiddle} `{ua : Univalence}
  (c w : C) : C_derivable_pt_lim (fun u => u - c) w 1.
Proof.
  refine (transport (C_derivable_pt_lim _ w) _
            (C_derivable_pt_lim_minus _ _ w _ _ (C_derivable_pt_lim_id w)
               (C_derivable_pt_lim_const c w))).
  cring_paths.
Qed.

Lemma C_derivable_npow_sub `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (k : nat) (w : C)
  : C_derivable_pt_lim (fun u => npow (u - c) k) w (npow_sub_deriv c k w).
Proof.
  destruct k as [| j].
  - exact (C_derivable_pt_lim_const 1 w).
  - exact (C_derivable_pt_lim_comp _ _ w _ _ (C_derivable_sub c w)
             (C_derivable_pt_lim_npow j (w - c))).
Qed.

Section Laurent.

  (** * 1. The slope on a set holding a disc about its point *)

  Lemma C_slope_derivable_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (z : C) (rho : R) (prho : 0 < rho)
    (hf : holomorphic_on (Cdisc z rho) f f')
    : {l : C & C_derivable_pt_lim (C_slope f z (f' z)) z l}.
  Proof.
    assert (e : z - z = 0) by cring_paths.
    assert (dz : Cmod (z - z) < rho) by (rewrite e, Cmod_0; exact prho).
    destruct (disc_primitive (C_slope f z (f' z)) (C_slope' f f' z) z z rho
                (fun w dw n => C_slope_derivable f z _ w _ n (hf w dw))
                (C_slope_continuous _ _ _ (hf z dz))) as [F hF].
    exact (holomorphic_deriv_at F _ z rho hF z dz).
  Qed.

  (** The slope from [z] is holomorphic on any set on which [f] is, given a disc about
      [z] inside the set: a disc, an annulus, any open set. *)
  Lemma C_slope_holomorphic `{lem : ExcludedMiddle} `{ua : Univalence}
    (U : C -> Type) (f f' : C -> C) (z : C) (rho : R) (prho : 0 < rho)
    (hb : forall w, Cdisc z rho w -> U w) (hf : holomorphic_on U f f')
    : {h' : C -> C & holomorphic_on U (C_slope f z (f' z)) h'}.
  Proof.
    destruct (C_slope_derivable_at f f' z rho prho (fun w hw => hf w (hb w hw))) as [l hl].
    exists (fun w => match C_decpaths w z with
                     | inl _ => l
                     | inr _ => C_slope' f f' z w
                     end).
    intros w hw. cbn beta.
    destruct (C_decpaths w z) as [p | n].
    - rewrite p. exact hl.
    - exact (C_slope_derivable f z _ w _ n (hf w hw)).
  Qed.

  (** * 2. Powers of [w - c] *)

  Lemma Cannulus_sub_neq `{lem : ExcludedMiddle} `{ua : Univalence}
    (c w : C) (R1 R2 : R) (h0 : 0 ≤ R1) (hw : Cannulus c R1 R2 w)
    : w - c <> 0.
  Proof.
    intro e. pose proof (fst hw) as l. rewrite e, Cmod_0 in l. linarith.
  Qed.

  Lemma Cannulus_div_npow `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R1 R2 : R) (h0 : 0 ≤ R1) (k : nat)
    (hf : holomorphic_on (Cannulus c R1 R2) f f')
    : holomorphic_on (Cannulus c R1 R2) (fun w => f w / npow (w - c) k)
        (fun w => (f' w * npow (w - c) k - f w * npow_sub_deriv c k w)
                  / (npow (w - c) k * npow (w - c) k)).
  Proof.
    intros w hw.
    exact (C_derivable_pt_lim_div _ _ w _ _ (Cnpow_neq_0 _ (Cannulus_sub_neq c w R1 R2 h0 hw) k)
             (hf w hw) (C_derivable_npow_sub c k w)).
  Qed.

  Lemma Cannulus_mult_npow `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R1 R2 : R) (k : nat)
    (hf : holomorphic_on (Cannulus c R1 R2) f f')
    : holomorphic_on (Cannulus c R1 R2) (fun w => f w * npow (w - c) k)
        (fun w => f' w * npow (w - c) k + f w * npow_sub_deriv c k w).
  Proof.
    intros w hw.
    exact (C_derivable_pt_lim_mult _ _ w _ _ (hf w hw) (C_derivable_npow_sub c k w)).
  Qed.

  (** * 3. The two circles *)

  (** With [z] outside the circle, [1 / (w - z)] integrates to zero. *)
  Lemma Ccircle_inv_outside `{lem : ExcludedMiddle} `{ua : Univalence}
    (c z : C) (r : R) (hr : 0 ≤ r) (hz : r < Cmod (z - c))
    : has_path_integral (fun w => / (w - z)) (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0.
  Proof.
    assert (nw : forall w, Cdisc c (Cmod (z - c)) w -> w - z <> 0).
    { intros w dw e.
      assert (p : w = z).
      { transitivity ((w - z) + z); [cring_paths | rewrite e; cring_paths]. }
      unfold Cdisc in dw. rewrite p in dw. exact (Rlt_irrefl _ dw). }
    assert (dc : Cdisc c (Cmod (z - c)) c).
    { unfold Cdisc. assert (e : c - c = 0) by cring_paths.
      rewrite e, Cmod_0. linarith. }
    exact (cauchy_disc (fun w => / (w - z)) (fun w => - (1 / ((w - z) * (w - z)))) c c
             (Cmod (z - c))
             (fun w dw _ => C_derivable_pt_lim_inv _ w 1 (nw w dw) (C_derivable_sub z w))
             (C_derivable_continuous _ _ _
                (C_derivable_pt_lim_inv _ c 1 (nw c dc) (C_derivable_sub z c)))
             (Ccircle c r) (Ccircle' r) 0 (2 * pi) nil
             (Ccircle_piecewise c r) (Ccircle_closed c r)
             (fun t _ _ => transport (fun d => d < Cmod (z - c)) (Ccircle_dist c r t hr)^ hz)).
  Qed.

  (** Off [z], the integrand [f w / (w - z)] is the slope plus [f z / (w - z)]. *)
  Lemma slope_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (z m w : C) (n : w <> z)
    : C_slope f z m w + f z * / (w - z) = f w / (w - z).
  Proof.
    rewrite (C_slope_off _ _ _ _ n). cring_paths.
  Qed.

  (** * 4. The Laurent series *)

  Theorem laurent `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R1 R2 r : R) (h0 : 0 ≤ R1) (h1 : R1 < r) (h2 : r < R2)
    (hf : holomorphic_on (Cannulus c R1 R2) f f') (a b : nat -> C)
    (ha : forall k, has_path_integral (fun w => f w / npow (w - c) (S k)) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a k))
    (hb : forall k, has_path_integral (fun w => f w * npow (w - c) k) (Ccircle c r)
            (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * b k))
    (z : C) (hz : Cannulus c R1 R2 z)
    : {s1 : C & {s2 : C & (C_infinite_sum (C_ps_term a (z - c)) s1
        * C_infinite_sum (C_ps_term b (/ (z - c))) s2
        * (/ (z - c) * s2 + s1 = f z)%hierarchy)%type}}.
  Proof.
    destruct hz as [z1 z2].
    set (r1 := (R1 + Cmod (z - c)) / 2). set (r2 := (Cmod (z - c) + R2) / 2).
    assert (a1 : R1 < r1) by (unfold r1; linarith).
    assert (a2 : r1 < Cmod (z - c)) by (unfold r1; linarith).
    assert (a3 : Cmod (z - c) < r2) by (unfold r2; linarith).
    assert (a4 : r2 < R2) by (unfold r2; linarith).
    assert (p1 : 0 < r1) by linarith.
    assert (p2 : 0 < r2) by linarith.
    pose proof (Rlt_le_incl _ _ p1) as q1.
    pose proof (Rlt_le_incl _ _ p2) as q2.
    assert (a1' : r1 < R2) by linarith.
    assert (a4' : R1 < r2) by linarith.
    (** The coefficients, moved to the two circles. *)
    pose proof (fun k => Ccircle_integral_radius _ _ c R1 R2 r r2 h0 h1 h2 a4' a4
                           (Cannulus_div_npow f f' c R1 R2 h0 (S k) hf) _ (ha k)) as ha2.
    pose proof (fun k => Ccircle_integral_radius _ _ c R1 R2 r r1 h0 h1 h2 a1 a1'
                           (Cannulus_mult_npow f f' c R1 R2 k hf) _ (hb k)) as hb1.
    assert (hcf : forall s t, R1 < s -> s < R2 -> 0 ≤ s -> C_continuous_at f (Ccircle c s t)).
    { intros s t s1 s2 s0.
      exact (C_derivable_continuous _ _ _ (hf _ (Cannulus_circle c R1 R2 s t s0 s1 s2))). }
    (** The slope has one integral [J] on both circles. *)
    destruct (Cannulus_ball c z R1 R2 (z1, z2)) as [rho [prho hball]].
    destruct (C_slope_holomorphic _ f f' z rho prho hball hf) as [h' hh].
    destruct (path_integral_exists (C_slope f z (f' z)) _ _ 0 (2 * pi) nil
                (Ccircle_piecewise c r1)
                (fun t _ _ => C_derivable_continuous _ _ _
                                (hh _ (Cannulus_circle c R1 R2 r1 t q1 a1 a1')))) as [J hJ1].
    pose proof (Ccircle_integral_radius _ _ c R1 R2 r1 r2 h0 a1 a1' a4' a4 hh _ hJ1) as hJ2.
    pose proof two_pi_i_neq_0 as n2.
    pose proof (decfield_mult_inv _ n2) as e2.
    set (P := C_of_R (2 * pi) * Ci) in *.
    (** On the outer circle, [J + f z · 2πi]; on the inner, [J]. *)
    assert (A2 : has_path_integral (fun w => f w / (w - z)) (Ccircle c r2) (Ccircle' r2) 0 (2 * pi)
                   (P * (/ P * J + f z))).
    { pose proof (path_integral_linear _ _ (f z) _ _ _ _ _ _ hJ2 (winding_circle c z r2 a3)) as L.
      assert (e : J + f z * P = P * (/ P * J + f z)).
      { transitivity ((P * / P) * J + f z * P); [rewrite e2; cring_paths | cring_paths]. }
      unfold P in e. rewrite e in L.
      refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
      assert (n : Ccircle c r2 t <> z).
      { intro p. apply (Ccircle_sub_neq c z r2 t a3). rewrite p. cring_paths. }
      exact (ap (fun x => x * Ccircle' r2 t) (slope_integrand f z _ _ n)). }
    assert (A1 : has_path_integral (fun w => f w / (w - z)) (Ccircle c r1) (Ccircle' r1) 0 (2 * pi)
                   (P * (/ P * J))).
    { pose proof (path_integral_linear _ _ (f z) _ _ _ _ _ _ hJ1
                    (Ccircle_inv_outside c z r1 q1 a2)) as L.
      assert (e : J + f z * 0 = P * (/ P * J)).
      { transitivity ((P * / P) * J); [rewrite e2; cring_paths | cring_paths]. }
      rewrite e in L.
      refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
      assert (n : Ccircle c r1 t - z <> 0) by exact (Ccircle_outside_neq c z r1 t q1 a2).
      assert (n' : Ccircle c r1 t <> z).
      { intro p. apply n. rewrite p. cring_paths. }
      exact (ap (fun x => x * Ccircle' r1 t) (slope_integrand f z _ _ n')). }
    pose proof (Cmod_outside_neq c z r1 q1 a2) as nv.
    assert (ev : / (z - c) * (z - c) = 1).
    { pose proof (Cdiv_mult_cancel 1 _ nv) as B. refine (_ @ B). cring_paths. }
    refine (_; (_; (Ccircle_series_inside f c r2 p2 (fun t _ _ => hcf r2 t a4' a4 q2) a ha2 z a3 _ A2,
                    Ccircle_series_outside f c r1 p1 (fun t _ _ => hcf r1 t a1 a1' q1) b hb1 z a2 _ A1,
                    _))).
    set (Y := / P * J).
    transitivity (- ((/ (z - c) * (z - c)) * Y) + (Y + f z)); [cring_paths |].
    rewrite ev. cring_paths.
  Qed.

End Laurent.
