(** Principal parts at a point [p]: a map holomorphic off [p] whose integral
    around a circle is [2πi a] with [p] inside and [0] with [p] outside
    ([IsPrincipalPart]). A pole [g / (z - p)ᵐ] with [g] holomorphic is a
    principal part plus a map holomorphic at [p] ([pole_split]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Definition 9.2.1 (p. 144), read
    in the authors' PDF on the rendered page, for the coefficient [c₋₁], which
    is [a] here. The split is by induction on [m], peeling one power at a time
    through the slope of [g], with no series, and no list of coefficients.

    Contents:
    1. Principal parts
    2. Negative powers
    3. The split of a pole

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations DecField Power.
From Quince.Reals Require Import Axioms Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CDerivative CDerivativeRational CIntegral CPathIntegral
  CPathPrimitive CCircle CWinding CIntegralFormula CAnalyticDeriv CLaurent.
Local Open Scope hierarchy_scope.

Section Principal.

  Context `{ExcludedMiddle}.

  (** * 1. Principal parts *)

  Definition IsPrincipalPart (p : C) (P : C -> C) (a : C) : Type
    := (forall z, z <> p -> {l : C & C_derivable_pt_lim P z l})
       * (forall c r, Cmod (p - c) < r
          -> has_path_integral P (Ccircle c r) (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * a))
       * (forall c r, 0 ≤ r -> r < Cmod (p - c)
          -> has_path_integral P (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0).

  Lemma Ccircle_integral_zero (c : C) (r : R)
    : has_path_integral (fun _ => 0) (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0.
  Proof.
    pose proof (C_has_integral_const 0 0 (2 * pi) two_pi_nonneg) as K.
    assert (e : (0 : C) * C_of_R (2 * pi - 0) = 0) by cring_paths.
    rewrite e in K.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) K).
    cring_paths.
  Qed.

  (** The zero map is a principal part with coefficient [0]. *)
  Example isprincipalpart_zero (p : C) : IsPrincipalPart p (fun _ => 0) 0.
  Proof.
    refine (fun z _ => (0; C_derivable_pt_lim_const 0 z), fun c r _ => _,
            fun c r _ _ => Ccircle_integral_zero c r).
    assert (e : C_of_R (2 * pi) * Ci * 0 = (0 : C)) by cring_paths.
    rewrite e. exact (Ccircle_integral_zero c r).
  Qed.

  Lemma isprincipalpart_linear (p : C) (P Q : C -> C) (a b k : C)
    (hP : IsPrincipalPart p P a) (hQ : IsPrincipalPart p Q b)
    : IsPrincipalPart p (fun z => P z + k * Q z) (a + k * b).
  Proof.
    destruct hP as [[dP iP] oP], hQ as [[dQ iQ] oQ].
    refine (fun z n => _, fun c r hc => _, fun c r h0 hc => _).
    - destruct (dP z n) as [l hl], (dQ z n) as [m hm].
      exact (_; C_derivable_pt_lim_plus _ _ z _ _ hl (C_derivable_pt_lim_scal k _ z _ hm)).
    - pose proof (path_integral_linear _ _ k _ _ _ _ _ _ (iP c r hc) (iQ c r hc)) as L.
      assert (e : C_of_R (2 * pi) * Ci * a + k * (C_of_R (2 * pi) * Ci * b)
                  = C_of_R (2 * pi) * Ci * (a + k * b)) by cring_paths.
      rewrite e in L. exact L.
    - pose proof (path_integral_linear _ _ k _ _ _ _ _ _ (oP c r h0 hc) (oQ c r h0 hc)) as L.
      assert (e : (0 : C) + k * 0 = 0) by cring_paths.
      rewrite e in L. exact L.
  Qed.

  (** * 2. Negative powers *)

  (** The circle misses a point at another distance from its centre. *)
  Lemma Ccircle_misses (c p : C) (r t : R) (hr : 0 ≤ r) (hp : Cmod (p - c) <> r)
    : Ccircle c r t <> p.
  Proof.
    intro e. apply hp. rewrite <- e. exact (Ccircle_dist c r t hr).
  Qed.

  Lemma C_sub_neq (z p : C) (n : z <> p) : z - p <> 0.
  Proof.
    intro e. apply n.
    transitivity ((z - p) + p); [cring_paths | rewrite e; cring_paths].
  Qed.

  Lemma C_derivable_inv_npow_sub (p z : C) (k : nat) (n : z <> p)
    : C_derivable_pt_lim (fun w => / npow (w - p) k) z
        (- (npow_sub_deriv p k z / (npow (z - p) k * npow (z - p) k))).
  Proof.
    exact (C_derivable_pt_lim_inv _ z _ (Cnpow_neq_0 _ (C_sub_neq z p n) k)
             (C_derivable_npow_sub p k z)).
  Qed.

  Lemma inv_npow_algebra (N v X : C) (nN : N <> 0) (nv : v <> 0) (nX : X <> 0)
    : - (/ N * - (N * X * 1 / (v * X * (v * X)))) = / (v * (v * X)).
  Proof.
    pose proof (decfield_mult_nonzero _ _ nv nX) as nV.
    rewrite (decfield_inv_mult (v * X) (v * X) nV nV), (decfield_inv_mult v (v * X) nv nV),
      (decfield_inv_mult v X nv nX).
    transitivity ((/ N * N) * (/ X * X) * (/ v * (/ v * / X))); [cring_paths |].
    rewrite (decfield_inv_l N nN), (decfield_inv_l X nX). cring_paths.
  Qed.

  Lemma C_derivable_inv_sub_id (p z : C) (n : z <> p)
    : {l : C & C_derivable_pt_lim (fun w => / (w - p)) z l}.
  Proof.
    exact (_; C_derivable_pt_lim_inv _ z 1 (C_sub_neq z p n) (C_derivable_sub p z)).
  Qed.

  (** [- 1 / ((j + 1) (w - p)ʲ⁺¹)] is a primitive of [1 / (w - p)ʲ⁺²]. *)
  Lemma Cinv_npow_primitive (p z : C) (j : nat) (n : z <> p)
    : C_derivable_pt_lim (fun w => - (/ C_of_R (INR (S j)) * / npow (w - p) (S j))) z
        (/ npow (z - p) (S (S j))).
  Proof.
    pose proof (C_derivable_pt_lim_neg _ _ _
                  (C_derivable_pt_lim_scal (/ C_of_R (INR (S j))) _ _ _
                     (C_derivable_inv_npow_sub p z (S j) n))) as D.
    refine (transport (C_derivable_pt_lim _ z) _ D).
    pose proof (C_sub_neq z p n) as nv.
    assert (nk : C_of_R (INR (S j)) <> 0).
    { intro e. assert (e' : INR (S j) = 0) by exact (ap Re e).
      pose proof (INR_S_pos j) as q. rewrite e' in q. exact (Rlt_irrefl _ q). }
    exact (inv_npow_algebra _ _ _ nk nv (Cnpow_neq_0 _ nv j)).
  Qed.

  Lemma Cinv_npow_closed (c p : C) (r : R) (j : nat) (hr : 0 ≤ r) (hp : Cmod (p - c) <> r)
    : has_path_integral (fun w => / npow (w - p) (S (S j))) (Ccircle c r) (Ccircle' r)
        0 (2 * pi) 0.
  Proof.
    pose proof (fun t => Ccircle_misses c p r t hr hp) as hn.
    exact (path_integral_primitive_closed _ _ _ _ 0 (2 * pi) nil
             (Ccircle_piecewise c r) (Ccircle_closed c r)
             (fun t _ _ => Cinv_npow_primitive p _ j (hn t))
             (fun t _ _ => C_derivable_continuous _ _ _
                             (C_derivable_inv_npow_sub p _ (S (S j)) (hn t)))).
  Qed.

  (** The coefficient of [1 / (z - p)ᵏ⁺¹]: it is [1] at [k = 0] and [0] after. *)
  Definition neg_power_coef (k : nat) : C
    := match k with
       | O => 1
       | S _ => 0
       end.

  Example neg_power_coef_0 : neg_power_coef 0 = 1 := idpath.
  Example neg_power_coef_1 : neg_power_coef 1 = 0 := idpath.

  Lemma isprincipalpart_power (p : C) (k : nat)
    : IsPrincipalPart p (fun z => / npow (z - p) (S k)) (neg_power_coef k).
  Proof.
    refine (fun z n => (_; C_derivable_inv_npow_sub p z (S k) n), fun c r hc => _,
            fun c r h0 hc => _).
    - destruct k as [| j].
      + pose proof (winding_circle c p r hc) as W.
        assert (e : C_of_R (2 * pi) * Ci = C_of_R (2 * pi) * Ci * neg_power_coef 0)
          by (cbn [neg_power_coef]; cring_paths).
        rewrite e in W.
        refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) W).
        cbn [npow]. assert (e1 : forall v : C, v * 1 = v) by (intro v; cring_paths).
        rewrite e1. reflexivity.
      + assert (e : C_of_R (2 * pi) * Ci * neg_power_coef (S j) = (0 : C))
          by (cbn [neg_power_coef]; cring_paths).
        rewrite e.
        pose proof (Cmod_nonneg (p - c)) as N.
        assert (h0 : 0 ≤ r) by linarith.
        refine (Cinv_npow_closed c p r j h0 _).
        intro q. rewrite q in hc. exact (Rlt_irrefl _ hc).
    - destruct k as [| j].
      + refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) (Ccircle_inv_outside c p r h0 hc)).
        cbn [npow]. assert (e1 : forall v : C, v * 1 = v) by (intro v; cring_paths).
        rewrite e1. reflexivity.
      + refine (Cinv_npow_closed c p r j h0 _).
        intro q. rewrite q in hc. exact (Rlt_irrefl _ hc).
  Qed.

  (** * 3. The split of a pole *)

  (** The slope of a map holomorphic on a disc is holomorphic there. *)
  Lemma C_slope_disc (g g' : C -> C) (p : C) (rho : R) (prho : 0 < rho)
    (hg : holomorphic_on (Cdisc p rho) g g')
    : {h' : C -> C & holomorphic_on (Cdisc p rho) (C_slope g p (g' p)) h'}.
  Proof.
    destruct (C_slope_derivable_at g g' p rho prho hg) as [l hl].
    refine (C_disc_values p rho (fun z m => C_derivable_pt_lim (C_slope g p (g' p)) z m)
              (fun z hz => _)).
    destruct (C_decpaths z p) as [q | n].
    - exists l. rewrite q. exact hl.
    - exact (_; C_slope_derivable g p _ z _ n (hg z hz)).
  Qed.

  Theorem pole_split (p : C) (m : nat)
    : forall (g g' : C -> C) (rho : R) (prho : 0 < rho)
             (hg : holomorphic_on (Cdisc p rho) g g'),
      {P : C -> C & {a : C & {h : C -> C & (IsPrincipalPart p P a
        * (forall z, Cdisc p rho z -> {l : C & C_derivable_pt_lim h z l})
        * (forall z, Cdisc p rho z -> z <> p -> (g z / npow (z - p) m = P z + h z)%hierarchy))%type}}}.
  Proof.
    induction m as [| m IH]; intros g g' rho prho hg.
    - refine (fun _ => 0; (0; (g; (isprincipalpart_zero p, fun z dz => (_; hg z dz),
                fun z _ _ => _)))).
      cbn [npow]. rewrite decfield_inv_one. cring_paths.
    - destruct (C_slope_disc g g' p rho prho hg) as [h' hh].
      destruct (IH _ h' rho prho hh) as [P1 [a1 [h2 [[hP hd] he]]]].
      refine (fun z => P1 z + g p * / npow (z - p) (S m);
              (a1 + g p * neg_power_coef m;
               (h2; (isprincipalpart_linear p P1 _ a1 _ (g p) hP (isprincipalpart_power p m), hd,
                     fun z dz n => _)))).
      pose proof (he z dz n) as E.
      rewrite (C_slope_off _ _ _ _ n) in E.
      pose proof (C_sub_neq z p n) as nv.
      pose proof (Cnpow_neq_0 _ nv m) as nX.
      cbn [npow] in E |- *.
      assert (e : (g z - g p) / (z - p) / npow (z - p) m
                  = (g z - g p) * / ((z - p) * npow (z - p) m)).
      { rewrite (decfield_inv_mult _ _ nv nX). cring_paths. }
      rewrite e in E.
      transitivity ((g z - g p) * / ((z - p) * npow (z - p) m)
                    + g p * / ((z - p) * npow (z - p) m)); [cring_paths |].
      rewrite E. cring_paths.
  Qed.

End Principal.
