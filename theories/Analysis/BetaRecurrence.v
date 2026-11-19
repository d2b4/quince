(** The functional equation of the Beta function: under
    [ExcludedMiddle], [B (1, y) = 1 / y] ([beta_one]) and
    [B (x + 1, y) = x / (x + y) · B (x, y)] ([beta_succ]). The second
    comes from two identities between the heads of BetaReal. Pointwise,
    [t + (1 - t) = 1] gives [B (x, y) = B (x + 1, y) + B (x, y + 1)]
    ([beta_split]). By parts, [tˣ (1 - t)ʸ] is a primitive of
    [x b (x, y + 1) - y b (x + 1, y)] that tends to [0] at [0], so
    ImproperPower's [improper_left_primitive] integrates it over each
    head, and the two heads' boundary terms at [1/2] cancel:
    [x B (x, y + 1) = y B (x + 1, y)] ([beta_parts]).

    Original; the functional equation is Artin, The Gamma Function
    (transl. M. Butler, Holt, Rinehart and Winston, 1964), p. 18, who
    integrates [(1 - t)^(x+y-1) (t / (1 - t))ˣ] by parts once; the two
    identities here are this file's own arrangement of that step.
    [B (1, y) = 1 / y] is Artin's, p. 19.

    Contents:
    1. The primitive by parts
    2. Two identities of the heads
    3. The functional equation

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax.
From Quince.Analysis Require Import Rpower Continuity Derivatives Integral IntegralContinuous
  ImproperLeft ImproperShift ImproperPower BetaReal.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The primitive by parts *)

(** [(tˣ (1 - t)ʸ)' = x tˣ⁻¹ (1 - t)ʸ - y tˣ (1 - t)ʸ⁻¹]. *)
Lemma derivable_pt_lim_beta_parts `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : derivable_pt_lim (fun u => Rpower u x * Rpower (1 - u) y) t
      (x * beta_integrand x (y + 1) t - y * beta_integrand (x + 1) y t).
Proof.
  refine (transport (derivable_pt_lim _ t) _
            (derivable_pt_lim_mult _ _ t _ _ (derivable_pt_lim_Rpower x t h0)
               (derivable_pt_lim_Rpower_one_minus y t h1))).
  unfold beta_integrand.
  assert (ex : x + 1 - 1 = x) by cring_paths. assert (ey : y + 1 - 1 = y) by cring_paths.
  rewrite ex, ey. cring_paths.
Qed.

Lemma continuity_beta_parts `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (h0 : 0 < t) (h1 : t < 1)
  : continuity_pt (fun u => x * beta_integrand x (y + 1) u - y * beta_integrand (x + 1) y u) t.
Proof.
  exact (continuity_pt_minus _ _ t (continuity_pt_scal x _ t (continuity_beta_integrand _ _ t h0 h1))
           (continuity_pt_scal y _ t (continuity_beta_integrand _ _ t h0 h1))).
Qed.

Lemma one_minus_half `{lem : ExcludedMiddle} `{ua : Univalence} : 1 - / 2 = / 2.
Proof. cfield_paths. exact (Rlt_neq _ Rlt_0_2). Qed.

Section Recurrence.

  Lemma beta_head_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y)
    : is_improper_left (fun t => x * beta_integrand x (y + 1) t - y * beta_integrand (x + 1) y t)
        0 (/ 2) (Rpower (/ 2) x * Rpower (/ 2) y).
  Proof.
    refine (transport (is_improper_left _ 0 (/ 2)) _
              (improper_left_primitive _ (fun u => Rpower u x * Rpower (1 - u) y) 0 (/ 2) 0
                 (fun c hc cb => continuity_implies_RiemannInt _ c (/ 2) cb (fun t h1 h2 => _))
                 (fun t h1 h2 => derivable_pt_lim_beta_parts x y t h1 ltac:(linarith))
                 (fun eps he => _))).
    - rewrite one_minus_half. cring_paths.
    - exact (continuity_beta_parts x y t ltac:(linarith) ltac:(linarith)).
    - refine (Trunc_functor (-1) _ (Rpower_small x hx eps he)). intros [d [hd h]].
      refine (Rmin d (/ 2); (Rmin_pos _ _ hd (Rinv_pos 2 Rlt_0_2), fun c hc cd => _)).
      pose proof (Rmin_l d (/ 2)). pose proof (Rmin_r d (/ 2)).
      pose proof (h c hc ltac:(linarith)) as hcx.
      pose proof (Rpower_le_base (1 - c) 1 y (Rlt_le_incl _ _ hy) ltac:(linarith) ltac:(linarith))
        as hcy.
      rewrite Rpower_base_1 in hcy.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rpower_pos c x)) hcy) as hp.
      pose proof (Rmult_lt_0_compat _ _ (Rpower_pos c x) (Rpower_pos (1 - c) y)) as hq.
      rewrite Rdist_0_r, (Rabs_pos_eq _ (Rlt_le_incl _ _ hq)). linarith.
  Qed.

  (** * 2. Two identities of the heads *)

  Lemma beta_head_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hx1 : 0 < x + 1)
    : (beta_head x y hx).1 = (beta_head (x + 1) y hx1).1 + (beta_head x (y + 1) hx).1.
  Proof.
    refine (improper_left_unique _ 0 (/ 2) _ _ (Rinv_pos 2 Rlt_0_2) (beta_head x y hx).2 _).
    refine (improper_left_ext_on _ _ 0 (/ 2) _
              (fun c h1 h2 => beta_integrable x y c (/ 2) h1 h2 ltac:(linarith))
              (fun t h1 h2 => (beta_integrand_split x y t h1 ltac:(linarith))^)
              (improper_left_plus _ _ 0 (/ 2) _ _ (beta_head (x + 1) y hx1).2
                 (beta_head x (y + 1) hx).2)).
  Qed.

  Lemma beta_head_parts_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1)
    : x * (beta_head x (y + 1) hx).1 - y * (beta_head (x + 1) y hx1).1
      = Rpower (/ 2) x * Rpower (/ 2) y.
  Proof.
    refine (_ @ improper_left_unique _ 0 (/ 2) _ _ (Rinv_pos 2 Rlt_0_2)
                  (improper_left_ext_on _ _ 0 (/ 2) _
                     (fun c h1 h2 => continuity_implies_RiemannInt _ c (/ 2) h2
                                       (fun t t1 t2 => continuity_beta_parts x y t ltac:(linarith)
                                                         ltac:(linarith)))
                     (fun t _ _ => _ : x * _ + - y * _ = _)
                     (improper_left_plus _ _ 0 (/ 2) _ _
                        (improper_left_scal x _ 0 (/ 2) _ (beta_head x (y + 1) hx).2)
                        (improper_left_scal (- y) _ 0 (/ 2) _ (beta_head (x + 1) y hx1).2)))
                  (beta_head_parts x y hx hy)); cring_paths.
  Qed.

  (** * 3. The functional equation *)

  Theorem beta_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1) (hy1 : 0 < y + 1)
    : beta x y hx hy = beta (x + 1) y hx1 hy + beta x (y + 1) hx hy1.
  Proof.
    pose proof (beta_head_split x y hx hx1). pose proof (beta_head_split y x hy hy1).
    unfold beta. linarith.
  Qed.

  Theorem beta_parts `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1) (hy1 : 0 < y + 1)
    : x * beta x (y + 1) hx hy1 = y * beta (x + 1) y hx1 hy.
  Proof.
    pose proof (beta_head_parts_eq x y hx hy hx1) as e1.
    pose proof (beta_head_parts_eq y x hy hx hy1) as e2.
    rewrite (Rmult_comm (Rpower (/ 2) y)) in e2.
    unfold beta. linarith.
  Qed.

  (** [B (x + 1, y) = x / (x + y) · B (x, y)]. *)
  Theorem beta_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) (hx : 0 < x) (hy : 0 < y) (hx1 : 0 < x + 1)
    : beta (x + 1) y hx1 hy = x / (x + y) * beta x y hx hy.
  Proof.
    assert (hy1 : 0 < y + 1) by linarith.
    pose proof (beta_parts x y hx hy hx1 hy1) as e.
    rewrite (beta_split x y hx hy hx1 hy1).
    set (b1 := beta (x + 1) y hx1 hy) in *. set (b2 := beta x (y + 1) hx hy1) in *.
    assert (s : x / (x + y) * (b1 + b2) = (x * b1 + x * b2) / (x + y)) by cring_paths.
    assert (hxy : 0 < x + y) by linarith.
    rewrite s, e. cfield_paths. exact (Rlt_neq _ hxy).
  Qed.

  (** [B (1, y) = 1 / y]: the first head has a primitive continuous at
      [0], the second is ImproperPower's [∫₀^(1/2) tʸ⁻¹ dt]. *)
  Theorem beta_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (h1 : 0 < 1) (hy : 0 < y) : beta 1 y h1 hy = / y.
  Proof.
    refine (beta_eq 1 y h1 hy _ _ (improper_left_primitive_at _
                                    (fun u => - (/ y * Rpower (1 - u) y)) 0 (/ 2)
                                    (Rlt_le_incl _ _ (Rinv_pos 2 Rlt_0_2))
                                    (fun c c1 c2 => beta_integrable 1 y c (/ 2) c1 c2 ltac:(linarith))
                                    (fun t t1 t2 => _))
              (improper_left_ext_on _ _ 0 (/ 2) _
                 (fun c c1 c2 => beta_integrable y 1 c (/ 2) c1 c2 ltac:(linarith))
                 (fun t _ _ => _) (improper_left_Rpower_to y (/ 2) hy)) @ _).
    - refine (transport (derivable_pt_lim _ t) _
                (derivable_pt_lim_opp _ t _
                   (derivable_pt_lim_scal (/ y) _ t _
                      (derivable_pt_lim_Rpower_one_minus y t ltac:(linarith))))).
      unfold beta_integrand. assert (e : 1 - 1 = 0) by cring_paths. rewrite e, Rpower_O.
      cfield_paths. exact (Rlt_neq _ hy).
    - unfold beta_integrand. assert (e : 1 - 1 = 0) by cring_paths. rewrite e, Rpower_O.
      cring_paths.
    - assert (e : 1 - 0 = 1) by cring_paths. rewrite e, Rpower_base_1, one_minus_half.
      cfield_paths. exact (Rlt_neq _ hy).
  Qed.

End Recurrence.
