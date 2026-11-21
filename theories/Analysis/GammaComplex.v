(** The Gamma function for complex [s] with positive real part: under
    [ExcludedMiddle], [Γ s = ∫₀^∞ tˢ⁻¹ e⁻ᵗ dt] ([gamma_C]), taken in
    its real and imaginary parts. For [t > 0] and [s = a + i b],
    [tˢ = tᵃ cos (b ln t) + i tᵃ sin (b ln t)] ([Rpower_C]); each part
    of the integrand [tˢ⁻¹ e⁻ᵗ] has modulus at most GammaReal's real
    integrand [tᵃ⁻¹ e⁻ᵗ], so its improper integrals over [(0, 1]] and
    [[1, ∞)] exist by ImproperAbsolute, and each part of [Γ s] has
    modulus at most [Γ a] ([gamma_C_Re_le], [gamma_C_Im_le]). At real
    [s] the imaginary part vanishes and [Γ s] is GammaReal's [gamma]
    ([gamma_C_real]).

    Original; the definition and its convergence for [Re s > 0] are
    Flajolet and Sedgewick, Analytic Combinatorics (Cambridge, 2009;
    the book site's PDF dated 2008/10/3), appendix B.3, p. 744,
    equation (10), read on the rendered page. The book writes [tˢ⁻¹]
    without defining the complex power; here it is defined for real
    [t > 0] only, by its two parts, and [Γ s] is a pair of real
    improper integrals, the sum of a head and a tail as in GammaReal.

    Contents:
    1. The complex power of a positive real
    2. The integrand
    3. The two halves
    4. The Gamma function
    5. Real arguments

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Exp Ln LnDerivative Rpower Continuity Derivatives TrigSeries
  TrigBounds Integral IntegralContinuous Improper ImproperLeft ImproperShift
  ImproperExp ImproperPower ImproperAbsolute GammaReal Complex.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The complex power of a positive real *)

(** [tˢ = e^(s ln t)] for [t > 0], by its parts: [tᵃ cos (b ln t)] and
    [tᵃ sin (b ln t)] for [s = a + i b]. *)
Definition Rpower_C `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (s : C) : C
  := Build_C (Rpower t (Re s) * cos (Im s * ln t)) (Rpower t (Re s) * sin (Im s * ln t)).

(** At a real exponent, the real power. *)
Example Rpower_C_real `{lem : ExcludedMiddle} `{ua : Univalence}
  (t x : R) : Rpower_C t (C_of_R x) = C_of_R (Rpower t x).
Proof.
  apply path_C; cbn.
  - assert (e : 0 * ln t = 0) by cring_paths. rewrite e, cos_0. cring_paths.
  - assert (e : 0 * ln t = 0) by cring_paths. rewrite e, sin_0. cring_paths.
Qed.

(** * 2. The integrand *)

(** The parts of [tˢ⁻¹ e⁻ᵗ]. *)
Definition euler_re `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (t : R) : R := Rpower t (Re s - 1) * cos (Im s * ln t) * exp_decay 1 t.

Definition euler_im `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (t : R) : R := Rpower t (Re s - 1) * sin (Im s * ln t) * exp_decay 1 t.

Example euler_re_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : euler_re s t = Rpower t (Re s - 1) * cos (Im s * ln t) * exp_decay 1 t := idpath.

Example euler_im_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : euler_im s t = Rpower t (Re s - 1) * sin (Im s * ln t) * exp_decay 1 t := idpath.

(** [euler_re] and [euler_im] are the parts of [tˢ⁻¹ e⁻ᵗ]. *)
Lemma euler_parts `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : Build_C (euler_re s t) (euler_im s t)
    = Rpower_C t (Build_C (Re s - 1) (Im s)) * C_of_R (exp_decay 1 t).
Proof. apply path_C; cbn; unfold euler_re, euler_im; cring_paths. Qed.

Section Integrand.

  (** A product [P c E] with [|c| ≤ 1] and [P, E > 0] is at most [P E]
      in modulus. *)
  Lemma Rabs_mult_trig_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (P c E : R) (hP : 0 < P) (hE : 0 < E) (hc : Rabs c ≤ 1)
    : Rabs (P * c * E) ≤ P * E.
  Proof.
    assert (aP : Rabs P ≤ P) by (rewrite (Rabs_pos_eq P (Rlt_le_incl _ _ hP)); exact (Rle_refl _)).
    assert (aE : Rabs E ≤ E) by (rewrite (Rabs_pos_eq E (Rlt_le_incl _ _ hE)); exact (Rle_refl _)).
    refine (Rle_trans _ _ _ (Rabs_mult_le _ _ (P * 1) E (Rabs_mult_le _ _ P 1 aP hc) aE) _).
    rewrite Rmult_1_r. exact (Rle_refl _).
  Qed.

  Lemma euler_re_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (t : R) : Rabs (euler_re s t) ≤ euler_integrand (Re s) t.
  Proof. exact (Rabs_mult_trig_le _ _ _ (Rpower_pos _ _) (exp_pos _) (cos_abs_le _)). Qed.

  Lemma euler_im_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (t : R) : Rabs (euler_im s t) ≤ euler_integrand (Re s) t.
  Proof. exact (Rabs_mult_trig_le _ _ _ (Rpower_pos _ _) (exp_pos _) (sin_abs_le _)). Qed.

  Lemma continuity_cos_ln `{lem : ExcludedMiddle} `{ua : Univalence}
    (b x : R) (hx : 0 < x) : continuity_pt (fun t => cos (b * ln t)) x.
  Proof.
    exact (continuity_pt_comp ln (fun y => cos (b * y)) x (continuity_ln x hx)
             (continuity_pt_cos_freq b (ln x))).
  Qed.

  Lemma continuity_sin_ln `{lem : ExcludedMiddle} `{ua : Univalence}
    (b x : R) (hx : 0 < x) : continuity_pt (fun t => sin (b * ln t)) x.
  Proof.
    exact (continuity_pt_comp ln (fun y => sin (b * y)) x (continuity_ln x hx)
             (continuity_pt_sin_freq b (ln x))).
  Qed.

  Lemma continuity_euler_re `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (x : R) (hx : 0 < x) : continuity_pt (euler_re s) x.
  Proof.
    refine (continuity_pt_mult _ _ x (continuity_pt_mult _ _ x _ (continuity_cos_ln _ x hx)) _).
    - exact (continuity_Rpower _ x hx).
    - exact (derivable_continuous_pt _ x _ (derivable_pt_lim_exp_decay 1 x)).
  Qed.

  Lemma continuity_euler_im `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (x : R) (hx : 0 < x) : continuity_pt (euler_im s) x.
  Proof.
    refine (continuity_pt_mult _ _ x (continuity_pt_mult _ _ x _ (continuity_sin_ln _ x hx)) _).
    - exact (continuity_Rpower _ x hx).
    - exact (derivable_continuous_pt _ x _ (derivable_pt_lim_exp_decay 1 x)).
  Qed.

  Lemma euler_re_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (c b : R) (hc : 0 < c) (cb : c ≤ b)
    : Riemann_integrable (euler_re s) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun x h _ => _)).
    exact (continuity_euler_re s x (Rlt_le_trans _ _ _ hc h)).
  Qed.

  Lemma euler_im_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (c b : R) (hc : 0 < c) (cb : c ≤ b)
    : Riemann_integrable (euler_im s) c b.
  Proof.
    refine (continuity_implies_RiemannInt _ c b cb (fun x h _ => _)).
    exact (continuity_euler_im s x (Rlt_le_trans _ _ _ hc h)).
  Qed.

  (** * 3. The two halves *)

  Definition euler_re_head `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) : {l : R & is_improper_left (euler_re s) 0 1 l}
    := improper_left_abs (euler_re s) (euler_integrand (Re s)) 0 1 _ Rlt_0_1
         (fun y _ _ => euler_re_abs_le s y) (fun c h1 h2 => euler_re_integrable s c 1 h1 h2)
         (euler_head (Re s) hs).2.

  Definition euler_im_head `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) : {l : R & is_improper_left (euler_im s) 0 1 l}
    := improper_left_abs (euler_im s) (euler_integrand (Re s)) 0 1 _ Rlt_0_1
         (fun y _ _ => euler_im_abs_le s y) (fun c h1 h2 => euler_im_integrable s c 1 h1 h2)
         (euler_head (Re s) hs).2.

  Definition euler_re_tail `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) : {m : R & is_improper_from (euler_re s) 1 m}
    := improper_from_abs (euler_re s) (euler_integrand (Re s)) 1 _
         (fun y _ => euler_re_abs_le s y) (fun b h => euler_re_integrable s 1 b Rlt_0_1 h)
         (euler_tail (Re s)).2.

  Definition euler_im_tail `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) : {m : R & is_improper_from (euler_im s) 1 m}
    := improper_from_abs (euler_im s) (euler_integrand (Re s)) 1 _
         (fun y _ => euler_im_abs_le s y) (fun b h => euler_im_integrable s 1 b Rlt_0_1 h)
         (euler_tail (Re s)).2.

  (** * 4. The Gamma function *)

  (** [Γ s] for [Re s > 0]. *)
  Definition gamma_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s) : C
    := Build_C ((euler_re_head s hs).1 + (euler_re_tail s).1)
               ((euler_im_head s hs).1 + (euler_im_tail s).1).

  Example gamma_C_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
    : Re (gamma_C s hs) = (euler_re_head s hs).1 + (euler_re_tail s).1 := idpath.

  (** [Γ s] from any improper integrals of its parts' halves. *)
  Theorem gamma_C_eq `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) (l1 m1 l2 m2 : R)
    (h1 : is_improper_left (euler_re s) 0 1 l1) (k1 : is_improper_from (euler_re s) 1 m1)
    (h2 : is_improper_left (euler_im s) 0 1 l2) (k2 : is_improper_from (euler_im s) 1 m2)
    : gamma_C s hs = Build_C (l1 + m1) (l2 + m2).
  Proof.
    apply path_C; cbn [Re Im gamma_C].
    - rewrite (improper_left_unique _ 0 1 _ l1 Rlt_0_1 (euler_re_head s hs).2 h1).
      rewrite (improper_from_unique _ 1 _ m1 (euler_re_tail s).2 k1). reflexivity.
    - rewrite (improper_left_unique _ 0 1 _ l2 Rlt_0_1 (euler_im_head s hs).2 h2).
      rewrite (improper_from_unique _ 1 _ m2 (euler_im_tail s).2 k2). reflexivity.
  Qed.

  (** Each part of [Γ s] is at most [Γ (Re s)] in modulus. *)
  Theorem gamma_C_Re_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) : Rabs (Re (gamma_C s hs)) ≤ gamma (Re s) hs.
  Proof.
    cbn [Re Im gamma_C]. unfold gamma. refine (Rle_trans _ _ _ (Rabs_triang _ _) (Rplus_le_compat _ _ _ _ _ _)).
    - exact (improper_left_abs_le _ _ 0 1 _ _ Rlt_0_1 (fun y _ _ => euler_re_abs_le s y)
               (euler_head (Re s) hs).2 (euler_re_head s hs).2).
    - exact (improper_from_abs_le _ _ 1 _ _ (fun y _ => euler_re_abs_le s y)
               (euler_tail (Re s)).2 (euler_re_tail s).2).
  Qed.

  Theorem gamma_C_Im_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (s : C) (hs : 0 < Re s) : Rabs (Im (gamma_C s hs)) ≤ gamma (Re s) hs.
  Proof.
    cbn [Re Im gamma_C]. unfold gamma. refine (Rle_trans _ _ _ (Rabs_triang _ _) (Rplus_le_compat _ _ _ _ _ _)).
    - exact (improper_left_abs_le _ _ 0 1 _ _ Rlt_0_1 (fun y _ _ => euler_im_abs_le s y)
               (euler_head (Re s) hs).2 (euler_im_head s hs).2).
    - exact (improper_from_abs_le _ _ 1 _ _ (fun y _ => euler_im_abs_le s y)
               (euler_tail (Re s)).2 (euler_im_tail s).2).
  Qed.

  (** * 5. Real arguments *)

  Lemma euler_re_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (x t : R) : euler_re (C_of_R x) t = euler_integrand x t.
  Proof.
    unfold euler_re, euler_integrand. cbn.
    assert (e : 0 * ln t = 0) by cring_paths. rewrite e, cos_0. cring_paths.
  Qed.

  Lemma euler_im_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (x t : R) : euler_im (C_of_R x) t = 0 * euler_integrand x t.
  Proof.
    unfold euler_im, euler_integrand. cbn.
    assert (e : 0 * ln t = 0) by cring_paths. rewrite e, sin_0. cring_paths.
  Qed.

  (** At real [x > 0], [Γ x] is GammaReal's. *)
  Theorem gamma_C_real `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) : gamma_C (C_of_R x) hx = C_of_R (gamma x hx).
  Proof.
    pose proof (euler_head x hx).2 as hh. pose proof (euler_tail x).2 as ht.
    refine (concat (gamma_C_eq (C_of_R x) hx _ _ (0 * (euler_head x hx).1) (0 * (euler_tail x).1)
                      (improper_left_ext_on _ _ 0 1 _
                         (fun c h1 h2 => euler_re_integrable _ c 1 h1 h2)
                         (fun y _ _ => (euler_re_real x y)^) hh)
                      (improper_from_ext_on _ _ 1 _ (fun b h => euler_re_integrable _ 1 b Rlt_0_1 h)
                         (fun y _ => (euler_re_real x y)^) ht)
                      (improper_left_ext_on _ _ 0 1 _
                         (fun c h1 h2 => euler_im_integrable _ c 1 h1 h2)
                         (fun y _ _ => (euler_im_real x y)^) (improper_left_scal 0 _ 0 1 _ hh))
                      (improper_from_ext_on _ _ 1 _ (fun b h => euler_im_integrable _ 1 b Rlt_0_1 h)
                         (fun y _ => (euler_im_real x y)^) (improper_from_scal 0 _ 1 _ ht))) _).
    apply path_C; cbn [Re Im C_of_R]; unfold gamma; cring_paths.
  Qed.

End Integrand.
