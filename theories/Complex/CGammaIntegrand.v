(** The integrand of [Γ s = ∫₀^∞ tˢ⁻¹ e⁻ᵗ dt] as a map to [C], and the
    bounds that differentiate [Γ] under the integral sign. [euler_C s t]
    is [tˢ⁻¹ e⁻ᵗ], with GammaComplex's parts, and [euler_log_C s t] is
    [ln t · tˢ⁻¹ e⁻ᵗ] ([euler_log_C_eq]). Since
    [euler_C (s + h) t = euler_C s t · tʰ] ([euler_C_plus]) and
    [|euler_C s t| = t^(Re s − 1) e⁻ᵗ] ([Cmod_euler_C]), CGammaPower's
    bound on [tʰ − 1 − h ln t] bounds the second-order increment
    ([euler_C_increment_le]). The halves of [Γ s] are complex improper
    integrals ([euler_head_C], [euler_tail_C]), and so are those of
    [Γ' s = ∫₀^∞ ln t · tˢ⁻¹ e⁻ᵗ dt] for [Re s > 0] ([euler_log_head],
    [euler_log_tail]): [|ln t| ≤ t^(−e) / e] on [(0, 1]] and
    [|ln t| ≤ t] on [[1, ∞)] put them under GammaReal's real integrand
    at another exponent.

    Original, no source: lemmas 12 to 16 of the route in
    docs/hints/05-analysis.md, "The Gamma function (b4b)" (route A),
    block 2. The integral is Flajolet and Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, equation (10), read on the
    rendered page; that page does not differentiate it. Lemma 14 needs no
    hypothesis on [t], as CGammaPower's lemma 6 needs none. Lemma 17, the
    domination, is in Complex/CGammaDerivative. Each statement takes
    [ExcludedMiddle] and [Univalence] itself, as the Dedekind-cut reals'
    structure needs (owner, 2026-11-18: per theorem).

    Contents:
    1. The integrands
    2. The increment
    3. The halves of [Γ] and of [Γ']

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Exp Ln LnDerivative Rpower Continuity Integral
  IntegralContinuous Improper ImproperLeft ImproperExp ImproperAbsolute GammaReal TrigSeries Complex
  ComplexModulus GammaComplex ImproperComplex.
From Quince.Numbers Require Import Linarith.
From Quince.Complex Require Import CGammaPower.

Local Open Scope hierarchy_scope.

(** * 1. The integrands *)

(** Lemma 12: [tˢ⁻¹ e⁻ᵗ] and [ln t · tˢ⁻¹ e⁻ᵗ], by their parts. *)
Definition euler_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R) : C
  := Build_C (euler_re s t) (euler_im s t).

Example euler_C_Re `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : Re (euler_C s t) = Rpower t (Re s - 1) * cos (Im s * ln t) * exp_decay 1 t := idpath.

Definition euler_log_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R) : C
  := Build_C (ln t * euler_re s t) (ln t * euler_im s t).

Example euler_log_C_Im `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : Im (euler_log_C s t) = ln t * (Rpower t (Re s - 1) * sin (Im s * ln t) * exp_decay 1 t)
  := idpath.

Lemma euler_log_C_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : euler_log_C s t = C_of_R (ln t) * euler_C s t.
Proof. apply path_C; cbn; cring_paths. Qed.

(** * 2. The increment *)

(** Lemma 13: [euler_C (s + h) t = euler_C s t · tʰ], and the modulus. *)
Lemma euler_C_plus `{lem : ExcludedMiddle} `{ua : Univalence} (s h : C) (t : R)
  : euler_C (s + h) t = euler_C s t * Rpower_C t h.
Proof.
  unfold euler_C. rewrite !euler_parts.
  assert (e : Build_C (Re (s + h) - 1) (Im (s + h)) = Build_C (Re s - 1) (Im s) + h)
    by (apply path_C; cbn; cring_paths).
  rewrite e, Rpower_C_plus. cring_paths.
Qed.

Lemma Cmod_euler_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : Cmod (euler_C s t) = euler_integrand (Re s) t.
Proof.
  unfold euler_C. rewrite euler_parts, Cmod_mult, Cmod_Rpower_C, Cmod_C_of_R.
  rewrite (Rabs_pos_eq _ (inl (exp_pos _))). reflexivity.
Qed.

(** Lemma 14: the second-order increment, by CGammaPower's lemma 6. *)
Lemma euler_C_increment_le `{lem : ExcludedMiddle} `{ua : Univalence} (s h : C) (t : R)
  : Cmod (euler_C (s + h) t - euler_C s t - h * euler_log_C s t)
    ≤ Cmod h * Cmod h
      * (euler_integrand (Re s) t * (ln t * ln t * (Rpower t (Cmod h) + Rpower t (- Cmod h)))).
Proof.
  assert (e : euler_C (s + h) t - euler_C s t - h * euler_log_C s t
              = euler_C s t * (Rpower_C t h - 1 - h * C_of_R (ln t))).
  { rewrite euler_C_plus, euler_log_C_eq. cring_paths. }
  rewrite e, Cmod_mult, Cmod_euler_C.
  assert (e2 : Cmod h * Cmod h
                 * (euler_integrand (Re s) t
                    * (ln t * ln t * (Rpower t (Cmod h) + Rpower t (- Cmod h))))
               = euler_integrand (Re s) t
                 * (Cmod h * Cmod h * (ln t * ln t * (Rpower t (Cmod h) + Rpower t (- Cmod h)))))
    by cring_paths.
  rewrite e2. apply Rmult_le_compat_l.
  - exact (euler_integrand_nonneg _ _).
  - exact (Rpower_C_increment_le t h).
Qed.

(** * 3. The halves of [Γ] and of [Γ'] *)

(** Lemma 15: GammaComplex's halves, as complex improper integrals. *)
Lemma euler_head_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : is_improper_left_C (euler_C s) 0 1
      (Build_C (euler_re_head s hs).1 (euler_im_head s hs).1).
Proof. exact ((euler_re_head s hs).2, (euler_im_head s hs).2). Qed.

Lemma euler_tail_C `{lem : ExcludedMiddle} `{ua : Univalence} (s : C)
  : is_improper_from_C (euler_C s) 1 (Build_C (euler_re_tail s).1 (euler_im_tail s).1).
Proof. exact ((euler_re_tail s).2, (euler_im_tail s).2). Qed.

(** [tᵉ] times the real integrand at [a] is the real integrand at [a + e]. *)
Lemma euler_integrand_shift `{lem : ExcludedMiddle} `{ua : Univalence} (a e t : R)
  : Rpower t e * euler_integrand a t = euler_integrand (a + e) t.
Proof.
  unfold euler_integrand.
  assert (x : a + e - 1 = e + (a - 1)) by cring_paths. rewrite x, (Rpower_plus e (a - 1) t).
  cring_paths.
Qed.

(** [|ln t| · t^(a−1) e⁻ᵗ] is at most [t^(a−e−1) e⁻ᵗ / e] on [(0, 1]]
    and at most [tᵃ e⁻ᵗ] on [[1, ∞)]. *)
Lemma ln_euler_head_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a e t : R) (ht : 0 < t) (t1 : t ≤ 1) (he : 0 < e)
  : Rabs (ln t) * euler_integrand a t ≤ / e * euler_integrand (a + - e) t.
Proof.
  rewrite <- euler_integrand_shift.
  assert (x : / e * (Rpower t (- e) * euler_integrand a t)
              = / e * Rpower t (- e) * euler_integrand a t) by cring_paths.
  rewrite x. apply Rmult_le_compat_r.
  - exact (euler_integrand_nonneg _ _).
  - exact (ln_abs_le_Rpower t e ht t1 he).
Qed.

Lemma ln_euler_tail_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a t : R) (t1 : 1 ≤ t)
  : Rabs (ln t) * euler_integrand a t ≤ euler_integrand (a + 1) t.
Proof.
  rewrite <- euler_integrand_shift, (Rpower_1 t ltac:(linarith)).
  apply Rmult_le_compat_r.
  - exact (euler_integrand_nonneg _ _).
  - exact (ln_abs_le_self t t1).
Qed.

(** The parts of [ln t · tˢ⁻¹ e⁻ᵗ] are integrable away from [0]. *)
Lemma ln_euler_re_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (c b : R) (hc : 0 < c) (cb : c ≤ b)
  : Riemann_integrable (fun t => ln t * euler_re s t) c b.
Proof.
  refine (continuity_implies_RiemannInt _ c b cb (fun x h _ => _)).
  assert (hx : 0 < x) by linarith.
  exact (continuity_pt_mult _ _ x (continuity_ln x hx) (continuity_euler_re s x hx)).
Qed.

Lemma ln_euler_im_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (c b : R) (hc : 0 < c) (cb : c ≤ b)
  : Riemann_integrable (fun t => ln t * euler_im s t) c b.
Proof.
  refine (continuity_implies_RiemannInt _ c b cb (fun x h _ => _)).
  assert (hx : 0 < x) by linarith.
  exact (continuity_pt_mult _ _ x (continuity_ln x hx) (continuity_euler_im s x hx)).
Qed.

(** Both parts of [ln t · tˢ⁻¹ e⁻ᵗ] are at most [|ln t| t^(Re s − 1) e⁻ᵗ]. *)
Lemma ln_euler_parts_le `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (t : R)
  : (Rabs (ln t * euler_re s t) ≤ Rabs (ln t) * euler_integrand (Re s) t)
    * (Rabs (ln t * euler_im s t) ≤ Rabs (ln t) * euler_integrand (Re s) t).
Proof.
  rewrite !(Rabs_mult (ln t)). split; apply Rmult_le_compat_l; try exact (Rabs_pos _).
  - exact (euler_re_abs_le s t).
  - exact (euler_im_abs_le s t).
Qed.

(** Some [e > 0] with [4 e < a], for [a > 0]. *)
Lemma quarter_below `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) (ha : 0 < a)
  : {e : R & ((0 < e) * (e + e + e + e < a))%type}.
Proof.
  assert (h5 : 0 < 1 + 1 + 1 + 1 + 1) by (pose proof Rlt_0_1; linarith).
  set (k := 1 + 1 + 1 + 1 + 1) in *.
  assert (n : k <> 0) by (intros z; rewrite z in h5; exact (Rlt_irrefl _ h5)).
  exists (a * / k).
  assert (p : 0 < a * / k) by exact (Rmult_lt_0_compat _ _ ha (Rinv_pos _ h5)).
  assert (q : a = k * (a * / k)).
  { transitivity (a * (k * / k)); [|cring_paths]. rewrite (Rinv_l _ n). cring_paths. }
  split; [exact p|]. set (e := a * / k) in *. unfold k in q. linarith.
Qed.

(** Lemma 16: the halves of [Γ' s], for [Re s > 0]. *)
Definition euler_log_head `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (hs : 0 < Re s) : {l : C & is_improper_left_C (euler_log_C s) 0 1 l}.
Proof.
  destruct (quarter_below (Re s) hs) as [e [he e4]].
  assert (pa : 0 < Re s + - e) by linarith.
  pose proof (improper_left_scal (/ e) _ 0 1 _ (euler_head _ pa).2) as g.
  destruct (improper_left_abs (fun t => ln t * euler_re s t) _ 0 1 _ Rlt_0_1
              (fun t h1 h2 => Rle_trans _ _ _ (fst (ln_euler_parts_le s t))
                                (ln_euler_head_le _ e t h1 h2 he))
              (fun c h1 h2 => ln_euler_re_integrable s c 1 h1 h2) g) as [l1 p1].
  destruct (improper_left_abs (fun t => ln t * euler_im s t) _ 0 1 _ Rlt_0_1
              (fun t h1 h2 => Rle_trans _ _ _ (snd (ln_euler_parts_le s t))
                                (ln_euler_head_le _ e t h1 h2 he))
              (fun c h1 h2 => ln_euler_im_integrable s c 1 h1 h2) g) as [l2 p2].
  exact (Build_C l1 l2; (p1, p2)).
Defined. (* data: the value of the integral is the witness *)

Definition euler_log_tail `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) : {l : C & is_improper_from_C (euler_log_C s) 1 l}.
Proof.
  pose proof (euler_tail (Re s + 1)).2 as g.
  destruct (improper_from_abs (fun t => ln t * euler_re s t) _ 1 _
              (fun t h => Rle_trans _ _ _ (fst (ln_euler_parts_le s t)) (ln_euler_tail_le _ t h))
              (fun b h => ln_euler_re_integrable s 1 b Rlt_0_1 h) g) as [l1 p1].
  destruct (improper_from_abs (fun t => ln t * euler_im s t) _ 1 _
              (fun t h => Rle_trans _ _ _ (snd (ln_euler_parts_le s t)) (ln_euler_tail_le _ t h))
              (fun b h => ln_euler_im_integrable s 1 b Rlt_0_1 h) g) as [l2 p2].
  exact (Build_C l1 l2; (p1, p2)).
Defined. (* data: the value of the integral is the witness *)
