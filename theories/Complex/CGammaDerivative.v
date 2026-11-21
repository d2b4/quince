(** [Γ] is holomorphic on [Re s > 0], with
    [Γ' s = ∫₀^∞ ln t · tˢ⁻¹ e⁻ᵗ dt] ([gamma_C_derivable],
    [gamma_C_holomorphic]). [gamma_C_ext] is GammaComplex's [gamma_C]
    made a map [C -> C], [1] where [Re s ≤ 0], and [gamma_C_deriv] the
    sum of CGammaIntegrand's halves of [Γ']. For small [|h|] the bound
    on the integrand's second-order increment is at most a multiple of
    GammaReal's real integrand at another exponent, on [(0, 1]]
    ([euler_head_dominated]) and on [[1, ∞)] ([euler_tail_dominated]),
    so CImproperDerivative's theorems differentiate each half of [Γ]
    ([gamma_C_head_derivable], [gamma_C_tail_derivable]), and their sum
    is [Γ] on the ball of radius [Re s] about [s]. The functional
    equation holds for the total map ([gamma_C_ext_succ]).

    Original, no source: lemmas 17 to 20 of the route in
    docs/hints/05-analysis.md, "The Gamma function (b4b)" (route A),
    block 2. [Γ] and (11) are Flajolet and Sedgewick, Analytic
    Combinatorics (Cambridge, 2009; the book site's PDF dated
    2008/10/3), appendix B.3, p. 744, equations (10) and (11), read on
    the rendered page; that page continues [Γ] from [Re s > 0] and does
    not prove it analytic there. Lemma 17 on [(0, 1]] is stated for any
    [e > 0] with [|h| ≤ 2 e], the hint's [e = a / 8] being one instance,
    and the halves of [Γ] are total maps of their own
    ([gamma_C_head], [gamma_C_tail]). Each statement takes
    [ExcludedMiddle] and [Univalence] itself, as the Dedekind-cut reals'
    structure needs (owner, 2026-11-18: per theorem).

    Contents:
    1. Domination
    2. [Γ] and [Γ'] as total maps
    3. The derivative

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import Exp Ln Rpower ImproperLeft Improper GammaReal Complex
  ComplexModulus GammaComplex GammaComplexRecurrence ImproperComplex.
From Quince.Numbers Require Import Linarith.
From Quince.Complex Require Import CDerivative CGammaPower CImproperDerivative CGammaIntegrand.

Local Open Scope hierarchy_scope.

(** * 1. Domination *)

(** On [(0, 1]], a power with the smaller exponent is the larger. *)
Lemma Rpower_le_exponent_le1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (t u v : R) (ht : 0 < t) (t1 : t ≤ 1) (uv : u ≤ v)
  : Rpower t v ≤ Rpower t u.
Proof.
  rewrite !Rpower_unfold. apply exp_le.
  pose proof (ln_le_0 t ht t1) as l.
  assert (l2 : 0 ≤ - ln t) by linarith.
  pose proof (Rmult_le_compat_l _ _ _ l2 uv) as m.
  assert (e1 : - ln t * u = - (u * ln t)) by cring_paths.
  assert (e2 : - ln t * v = - (v * ln t)) by cring_paths.
  rewrite e1, e2 in m. linarith.
Qed.

(** Lemma 17: for [0 ≤ d ≤ 2 e] the increment's bound on [(0, 1]] is
    at most [2 / e²] times the real integrand at [a − 4 e]. *)
Lemma euler_head_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
  (a e d t : R) (he : 0 < e) (hd : 0 ≤ d) (de : d ≤ e + e) (ht : 0 < t) (t1 : t ≤ 1)
  : euler_integrand a t * (ln t * ln t * (Rpower t d + Rpower t (- d)))
    ≤ (2 * (/ e * / e)) * euler_integrand (a + - (e + e + e + e)) t.
Proof.
  set (P := Rpower t (- (e + e))).
  assert (pP : 0 < P) by exact (Rpower_pos _ _).
  assert (hP : Rpower t (- e) * Rpower t (- e) = P).
  { unfold P. rewrite <- Rpower_plus. apply ap. cring_paths. }
  pose proof (ln_abs_le_Rpower t e ht t1 he) as hl.
  pose proof (Rabs_pos (ln t)) as al.
  assert (hsq : ln t * ln t ≤ / e * / e * P).
  { rewrite <- Rabs_square, <- hP.
    assert (x : / e * / e * (Rpower t (- e) * Rpower t (- e))
                = (/ e * Rpower t (- e)) * (/ e * Rpower t (- e))) by cring_paths.
    rewrite x.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ al hl) (Rmult_le_compat_r _ _ _ _ hl)).
    exact (Rmult_le_pos _ _ (inl (Rinv_pos _ he)) (inl (Rpower_pos _ _))). }
  assert (h1 : Rpower t d ≤ P)
    by (apply Rpower_le_exponent_le1; [exact ht|exact t1|linarith]).
  assert (h2 : Rpower t (- d) ≤ P)
    by (apply Rpower_le_exponent_le1; [exact ht|exact t1|linarith]).
  pose proof (Rpower_pos t d). pose proof (Rpower_pos t (- d)).
  assert (hS : ln t * ln t * (Rpower t d + Rpower t (- d)) ≤ / e * / e * P * (P + P)).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ hsq) (Rmult_le_compat_l _ _ _ _ _)).
    - linarith.
    - exact (Rmult_le_pos _ _ (Rmult_le_pos _ _ (inl (Rinv_pos _ he)) (inl (Rinv_pos _ he)))
               (inl pP)).
    - linarith. }
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (euler_integrand_nonneg _ _) hS)
            (Rle_of_eq _ _ _)).
  assert (x : a + - (e + e + e + e) = a + - (e + e) + - (e + e)) by cring_paths.
  rewrite x, <- !euler_integrand_shift. unfold P. cring_paths.
Qed.

(** For [0 ≤ d ≤ 1] the bound on [[1, ∞)] is at most twice the real
    integrand at [a + 3]. *)
Lemma euler_tail_dominated `{lem : ExcludedMiddle} `{ua : Univalence}
  (a d t : R) (hd : 0 ≤ d) (d1 : d ≤ 1) (t1 : 1 ≤ t)
  : euler_integrand a t * (ln t * ln t * (Rpower t d + Rpower t (- d)))
    ≤ 2 * euler_integrand (a + 3) t.
Proof.
  assert (ht : 0 < t) by linarith.
  pose proof (ln_abs_le_self t t1) as hl. pose proof (Rabs_pos (ln t)) as al.
  assert (hsq : ln t * ln t ≤ t * t).
  { rewrite <- Rabs_square.
    refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ al hl) (Rmult_le_compat_r _ _ _ _ hl)).
    linarith. }
  pose proof (Rpower_le_exponent t d 1 t1 d1) as h1.
  assert (h2 : Rpower t (- d) ≤ Rpower t 1) by (apply Rpower_le_exponent; [exact t1|linarith]).
  rewrite (Rpower_1 t ht) in h1, h2.
  pose proof (Rpower_pos t d). pose proof (Rpower_pos t (- d)).
  assert (hS : ln t * ln t * (Rpower t d + Rpower t (- d)) ≤ t * t * (t + t)).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ _ hsq) (Rmult_le_compat_l _ _ _ _ _)).
    - linarith.
    - exact (Rmult_le_pos _ _ (inl ht) (inl ht)).
    - linarith. }
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (euler_integrand_nonneg _ _) hS)
            (Rle_of_eq _ _ _)).
  assert (x : a + 3 = a + 1 + 1 + 1) by cring_paths.
  rewrite x, <- !euler_integrand_shift, (Rpower_1 t ht). cring_paths.
Qed.

(** * 2. [Γ] and [Γ'] as total maps *)

(** Lemma 18: [Γ], [1] where [Re s ≤ 0]. *)
Definition gamma_C_ext `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) : C
  := match Rle_lt_dec (Re s) 0 with inl _ => 1 | inr h => gamma_C s h end.

Example gamma_C_ext_zero `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_C_ext 0 = 1.
Proof.
  unfold gamma_C_ext. destruct (Rle_lt_dec (Re 0) 0) as [l | h]; [reflexivity|].
  exact (Empty_rec (Rlt_irrefl _ h)).
Qed.

Lemma gamma_C_ext_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : gamma_C_ext s = gamma_C s hs.
Proof.
  unfold gamma_C_ext. destruct (Rle_lt_dec (Re s) 0) as [l | h].
  - exact (Empty_rec (Rlt_not_le _ _ hs l)).
  - exact (ap (gamma_C s) (path_ishprop h hs)).
Qed.

(** The halves of [Γ]: the head, [0] where [Re s ≤ 0], and the tail. *)
Definition gamma_C_head `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) : C
  := match Rle_lt_dec (Re s) 0 with
     | inl _ => 0
     | inr h => Build_C (euler_re_head s h).1 (euler_im_head s h).1
     end.

Example gamma_C_head_zero `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_C_head 0 = 0.
Proof.
  unfold gamma_C_head. destruct (Rle_lt_dec (Re 0) 0) as [l | h]; [reflexivity|].
  exact (Empty_rec (Rlt_irrefl _ h)).
Qed.

Lemma gamma_C_head_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : gamma_C_head s = Build_C (euler_re_head s hs).1 (euler_im_head s hs).1.
Proof.
  unfold gamma_C_head. destruct (Rle_lt_dec (Re s) 0) as [l | h].
  - exact (Empty_rec (Rlt_not_le _ _ hs l)).
  - destruct (path_ishprop h hs). reflexivity.
Qed.

Definition gamma_C_tail `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) : C
  := Build_C (euler_re_tail s).1 (euler_im_tail s).1.

Example gamma_C_tail_Re `{lem : ExcludedMiddle} `{ua : Univalence} (s : C)
  : Re (gamma_C_tail s) = (euler_re_tail s).1 := idpath.

Lemma gamma_C_ext_split `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : gamma_C_ext s = gamma_C_head s + gamma_C_tail s.
Proof. rewrite (gamma_C_ext_eq s hs), (gamma_C_head_eq s hs). apply path_C; reflexivity. Qed.

(** [Γ'], [0] where [Re s ≤ 0]. *)
Definition gamma_C_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) : C
  := match Rle_lt_dec (Re s) 0 with
     | inl _ => 0
     | inr h => (euler_log_head s h).1 + (euler_log_tail s).1
     end.

Example gamma_C_deriv_zero `{lem : ExcludedMiddle} `{ua : Univalence} : gamma_C_deriv 0 = 0.
Proof.
  unfold gamma_C_deriv. destruct (Rle_lt_dec (Re 0) 0) as [l | h]; [reflexivity|].
  exact (Empty_rec (Rlt_irrefl _ h)).
Qed.

Lemma gamma_C_deriv_eq `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : gamma_C_deriv s = (euler_log_head s hs).1 + (euler_log_tail s).1.
Proof.
  unfold gamma_C_deriv. destruct (Rle_lt_dec (Re s) 0) as [l | h].
  - exact (Empty_rec (Rlt_not_le _ _ hs l)).
  - destruct (path_ishprop h hs). reflexivity.
Qed.

(** * 3. The derivative *)

(** [Re (s + h) > 0] when [|h| < Re s]. *)
Lemma Re_plus_pos `{lem : ExcludedMiddle} `{ua : Univalence} (s h : C) (hh : Cmod h < Re s)
  : 0 < Re (s + h).
Proof.
  pose proof (Rabs_Re_le h). pose proof (Rabs_opp_le (Re h)). cbn. linarith.
Qed.

Lemma gamma_C_head_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (hs : 0 < Re s) : C_derivable_pt_lim gamma_C_head s (euler_log_head s hs).1.
Proof.
  destruct (quarter_below (Re s) hs) as [e [he e4]].
  assert (pa : 0 < Re s + - (e + e + e + e)) by linarith.
  set (K := 2 * (/ e * / e)).
  refine (C_derivable_improper_left euler_C euler_log_C gamma_C_head _ s 0 1 (e + e)
            (K * (euler_head _ pa).1) Rlt_0_1 _
            (fun t => K * euler_integrand (Re s + - (e + e + e + e)) t) _ (euler_log_head s hs).2
            (improper_left_scal K _ 0 1 _ (euler_head _ pa).2) _).
  - linarith.
  - intros h hh. assert (p : 0 < Re (s + h)) by (apply Re_plus_pos; linarith).
    rewrite (gamma_C_head_eq (s + h) p). exact (euler_head_C (s + h) p).
  - intros h t hh h1 h2. refine (Rle_trans _ _ _ (euler_C_increment_le s h t) _).
    apply Rmult_le_compat_l; [exact (Rmult_le_pos _ _ (Cmod_nonneg h) (Cmod_nonneg h))|].
    exact (euler_head_dominated (Re s) e (Cmod h) t he (Cmod_nonneg h) (inl hh) h1 h2).
Qed.

Lemma gamma_C_tail_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) : C_derivable_pt_lim gamma_C_tail s (euler_log_tail s).1.
Proof.
  refine (C_derivable_improper_from euler_C euler_log_C gamma_C_tail _ s 1 1
            (2 * (euler_tail (Re s + 3)).1) Rlt_0_1
            (fun t => 2 * euler_integrand (Re s + 3) t) (fun h _ => euler_tail_C (s + h))
            (euler_log_tail s).2 (improper_from_scal 2 _ 1 _ (euler_tail (Re s + 3)).2) _).
  intros h t hh h1. refine (Rle_trans _ _ _ (euler_C_increment_le s h t) _).
  apply Rmult_le_compat_l; [exact (Rmult_le_pos _ _ (Cmod_nonneg h) (Cmod_nonneg h))|].
  exact (euler_tail_dominated (Re s) (Cmod h) t (Cmod_nonneg h) (inl hh) h1).
Qed.

(** Lemma 19: [Γ] has the derivative [Γ' s] at each [s] with [Re s > 0]. *)
Theorem gamma_C_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (s : C) (hs : 0 < Re s) : C_derivable_pt_lim gamma_C_ext s (gamma_C_deriv s).
Proof.
  rewrite (gamma_C_deriv_eq s hs).
  refine (C_derivable_pt_lim_ball (fun w => gamma_C_head w + gamma_C_tail w) gamma_C_ext s _
            (Re s) hs _
            (C_derivable_pt_lim_plus _ _ s _ _ (gamma_C_head_derivable s hs)
               (gamma_C_tail_derivable s))).
  intros u hu. symmetry. apply gamma_C_ext_split.
  pose proof (Rabs_Re_le (u + - s)). pose proof (Rabs_opp_le (Re (u + - s))).
  cbn in *. linarith.
Qed.

Theorem gamma_C_holomorphic `{lem : ExcludedMiddle} `{ua : Univalence}
  : holomorphic_on (fun s => 0 < Re s) gamma_C_ext gamma_C_deriv.
Proof. exact (fun s hs => gamma_C_derivable s hs). Qed.

(** Lemma 20: [Γ (s + 1) = s Γ s] for the total map. *)
Lemma gamma_C_ext_succ `{lem : ExcludedMiddle} `{ua : Univalence} (s : C) (hs : 0 < Re s)
  : gamma_C_ext (s + 1) = s * gamma_C_ext s.
Proof.
  assert (hs1 : 0 < Re (s + 1)) by (cbn; pose proof Rlt_0_1; linarith).
  rewrite (gamma_C_ext_eq _ hs1), (gamma_C_ext_eq _ hs). exact (gamma_C_succ s hs hs1).
Qed.
