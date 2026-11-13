(** The Beta function as an integral over the half-line, under
    [ExcludedMiddle]: for real [p, q > 0],
    [B (p, q) = ∫₀^∞ y^(p-1) / (1 + y)^(p+q) dy]. The integral is
    split at [y = 1]. On [(0, 1]], [t = y / (1 + y)] carries
    [y^(p-1) (1 + y)^(-(p+q)) dy] to [t^(p-1) (1 - t)^(q-1) dt] on
    [(0, 1/2]], the first head of [BetaReal]. On [[1, ∞)], [y = 1 / u]
    carries the integrand to [u^(q-1) (1 + u)^(-(q+p)) du] on [(0, 1]],
    so the piece to infinity is the piece at [0] with [p] and [q]
    exchanged, which is the second head. Each substitution is made on
    closed intervals inside [(0, ∞)], by [SubstitutionOn], and the
    limits are passed through it.

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book site's
    PDF), Note B.10, p. 747: the second of the three integrals given
    there for [B (p, q)], for real [p, q > 0] where the note has complex
    [p, q] with positive real parts. The third, the Wallis form, is not
    proved here.

    Contents:
    1. The integrand and the substitutions
    2. The piece at 0
    3. The piece to infinity
    4. The theorem

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Analysis Require Import Exp Ln Rpower Continuity Derivatives ChainRule Reciprocal
  Integral IntegralContinuous IntegralLinear Improper ImproperLeft ImproperPower BetaReal
  SubstitutionOn.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The integrand and the substitutions *)

(** [y^(p-1) (1 + y)^(-(p+q))]. *)
Definition beta_line (p q y : R) : R := Rpower y (p - 1) * Rpower (1 + y) (- (p + q)).

Example beta_line_one (p q : R) : beta_line p q 1 = Rpower 2 (- (p + q)).
Proof.
  unfold beta_line. rewrite (Rpower_base_1 (p - 1)).
  refine (Rmult_1_l _ @ ap (fun z => Rpower z _) _). ring_paths.
Qed.

Lemma Rpower_Rinv (x s : R) (hx : 0 < x) : Rpower (/ x) s = Rpower x (- s).
Proof. unfold Rpower. rewrite (ln_Rinv x hx). apply ap. ring_paths. Qed.

Lemma Rinv_Rpower (x : R) (hx : 0 < x) : / x = Rpower x (- 1).
Proof. rewrite <- (Rpower_Rinv x 1 hx). exact (Rpower_1 _ (Rinv_pos x hx))^. Qed.

Lemma continuity_beta_line (p q y : R) (hy : 0 < y) : continuity_pt (beta_line p q) y.
Proof.
  refine (continuity_pt_mult _ _ y (continuity_Rpower (p - 1) y hy) _).
  refine (continuity_pt_comp (fun z => 1 + z) (fun z => Rpower z (- (p + q))) y
            (continuity_pt_plus _ _ y (continuity_pt_const 1 y) (continuity_pt_id y)) _).
  refine (continuity_Rpower _ _ _). linarith.
Qed.

Section HalfLine.

  Context `{ExcludedMiddle}.

Lemma beta_line_integrable (p q c b : R) (hc : 0 < c) (cb : c ≤ b)
  : Riemann_integrable (beta_line p q) c b.
Proof.
  refine (continuity_implies_RiemannInt _ c b cb (fun y h1 h2 => _)).
  exact (continuity_beta_line p q y (Rlt_le_trans _ _ _ hc h1)).
Qed.

(** The derivative of [y / (1 + y)], as the quotient rule gives it. *)
Definition frac_deriv (y : R) : R := (1 * (1 + y) - y * (0 + 1)) / ((1 + y) * (1 + y)).

Example frac_deriv_zero : frac_deriv 0 = 1.
Proof. unfold frac_deriv. field_paths. exact (Rlt_Req_neq' _ Rlt_0_1). Qed.

Lemma derivable_frac (y : R) (hy : 0 ≤ y)
  : derivable_pt_lim (fun z => z / (1 + z)) y (frac_deriv y).
Proof.
  refine (derivable_pt_lim_div (fun z => z) (fun z => 1 + z) y 1 (0 + 1) _
            (derivable_pt_lim_id y)
            (derivable_pt_lim_plus _ _ y 0 1 (derivable_pt_lim_const 1 y) (derivable_pt_lim_id y))).
  intro e. linarith.
Qed.

(** [t = y / (1 + y)] carries the Beta integrand to [beta_line]. *)
Lemma beta_line_frac (p q y : R) (hy : 0 < y)
  : beta_line p q y = beta_integrand p q (y / (1 + y)) * frac_deriv y.
Proof.
  assert (hu : 0 < 1 + y) by linarith.
  assert (e1 : 1 - y / (1 + y) = / (1 + y)).
  { field_paths. exact (Rlt_Req_neq' _ hu). }
  assert (e2 : frac_deriv y = / (1 + y) * / (1 + y)).
  { unfold frac_deriv. field_paths. exact (Rlt_Req_neq' _ hu). }
  unfold beta_integrand, beta_line. rewrite e1, e2.
  rewrite (Rpower_mult_base y (/ (1 + y)) (p - 1) hy (Rinv_pos _ hu)).
  rewrite !(Rpower_Rinv (1 + y) _ hu), (Rinv_Rpower (1 + y) hu).
  unfold Rpower. rewrite <- !exp_plus. apply ap. ring_paths.
Qed.

(** [y = 1 / u] carries [beta_line q p] to [beta_line p q]. *)
Lemma beta_line_inv (p q y : R) (hy : 0 < y)
  : beta_line p q y = - (beta_line q p (/ y) * (- 1 / (y * y))).
Proof.
  assert (hu : 0 < 1 + y) by linarith.
  assert (e1 : 1 + / y = (1 + y) * / y).
  { field_paths. exact (Rlt_Req_neq' _ hy). }
  assert (e2 : - (- 1 / (y * y)) = / y * / y).
  { field_paths. exact (Rlt_Req_neq' _ hy). }
  unfold beta_line. rewrite e1, (Rpower_mult_base (1 + y) (/ y) _ hu (Rinv_pos _ hy)).
  transitivity (Rpower (/ y) (q - 1) * (Rpower (1 + y) (- (q + p)) * Rpower (/ y) (- (q + p)))
                * (- (- 1 / (y * y)))); [| ring_paths].
  rewrite e2, !(Rpower_Rinv y _ hy), (Rinv_Rpower y hy).
  unfold Rpower. rewrite <- !exp_plus. apply ap. ring_paths.
Qed.

(** * 2. The piece at 0 *)

Lemma frac_mono (c t : R) (hc : 0 ≤ c) (ct : c ≤ t) : c / (1 + c) ≤ t / (1 + t).
Proof.
  assert (h1 : 0 < 1 + c) by linarith. assert (h2 : 0 < 1 + t) by linarith.
  assert (e : t / (1 + t) - c / (1 + c) = (t - c) * (/ (1 + t) * / (1 + c))).
  { field_paths. split; [exact (Rlt_Req_neq' _ h1) | exact (Rlt_Req_neq' _ h2)]. }
  assert (h : 0 ≤ (t - c) * (/ (1 + t) * / (1 + c))).
  { refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rinv_pos _ h2)
                                                   (Rinv_pos _ h1)))).
    linarith. }
  rewrite <- e in h. linarith.
Qed.

Lemma frac_lt (c : R) (hc : 0 < c) : c / (1 + c) < c.
Proof.
  assert (h1 : 0 < 1 + c) by linarith.
  assert (e : c - c / (1 + c) = c * c * / (1 + c)).
  { field_paths. exact (Rlt_Req_neq' _ h1). }
  assert (h : 0 < c * c * / (1 + c))
    by exact (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hc hc) (Rinv_pos _ h1)).
  rewrite <- e in h. linarith.
Qed.

Lemma frac_at_one : 1 / (1 + 1) = / 2.
Proof. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). Qed.

(** [∫_c^1 beta_line p q = ∫_{c/(1+c)}^{1/2} beta_integrand p q]. *)
Lemma beta_line_subst_left (p q c : R) (hc : 0 < c) (c1 : c ≤ 1)
  (pr : Riemann_integrable (beta_line p q) c 1)
  (qr : Riemann_integrable (beta_integrand p q) (c / (1 + c)) (/ 2))
  : RiemannInt (beta_line p q) c 1 pr = RiemannInt (beta_integrand p q) (c / (1 + c)) (/ 2) qr.
Proof.
  assert (hhalf : c / (1 + c) ≤ / 2).
  { rewrite <- frac_at_one. exact (frac_mono c 1 (Rlt_le_incl _ _ hc) c1). }
  pose proof (Rdiv_pos c (1 + c) hc ltac:(linarith)) as hpos.
  refine (RiemannInt_subst_on (beta_integrand p q) (fun y => y / (1 + y)) frac_deriv
            (beta_line p q) c 1 (c / (1 + c)) (/ 2) hhalf _ _ _ _ _ c1 (c / (1 + c)) (/ 2)
            idpath frac_at_one hhalf pr qr).
  - intros t h1 h2. refine (continuity_beta_integrand p q t ltac:(linarith) _). linarith.
  - intros t h1 h2. exact (derivable_frac t ltac:(linarith)).
  - intros t h1 h2. exact (frac_mono c t (Rlt_le_incl _ _ hc) h1).
  - intros t h1 h2. rewrite <- frac_at_one. exact (frac_mono t 1 ltac:(linarith) h2).
  - intros t h1 h2. exact (beta_line_frac p q t ltac:(linarith)).
Qed.

(** [∫₀¹ y^(p-1) (1 + y)^(-(p+q)) dy] is the first head of [B (p, q)]. *)
Theorem beta_line_left (p q : R) (hp : 0 < p)
  : is_improper_left (beta_line p q) 0 1 (beta_head p q hp).1.
Proof.
  split.
  - intros c hc c1. exact (beta_line_integrable p q c 1 hc c1).
  - intros eps he.
    pose proof (snd (beta_head p q hp).2 eps he) as m.
    strip_truncations. destruct m as [d [hd hcl]].
    refine (tr (Rmin d 1; (Rmin_pos _ _ hd Rlt_0_1, fun c pr h0 h1 => _))).
    pose proof (Rmin_l d 1) as hm1. pose proof (Rmin_r d 1) as hm2.
    assert (c1 : c ≤ 1) by linarith.
    assert (hhalf : c / (1 + c) ≤ / 2).
    { rewrite <- frac_at_one. exact (frac_mono c 1 (Rlt_le_incl _ _ h0) c1). }
    pose proof (Rdiv_pos c (1 + c) h0 ltac:(linarith)) as hpos.
    pose proof (frac_lt c h0) as hlt.
    rewrite (beta_line_subst_left p q c h0 c1 pr
               (beta_integrable p q _ _ hpos hhalf ltac:(linarith))).
    exact (hcl _ _ hpos ltac:(linarith)).
Qed.

(** * 3. The piece to infinity *)

Lemma inv_le (x y : R) (hx : 0 < x) (xy : x ≤ y) : / y ≤ / x.
Proof.
  assert (hy : 0 < y) by linarith.
  assert (e : / x - / y = (y - x) * (/ x * / y)).
  { field_paths. split; first [exact (Rlt_Req_neq' _ hx) | exact (Rlt_Req_neq' _ hy)]. }
  assert (h : 0 ≤ (y - x) * (/ x * / y)).
  { refine (Rmult_le_pos _ _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rinv_pos _ hx)
                                                   (Rinv_pos _ hy)))).
    linarith. }
  rewrite <- e in h. linarith.
Qed.

Lemma inv_lt_of (b d : R) (hd : 0 < d) (hb : / d < b) : / b < d.
Proof.
  pose proof (Rinv_pos d hd) as hid.
  assert (hb0 : 0 < b) by linarith.
  assert (e : d - / b = d * (b - / d) * / b).
  { field_paths. split; first [exact (Rlt_Req_neq' _ hd) | exact (Rlt_Req_neq' _ hb0)]. }
  assert (h : 0 < d * (b - / d) * / b).
  { refine (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hd _) (Rinv_pos _ hb0)). linarith. }
  rewrite <- e in h. linarith.
Qed.

Lemma inv_one : / 1 = (1 : R).
Proof. field_paths. exact (Rlt_Req_neq' _ Rlt_0_1). Qed.

(** [∫_1^b beta_line p q = ∫_{1/b}^1 beta_line q p], by [y = 1 / u]. *)
Lemma beta_line_subst_right (p q b : R) (b1 : 1 ≤ b)
  (pr : Riemann_integrable (beta_line p q) 1 b)
  (qr : Riemann_integrable (beta_line q p) (/ b) 1)
  : RiemannInt (beta_line p q) 1 b pr = RiemannInt (beta_line q p) (/ b) 1 qr.
Proof.
  pose proof Rlt_0_1 as h01.
  assert (hb0 : 0 < b) by linarith.
  assert (hib : / b ≤ 1) by (rewrite <- inv_one; exact (inv_le 1 b h01 b1)).
  assert (pn : Riemann_integrable (fun y => - beta_line p q y) 1 b).
  { refine (continuity_implies_RiemannInt _ 1 b b1 (fun y h1 h2 => _)).
    exact (continuity_pt_opp _ y (continuity_beta_line p q y ltac:(linarith))). }
  assert (hphi : forall t, 1 ≤ t -> t ≤ b -> derivable_pt_lim (fun y => / y) t (- 1 / (t * t))).
  { intros t h1 h2.
    exact (derivable_pt_lim_inv (fun z => z) t 1 ltac:(intro e; linarith) (derivable_pt_lim_id t)). }
  assert (hd : forall t, 1 ≤ t -> t ≤ b -> / t ≤ 1).
  { intros t h1 h2. rewrite <- inv_one. exact (inv_le 1 t h01 h1). }
  assert (hh : forall t, 1 ≤ t -> t ≤ b
                 -> - beta_line p q t = beta_line q p (/ t) * (- 1 / (t * t))).
  { intros t h1 h2. rewrite (beta_line_inv p q t ltac:(linarith)). ring_paths. }
  pose proof (RiemannInt_subst_on_rev (beta_line q p) (fun y => / y) (fun y => - 1 / (y * y))
                (fun y => - beta_line p q y) 1 b (/ b) 1 hib
                (fun t h1 h2 => continuity_beta_line q p t (Rlt_le_trans _ _ _ (Rinv_pos _ hb0) h1))
                hphi (fun t h1 h2 => inv_le t b ltac:(linarith) h2)
                hd hh b1 1 (/ b) inv_one idpath hib pn qr) as e.
  rewrite (RiemannInt_opp (beta_line p q) 1 b pr pn) in e.
  rewrite <- (Ropp_involutive (RiemannInt (beta_line p q) 1 b pr)), e.
  exact (Ropp_involutive _).
Qed.

(** [∫₁^∞ y^(p-1) (1 + y)^(-(p+q)) dy] is the second head of [B (p, q)]. *)
Theorem beta_line_right (p q : R) (hq : 0 < q)
  : is_improper_from (beta_line p q) 1 (beta_head q p hq).1.
Proof.
  split.
  - intros b hb. exact (beta_line_integrable p q 1 b Rlt_0_1 hb).
  - intros eps he.
    pose proof (snd (beta_line_left q p hq) eps he) as m.
    strip_truncations. destruct m as [d [hd hcl]].
    refine (tr (1 + / d; fun b pr hb => _)).
    pose proof (Rinv_pos d hd) as hid.
    assert (b1 : 1 ≤ b) by linarith.
    assert (hb0 : 0 < b) by linarith.
    assert (hib : / b ≤ 1) by (rewrite <- inv_one; exact (inv_le 1 b Rlt_0_1 b1)).
    pose proof (inv_lt_of b d hd ltac:(linarith)) as hlt.
    rewrite (beta_line_subst_right p q b b1 pr (beta_line_integrable q p _ _ (Rinv_pos _ hb0) hib)).
    exact (hcl _ _ (Rinv_pos _ hb0) ltac:(linarith)).
Qed.

(** * 4. The theorem *)

(** [B (p, q) = ∫₀^∞ y^(p-1) / (1 + y)^(p+q) dy]: both pieces exist,
    and any values of them add up to [B (p, q)]. *)
Theorem beta_half_line (p q : R) (hp : 0 < p) (hq : 0 < q) (l m : R)
  (hl : is_improper_left (beta_line p q) 0 1 l) (hm : is_improper_from (beta_line p q) 1 m)
  : beta p q hp hq = l + m.
Proof.
  rewrite (improper_left_unique _ 0 1 _ _ Rlt_0_1 hl (beta_line_left p q hp)),
    (improper_from_unique _ 1 _ _ hm (beta_line_right p q hq)).
  reflexivity.
Qed.

End HalfLine.
