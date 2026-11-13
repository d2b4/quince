(** The Beta function as a Wallis integral, under [ExcludedMiddle]:
    for real [p, q > 0],
    [B (p, q) = 2 ∫₀^(π/2) cos^(2p-1) θ sin^(2q-1) θ dθ]. The integral is
    improper at both ends and is split at [θ = π/4]. On [(0, π/4]],
    [x = sin² θ] carries [cos^(2p-1) θ sin^(2q-1) θ dθ] to half of
    [x^(q-1) (1 - x)^(p-1) dx] on [(0, 1/2]], so the piece at [0] is half
    the head of [BetaReal] at [q, p]. On [[π/4, π/2)], [x = cos² θ],
    decreasing, carries it to half of [x^(p-1) (1 - x)^(q-1) dx] on
    [(0, 1/2]], so the piece at [π/2] is half the head at [p, q]. Their
    sum is half of [B (p, q)]. Each substitution is made on closed
    intervals inside [(0, π/2)], by [SubstitutionOn], and the limits are
    passed through it; [sin² θ ≤ θ²] and [cos² θ ≤ (π/2 - θ)²] carry the
    ends.

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book site's
    PDF), Note B.10, p. 747: the third of the three integrals given
    there for [B (p, q)], "known as a Wallis integral", for real
    [p, q > 0] where the note has complex [p, q] with positive real
    parts. The integral to [π/2] is stated as its two pieces, as
    [BetaHalfLine] states the one to [∞].

    Contents:
    1. The integrand and the trigonometric facts
    2. The piece at 0
    3. The piece at π/2
    4. The theorem

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations OrderedSquares.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities MinMax Abs.
From Quince.Analysis Require Import Rpower Continuity Derivatives Integral IntegralContinuous
  IntegralLinear ImproperLeft ImproperRight ImproperPower BetaReal SubstitutionOn TrigSeries
  TrigDerivative TrigIdentities CosZero TrigBounds Pi Tan.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. The integrand and the trigonometric facts *)

(** [cos^(2p-1) θ sin^(2q-1) θ]. *)
Definition wallis (p q t : R) : R := Rpower (cos t) (2 * p - 1) * Rpower (sin t) (2 * q - 1).

(** At [p = q = 1/2] the integrand is [1]. *)
Example wallis_half_half (t : R) : wallis (/ 2) (/ 2) t = 1.
Proof.
  assert (e : 2 * / 2 - 1 = (0 : R)) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
  unfold wallis. rewrite e, !Rpower_O. exact (Rmult_1_l _).
Qed.

Section Wallis.

  Context `{ExcludedMiddle}.

Lemma sin_cos_pos (t : R) (h0 : 0 < t) (h1 : t < pi / 2) : (0 < sin t) * (0 < cos t).
Proof.
  destruct pi_half_bounds as [a b].
  exact (sin_pos_02 t h0 ltac:(linarith), cos_pos_pi_half t ltac:(linarith) h1).
Qed.

Lemma continuity_wallis (p q t : R) (h0 : 0 < t) (h1 : t < pi / 2)
  : continuity_pt (wallis p q) t.
Proof.
  destruct (sin_cos_pos t h0 h1) as [s c].
  refine (continuity_pt_mult _ _ t _ _).
  - exact (continuity_pt_comp cos (fun z => Rpower z _) t (continuity_pt_cos t)
             (continuity_Rpower _ _ c)).
  - exact (continuity_pt_comp sin (fun z => Rpower z _) t (continuity_pt_sin t)
             (continuity_Rpower _ _ s)).
Qed.

Lemma wallis_integrable (p q c b : R) (hc : 0 < c) (cb : c ≤ b) (hb : b < pi / 2)
  : Riemann_integrable (wallis p q) c b.
Proof.
  refine (continuity_implies_RiemannInt _ c b cb (fun y h1 h2 => _)).
  exact (continuity_wallis p q y ltac:(linarith) ltac:(linarith)).
Qed.

(** [cos²] decreases and [sin²] increases on [[0, π/2)]. *)
Lemma cos_sq_anti (x y : R) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < pi / 2)
  : cos y * cos y ≤ cos x * cos x.
Proof.
  destruct pi_half_bounds as [a b].
  assert (cy : 0 < cos y) by exact (cos_pos_pi_half y ltac:(linarith) hy).
  destruct (Rle_lt_dec y x) as [k | k].
  - assert (e : x = y) by exact (Rle_antisym _ _ xy k). rewrite e. exact (Rle_refl _).
  - exact (square_le _ _ (Rlt_le_incl _ _ cy)
             (Rlt_le_incl _ _ (cos_decreasing_02 x y hx k ltac:(linarith)))).
Qed.

Lemma sin_sq_mono (x y : R) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < pi / 2)
  : sin x * sin x ≤ sin y * sin y.
Proof.
  pose proof (cos_sq_anti x y hx xy hy) as k.
  pose proof (sin2_cos2 x) as ex. pose proof (sin2_cos2 y) as ey.
  linarith.
Qed.

Lemma pi_quarter_bounds : (0 < pi / 4) * (pi / 4 < pi / 2) * (pi / 2 - pi / 4 = pi / 4).
Proof.
  destruct pi_half_bounds as [a b].
  pose proof (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2) as p4.
  assert (e : pi / 4 = pi / 2 / 2).
  { field_paths. exact (Logic.conj (Rlt_Req_neq' _ Rlt_0_2) (Rlt_Req_neq' _ p4)). }
  rewrite e. refine ((_, _), _); [linarith | linarith |].
  field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Lemma sin_cos_quarter : sin (pi / 4) = cos (pi / 4).
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  pose proof tan_pi_quarter as t. unfold tan in t.
  refine (_ @ ap (fun w => w * cos (pi / 4)) t @ Rmult_1_l _).
  field_paths. exact (Rlt_Req_neq' _ (snd (sin_cos_pos _ a b))).
Qed.

Lemma sin_sq_quarter : sin (pi / 4) * sin (pi / 4) = / 2.
Proof.
  pose proof (sin2_cos2 (pi / 4)) as k. rewrite <- sin_cos_quarter in k.
  transitivity ((sin (pi / 4) * sin (pi / 4) + sin (pi / 4) * sin (pi / 4)) / 2).
  - field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
  - rewrite k. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Lemma cos_sq_quarter : cos (pi / 4) * cos (pi / 4) = / 2.
Proof.
  rewrite <- sin_cos_quarter. exact sin_sq_quarter.
Qed.

(** [x = sin² θ] carries half the Beta integrand at [q, p] to [wallis p q]. *)
Lemma wallis_sin_sq (p q t : R) (h0 : 0 < t) (h1 : t < pi / 2)
  : wallis p q t
    = / 2 * beta_integrand q p (sin t * sin t) * (cos t * sin t + sin t * cos t).
Proof.
  destruct (sin_cos_pos t h0 h1) as [s c].
  assert (e1 : 1 - sin t * sin t = cos t * cos t).
  { pose proof (sin2_cos2 t) as k. rewrite <- k. ring_paths. }
  unfold beta_integrand, wallis. rewrite e1, !Rpower_mult_base by assumption.
  transitivity (Rpower (cos t) (p - 1 + (p - 1) + 1) * Rpower (sin t) (q - 1 + (q - 1) + 1)
                * (/ 2 * 2)).
  { assert (e2 : / 2 * 2 = (1 : R)) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (ea : 2 * p - 1 = p - 1 + (p - 1) + 1) by ring_paths.
    assert (eb : 2 * q - 1 = q - 1 + (q - 1) + 1) by ring_paths.
    rewrite e2, ea, eb. ring_paths. }
  rewrite !Rpower_plus, !Rpower_1 by assumption. ring_paths.
Qed.

(** [x = cos² θ] carries half the Beta integrand at [p, q] to [- wallis p q]. *)
Lemma wallis_cos_sq (p q t : R) (h0 : 0 < t) (h1 : t < pi / 2)
  : - wallis p q t
    = / 2 * beta_integrand p q (cos t * cos t) * (- sin t * cos t + cos t * - sin t).
Proof.
  destruct (sin_cos_pos t h0 h1) as [s c].
  assert (e1 : 1 - cos t * cos t = sin t * sin t).
  { pose proof (sin2_cos2 t) as k. rewrite <- k. ring_paths. }
  unfold beta_integrand, wallis. rewrite e1, !Rpower_mult_base by assumption.
  transitivity (- (Rpower (cos t) (p - 1 + (p - 1) + 1) * Rpower (sin t) (q - 1 + (q - 1) + 1)
                   * (/ 2 * 2))).
  { assert (e2 : / 2 * 2 = (1 : R)) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    assert (ea : 2 * p - 1 = p - 1 + (p - 1) + 1) by ring_paths.
    assert (eb : 2 * q - 1 = q - 1 + (q - 1) + 1) by ring_paths.
    rewrite e2, ea, eb. ring_paths. }
  rewrite !Rpower_plus, !Rpower_1 by assumption. ring_paths.
Qed.

(** Where the substitutions land: [sin² θ] in [(0, 1/2]] on [(0, π/4]],
    [cos² θ] in [(0, 1/2]] on [[π/4, π/2)]. *)
Lemma sin_sq_range (c : R) (hc : 0 < c) (c4 : c ≤ pi / 4)
  : (0 < sin c * sin c) * (sin c * sin c ≤ / 2).
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  pose proof (fst (sin_cos_pos c hc ltac:(linarith))) as sc.
  refine (Rmult_lt_0_compat _ _ sc sc, _).
  rewrite <- sin_sq_quarter. exact (sin_sq_mono c (pi / 4) ltac:(linarith) c4 b).
Qed.

Lemma cos_sq_range (b : R) (b4 : pi / 4 ≤ b) (hb : b < pi / 2)
  : (0 < cos b * cos b) * (cos b * cos b ≤ / 2).
Proof.
  destruct pi_quarter_bounds as [[a _] _].
  pose proof (snd (sin_cos_pos b ltac:(linarith) hb)) as cb.
  refine (Rmult_lt_0_compat _ _ cb cb, _).
  rewrite <- cos_sq_quarter. exact (cos_sq_anti (pi / 4) b ltac:(linarith) b4 hb).
Qed.

(** Half a head of [BetaReal]. *)
Lemma half_head (p q : R) (hp : 0 < p)
  : is_improper_left (fun x => / 2 * beta_integrand p q x) 0 (/ 2) (/ 2 * (beta_head p q hp).1).
Proof. exact (improper_left_scal (/ 2) _ 0 (/ 2) _ (beta_head p q hp).2). Qed.

Lemma half_integrable (p q c b : R) (hc : 0 < c) (cb : c ≤ b) (hb : b < 1)
  : Riemann_integrable (fun x => / 2 * beta_integrand p q x) c b.
Proof. exact (Riemann_integrable_scal (/ 2) _ c b (beta_integrable p q c b hc cb hb)). Qed.

(** * 2. The piece at 0 *)

(** [∫_c^(π/4) wallis p q = ∫_(sin² c)^(1/2) (1/2) x^(q-1) (1 - x)^(p-1) dx]. *)
Lemma wallis_subst_left (p q c : R) (hc : 0 < c) (c4 : c ≤ pi / 4)
  (pr : Riemann_integrable (wallis p q) c (pi / 4))
  (qr : Riemann_integrable (fun x => / 2 * beta_integrand q p x) (sin c * sin c) (/ 2))
  : RiemannInt (wallis p q) c (pi / 4) pr
    = RiemannInt (fun x => / 2 * beta_integrand q p x) (sin c * sin c) (/ 2) qr.
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  destruct (sin_cos_pos c hc ltac:(linarith)) as [sc _].
  destruct (sin_sq_range c hc c4) as [s2 hhalf].
  assert (h21 : / 2 < (1 : R)) by linarith.
  refine (RiemannInt_subst_on (fun x => / 2 * beta_integrand q p x) (fun t => sin t * sin t)
            (fun t => cos t * sin t + sin t * cos t) (wallis p q) c (pi / 4) (sin c * sin c) (/ 2)
            hhalf _ _ _ _ _ c4 (sin c * sin c) (/ 2) idpath sin_sq_quarter hhalf pr qr).
  - intros x h1 h3. refine (continuity_pt_mult _ _ x (continuity_pt_const _ x) _).
    refine (continuity_beta_integrand q p x _ _); linarith.
  - intros t h1 h3.
    exact (derivable_pt_lim_mult sin sin t _ _ (derivable_pt_lim_sin t) (derivable_pt_lim_sin t)).
  - intros t h1 h3. exact (sin_sq_mono c t ltac:(linarith) h1 ltac:(linarith)).
  - intros t h1 h3. rewrite <- sin_sq_quarter. exact (sin_sq_mono t (pi / 4) ltac:(linarith) h3 b).
  - intros t h1 h3. exact (wallis_sin_sq p q t ltac:(linarith) ltac:(linarith)).
Qed.

(** [∫₀^(π/4) cos^(2p-1) θ sin^(2q-1) θ dθ] is half the head at [q, p]. *)
Theorem wallis_left (p q : R) (hq : 0 < q)
  : is_improper_left (wallis p q) 0 (pi / 4) (/ 2 * (beta_head q p hq).1).
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  split.
  - intros c hc c4. exact (wallis_integrable p q c (pi / 4) hc c4 b).
  - intros eps he.
    pose proof (snd (half_head q p hq) eps he) as m.
    strip_truncations. destruct m as [d [hd hcl]].
    pose proof (Rmin_pos _ _ Rlt_0_1 a) as hm.
    refine (tr (Rmin d (Rmin 1 (pi / 4)); (Rmin_pos _ _ hd hm, fun c pr h0 h1 => _))).
    pose proof (Rmin_l d (Rmin 1 (pi / 4))) as m1. pose proof (Rmin_r d (Rmin 1 (pi / 4))) as m2.
    pose proof (Rmin_l 1 (pi / 4)) as m3. pose proof (Rmin_r 1 (pi / 4)) as m4.
    assert (c4 : c ≤ pi / 4) by linarith.
    destruct (sin_sq_range c h0 c4) as [s2 hhalf].
    pose proof (fst (sin_cos_pos c h0 ltac:(linarith))) as sc.
    (* [sin² c ≤ c² ≤ c < d]. *)
    assert (hsq : sin c * sin c ≤ c * c)
      by exact (square_le _ _ (Rlt_le_incl _ _ sc) (sin_le_id c (Rlt_le_incl _ _ h0))).
    assert (hcc : c * c ≤ c * 1)
      by exact (Rmult_le_compat_l c c 1 (Rlt_le_incl _ _ h0) ltac:(linarith)).
    rewrite (wallis_subst_left p q c h0 c4 pr (half_integrable q p _ _ s2 hhalf ltac:(linarith))).
    exact (hcl _ _ s2 ltac:(linarith)).
Qed.

(** * 3. The piece at π/2 *)

(** [∫_(π/4)^b wallis p q = ∫_(cos² b)^(1/2) (1/2) x^(p-1) (1 - x)^(q-1) dx]. *)
Lemma wallis_subst_right (p q b : R) (b4 : pi / 4 ≤ b) (hb : b < pi / 2)
  (pr : Riemann_integrable (wallis p q) (pi / 4) b)
  (qr : Riemann_integrable (fun x => / 2 * beta_integrand p q x) (cos b * cos b) (/ 2))
  : RiemannInt (wallis p q) (pi / 4) b pr
    = RiemannInt (fun x => / 2 * beta_integrand p q x) (cos b * cos b) (/ 2) qr.
Proof.
  destruct pi_quarter_bounds as [[a a2] _].
  destruct (cos_sq_range b b4 hb) as [c2 hhalf].
  assert (h21 : / 2 < (1 : R)) by linarith.
  assert (pn : Riemann_integrable (fun t => - wallis p q t) (pi / 4) b).
  { refine (continuity_implies_RiemannInt _ _ b b4 (fun y h1 h2 => _)).
    exact (continuity_pt_opp _ y (continuity_wallis p q y ltac:(linarith) ltac:(linarith))). }
  pose proof (RiemannInt_subst_on_rev (fun x => / 2 * beta_integrand p q x)
                (fun t => cos t * cos t) (fun t => - sin t * cos t + cos t * - sin t)
                (fun t => - wallis p q t) (pi / 4) b (cos b * cos b) (/ 2) hhalf
                (fun x h1 h3 => continuity_pt_mult _ _ x (continuity_pt_const _ x)
                                  (continuity_beta_integrand p q x ltac:(linarith) ltac:(linarith)))
                (fun t h1 h3 => derivable_pt_lim_mult cos cos t _ _ (derivable_pt_lim_cos t)
                                  (derivable_pt_lim_cos t))
                (fun t h1 h3 => cos_sq_anti t b ltac:(linarith) h3 hb)
                (fun t h1 h3 => Rle_rewrite_r cos_sq_quarter
                                  (cos_sq_anti (pi / 4) t ltac:(linarith) h1 ltac:(linarith)))
                (fun t h1 h3 => wallis_cos_sq p q t ltac:(linarith) ltac:(linarith))
                b4 (/ 2) (cos b * cos b) cos_sq_quarter idpath hhalf pn qr) as e.
  rewrite (RiemannInt_opp (wallis p q) (pi / 4) b pr pn) in e.
  rewrite <- (Ropp_involutive (RiemannInt (wallis p q) (pi / 4) b pr)), e.
  exact (Ropp_involutive _).
Qed.

(** [∫_(π/4)^(π/2) cos^(2p-1) θ sin^(2q-1) θ dθ] is half the head at [p, q]. *)
Theorem wallis_right (p q : R) (hp : 0 < p)
  : is_improper_right (wallis p q) (pi / 4) (pi / 2) (/ 2 * (beta_head p q hp).1).
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  split.
  - intros c h1 h2. exact (wallis_integrable p q (pi / 4) c a h1 h2).
  - intros eps he.
    pose proof (snd (half_head p q hp) eps he) as m.
    strip_truncations. destruct m as [d [hd hcl]].
    pose proof (Rmin_pos _ _ Rlt_0_1 a) as hm.
    refine (tr (Rmin d (Rmin 1 (pi / 4)); (Rmin_pos _ _ hd hm, fun c pr h0 h1 => _))).
    pose proof (Rmin_l d (Rmin 1 (pi / 4))) as m1. pose proof (Rmin_r d (Rmin 1 (pi / 4))) as m2.
    pose proof (Rmin_l 1 (pi / 4)) as m3. pose proof (Rmin_r 1 (pi / 4)) as m4.
    assert (c4 : pi / 4 ≤ c) by linarith.
    destruct (cos_sq_range c c4 h1) as [c2 hhalf].
    (* [cos² c ≤ (π/2 - c)² ≤ π/2 - c < d], as [cos] is 1-Lipschitz. *)
    pose proof (cos_lipschitz c (pi / 2)) as k.
    assert (e0 : cos c - cos (pi / 2) = cos c) by (rewrite cos_pi_half; ring_paths).
    rewrite e0, (Rabs_left1 (c - pi / 2) ltac:(linarith)) in k.
    pose proof (Rle_trans _ _ _ (Rle_abs _) k) as k2.
    pose proof (square_le _ _ (Rlt_le_incl _ _ (snd (sin_cos_pos c ltac:(linarith) h1))) k2)
      as hsq.
    assert (hcc : (- (c - pi / 2)) * (- (c - pi / 2)) ≤ (- (c - pi / 2)) * 1)
      by exact (Rmult_le_compat_l (- (c - pi / 2)) (- (c - pi / 2)) 1
                  ltac:(linarith) ltac:(linarith)).
    rewrite (wallis_subst_right p q c c4 h1 pr (half_integrable p q _ _ c2 hhalf ltac:(linarith))).
    exact (hcl _ _ c2 ltac:(linarith)).
Qed.

(** * 4. The theorem *)

(** [B (p, q) = 2 ∫₀^(π/2) cos^(2p-1) θ sin^(2q-1) θ dθ]: both pieces
    exist, and any values of them add up to half of [B (p, q)]. *)
Theorem beta_wallis (p q : R) (hp : 0 < p) (hq : 0 < q) (l m : R)
  (hl : is_improper_left (wallis p q) 0 (pi / 4) l)
  (hm : is_improper_right (wallis p q) (pi / 4) (pi / 2) m)
  : beta p q hp hq = 2 * (l + m).
Proof.
  destruct pi_quarter_bounds as [[a b] _].
  rewrite (improper_left_unique _ 0 (pi / 4) _ _ a hl (wallis_left p q hq)),
    (improper_right_unique _ (pi / 4) (pi / 2) _ _ b hm (wallis_right p q hp)), beta_unfold.
  field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

End Wallis.
