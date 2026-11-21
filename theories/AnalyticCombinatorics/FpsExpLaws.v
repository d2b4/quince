(** The laws of the exponential and logarithmic series, each from the
    uniqueness lemmas of [FpsExp.v] and the chain rule. Over a decidable
    field of characteristic zero: [exp ∘ (a + b) = (exp ∘ a)(exp ∘ b)]
    for [a_0 = b_0 = 0] ([fps_exp_plus]), both sides solving
    [X' = (a' + b') X] with [X_0 = 1]; [exp^k = exp ∘ (k z)]
    ([fps_exp_npow]); and [exp ∘ lg = geom] ([fps_exp_lg]), both sides
    solving [X' = geom · X]. With [log (1 + h) := − lg ∘ (− h)]
    ([fps_log1p]), whose derivative is [h' / (1 + h)]
    ([fps_deriv_log1p], with [geom ∘ (− h)] the inverse of [1 + h] by
    [fps_geom_comp_neg_mult]), the book's two identities hold:
    [log (exp (z f)) = z f] ([fps_log_exp]) and
    [exp (log (1 + z f)) = 1 + z f] ([fps_exp_log]), and generally for
    every [h] with [h_0 = 0] ([fps_log1p_exp], [fps_exp_log1p]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, fourth
    paragraph ([log(exp(zf)) = zf], [exp(log(1 + zf)) = 1 + zf];
    rendered 2026-11-17), and docs/hints/30-analytic-combinatorics.md,
    Formal power series, lemma 22. Departure: the book's field is a
    decidable field of characteristic zero here, and its [log] of a
    series with constant term [1] is [fps_log1p] of the series minus
    [1].

    Contents:
    1. The inverse of [1 + h]
    2. The exponential of a sum, and powers
    3. Logarithm and exponential
    4. Examples over the rationals

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool Spaces.Int.
From Quince.Hierarchy Require Import Notations Monoid Ring Field Power OrderedRing
  CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsField.
From Quince.Algebra Require Import RingHom RationalsToField.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsCompose
  FpsComposeLaws FpsDeriv FpsDerivLaws FpsExp.

Local Open Scope hierarchy_scope.

Section Laws.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F} `{Funext}.

  Local Notation c := fps_coef.

  (** * 1. The inverse of [1 + h] *)

  Lemma fps_neg_head (h : fps F) (h0 : c h 0 = 0) : c (- h) 0 = 0.
  Proof. change (- c h 0 = 0). rewrite h0. cring_paths. Qed.

  Lemma fps_var_mult_head (f : fps F) : c (fps_var * f) 0 = 0.
  Proof. refine (fps_mult_zero _ _ @ _). exact (ring_mult_0_l _). Qed.

  (** [f ∘ 0 = f_0]. *)
  Lemma fps_comp_zero_r (f : fps F) : fps_comp f 0 = fps_const (c f 0).
  Proof.
    rewrite (fps_comp_head_tail f 0); [| reflexivity].
    rewrite ring_mult_0_l. exact (monoid_unit_r _).
  Qed.

  (** [geom ∘ (− h) · (1 + h) = 1] when [h_0 = 0]. *)
  Lemma fps_geom_comp_neg_mult (h : fps F) (h0 : c h 0 = 0)
    : fps_comp fps_geom (- h) * (1 + h) = 1.
  Proof.
    pose proof (fps_neg_head h h0) as nh0.
    assert (e : 1 + h = fps_comp (1 - fps_var) (- h)).
    { rewrite fps_comp_plus, (fps_comp_const 1),
        (ringhom_neg (fun f => fps_comp f (- h)) (IsRingHom0 := isringhom_fps_comp _ nh0)),
        (fps_comp_var_l _ nh0).
      change (fps_const 1) with (1 : fps F). cring_paths. }
    rewrite e, <- (fps_comp_mult _ nh0), fps_geom_mult_one_minus_var.
    exact (fps_comp_const 1 _).
  Qed.

  (** * 2. The exponential of a sum, and powers *)

  (** [exp ∘ (a + b) = (exp ∘ a)(exp ∘ b)] when [a_0 = b_0 = 0]. *)
  Theorem fps_exp_plus (a b : fps F) (a0 : c a 0 = 0) (b0 : c b 0 = 0)
    : fps_comp fps_exp (a + b) = fps_comp fps_exp a * fps_comp fps_exp b.
  Proof.
    assert (ab0 : c (a + b) 0 = 0).
    { change (c a 0 + c b 0 = 0). rewrite a0, b0. exact (monoid_unit_l _). }
    apply (fps_linear_ode_unique (fps_deriv a + fps_deriv b)).
    - rewrite (fps_deriv_comp _ _ ab0), fps_deriv_exp, fps_deriv_plus.
      set (X := fps_comp fps_exp (a + b)). set (da := fps_deriv a). set (db := fps_deriv b).
      cring_paths.
    - rewrite fps_deriv_mult, (fps_deriv_comp _ _ a0), (fps_deriv_comp _ _ b0), fps_deriv_exp.
      set (A := fps_comp fps_exp a). set (B := fps_comp fps_exp b).
      set (da := fps_deriv a). set (db := fps_deriv b).
      cring_paths.
    - rewrite fps_mult_zero, !fps_comp_head. exact (monoid_unit_l _)^.
  Qed.

  (** [exp^k = exp ∘ (k z)]. *)
  Theorem fps_exp_npow (k : nat)
    : npow fps_exp k = fps_comp fps_exp (of_nat k * fps_var).
  Proof.
    induction k as [| k IH].
    - change (1 = fps_comp fps_exp (0 * fps_var)).
      rewrite ring_mult_0_l, fps_comp_zero_r. reflexivity.
    - change (fps_exp * npow fps_exp k = fps_comp fps_exp ((1 + of_nat k) * fps_var)).
      assert (e : (1 + of_nat k) * fps_var = fps_var + of_nat k * (fps_var : fps F))
        by cring_paths.
      rewrite e, (fps_exp_plus fps_var _ idpath).
      + rewrite fps_comp_var_r, IH. reflexivity.
      + refine (fps_mult_zero _ _ @ _). exact (ring_mult_0_r _).
  Qed.

  (** [exp ∘ lg = geom]. *)
  Theorem fps_exp_lg : fps_comp fps_exp fps_lg = fps_geom.
  Proof.
    apply (fps_linear_ode_unique fps_geom).
    - rewrite (fps_deriv_comp fps_exp fps_lg idpath), fps_deriv_exp, fps_deriv_lg.
      set (X := fps_comp fps_exp fps_lg). cring_paths.
    - exact fps_deriv_geom.
    - exact (fps_comp_head _ _).
  Qed.

  (** * 3. Logarithm and exponential *)

  (** [log (1 + h) := − lg ∘ (− h)]. *)
  Definition fps_log1p (h : fps F) : fps F := - fps_comp fps_lg (- h).

  Lemma fps_log1p_head (h : fps F) : c (fps_log1p h) 0 = 0.
  Proof.
    change (- c (fps_comp fps_lg (- h)) 0 = 0). rewrite fps_comp_head.
    change (- 0 = (0 : F)). cring_paths.
  Qed.

  (** [(log (1 + h))' = geom ∘ (− h) · h'], that is, [h' / (1 + h)]. *)
  Lemma fps_deriv_log1p (h : fps F) (h0 : c h 0 = 0)
    : fps_deriv (fps_log1p h) = fps_comp fps_geom (- h) * fps_deriv h.
  Proof.
    unfold fps_log1p.
    rewrite fps_deriv_neg, (fps_deriv_comp _ _ (fps_neg_head h h0)), fps_deriv_lg,
      fps_deriv_neg.
    set (G := fps_comp fps_geom (- h)). set (dh := fps_deriv h). cring_paths.
  Qed.

  (** [log (exp ∘ u) = u] when [u_0 = 0]. *)
  Theorem fps_log1p_exp (u : fps F) (u0 : c u 0 = 0)
    : fps_log1p (fps_comp fps_exp u - 1) = u.
  Proof.
    set (E := fps_comp fps_exp u).
    assert (h0 : c (E - 1) 0 = 0).
    { change (c E 0 + - 1 = (0 : F)). unfold E. rewrite fps_comp_head.
      change (1 + - 1 = (0 : F)). cring_paths. }
    apply fps_eq_of_deriv.
    - rewrite (fps_deriv_log1p _ h0), fps_deriv_plus, fps_deriv_neg, fps_deriv_one.
      unfold E. rewrite (fps_deriv_comp _ _ u0), fps_deriv_exp. fold E.
      set (G := fps_comp fps_geom (- (E - 1))). set (du := fps_deriv u).
      transitivity (G * (1 + (E - 1)) * du).
      + cring_paths.
      + unfold G. rewrite (fps_geom_comp_neg_mult _ h0). cring_paths.
    - exact (fps_log1p_head _ @ u0^).
  Qed.

  (** [exp ∘ log (1 + h) = 1 + h] when [h_0 = 0]. *)
  Theorem fps_exp_log1p (h : fps F) (h0 : c h 0 = 0)
    : fps_comp fps_exp (fps_log1p h) = 1 + h.
  Proof.
    pose proof (fps_log1p_head h) as L0.
    apply (fps_linear_ode_unique (fps_deriv (fps_log1p h))).
    - rewrite (fps_deriv_comp _ _ L0), fps_deriv_exp.
      set (X := fps_comp fps_exp (fps_log1p h)). set (dL := fps_deriv (fps_log1p h)).
      cring_paths.
    - rewrite fps_deriv_plus, fps_deriv_one, (fps_deriv_log1p h h0).
      set (G := fps_comp fps_geom (- h)). set (dh := fps_deriv h).
      transitivity (G * (1 + h) * dh).
      + unfold G. rewrite (fps_geom_comp_neg_mult _ h0). cring_paths.
      + cring_paths.
    - rewrite fps_comp_head. change (1 = 1 + c h 0). rewrite h0. exact (monoid_unit_r _)^.
  Qed.

  (** The book's [log (exp (z f)) = z f]. *)
  Corollary fps_log_exp (f : fps F)
    : fps_log1p (fps_comp fps_exp (fps_var * f) - 1) = fps_var * f.
  Proof. exact (fps_log1p_exp _ (fps_var_mult_head f)). Qed.

  (** The book's [exp (log (1 + z f)) = 1 + z f]. *)
  Corollary fps_exp_log (f : fps F)
    : fps_comp fps_exp (fps_log1p (fps_var * f)) = 1 + fps_var * f.
  Proof. exact (fps_exp_log1p _ (fps_var_mult_head f)). Qed.

End Laws.

(** * 4. Examples over the rationals *)

(** [log (1 + z) = z − z²/2 + z³/3 − ⋯] has [−1/2] at [z²]. *)
Example fps_log1p_var_coef_2
  : Q_eqb (fps_coef (fps_log1p (fps_var : fps Q)) 2) (frac (- (1 : Int)) 2 tt) = true
  := idpath.
