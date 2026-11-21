(** Artin's log-convex integrals: under [ExcludedMiddle], for [φ]
    positive on the interval of integration, [x ↦ ∫ φ(t) tˣ⁻¹ dt] is
    log-convex on every convex set of [x] where the integral exists and
    is positive: over [[a, b]] with [a > 0] ([artin_log_convex]), over
    [[a, ∞)] with [a > 0] ([artin_log_convex_from]), over [(0, b]]
    ([artin_log_convex_left]), and over [(0, ∞)] as a head over
    [(0, 1]] and a tail over [[1, ∞)] ([artin_log_convex_line]). Each
    is the bound [F z ≤ F(x)^λ F(y)^(1-λ)] for [z = λ x + (1 - λ) y]
    ([log_convex_of_bound]), from GammaConvex's pointwise
    [exp_affine_convex] integrated, as GammaConvex does for [Γ].

    Original; the statement is E. Artin, The Gamma Function, transl.
    M. Butler (Holt, Rinehart and Winston, 1964), Theorem 1.9, p. 10,
    with the argument before it on p. 9, read on the rendered pages.
    Artin asks [φ] positive and continuous in the interior of the
    interval and the integral to exist; here [φ] is positive on the
    interval with its finite endpoints other than [0], so the integral
    is improper only at [0] and at infinity (LogConvexImproper has the
    other finite improper ends), continuity is replaced by
    the existence of the integrals, and the integral's positivity is a
    hypothesis, which Artin leaves
    implicit in the logarithm. His proof is a limit of Riemann sums of
    log-convex functions through Theorems 1.6 and 1.8; this one is
    Hölder's inequality in the form of the pointwise bound.

    Contents:
    1. The integrand
    2. A bound gives log-convexity
    3. Over [[a, b]]
    4. Improper integrals

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Exp Ln Rpower ConvexFunction Integral IntegralLinear Improper
  ImproperLeft ImproperExp GammaReal GammaConvex LogConvex.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The integrand *)

(** [φ(t) tˣ⁻¹]. *)
Definition artin_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
  (φ : R -> R) (x t : R) : R := φ t * Rpower t (x - 1).

(** At [φ t = e⁻ᵗ], the integrand of [Γ]. *)
Example artin_integrand_gamma `{lem : ExcludedMiddle} `{ua : Univalence} (x t : R)
  : artin_integrand (exp_decay 1) x t = euler_integrand x t.
Proof. unfold artin_integrand, euler_integrand. cring_paths. Qed.

Section Integrals.

  (** With [z = λ x + (1 - λ) y], [A, B > 0] and [K = A^λ B^(1-λ)]:
      [φ(t) t^(z-1) ≤ K (λ φ(t) t^(x-1) / A + (1 - λ) φ(t) t^(y-1) / B)]. *)
  Lemma artin_integrand_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (φ : R -> R) (x y lam A B t : R) (hφ : 0 < φ t)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hA : 0 < A) (hB : 0 < B)
    : artin_integrand φ (lam * x + (1 - lam) * y) t
      ≤ Rpower A lam * Rpower B (1 - lam)
        * (lam * / A * artin_integrand φ x t + (1 - lam) * / B * artin_integrand φ y t).
  Proof.
    assert (e : forall s, artin_integrand φ s t = exp (s * ln t + (ln (φ t) - ln t))).
    { intro s. unfold artin_integrand, Rpower.
      refine (concat (ap (fun u => u * _) (exp_ln _ hφ)^) _).
      rewrite <- exp_plus. apply ap. cring_paths. }
    rewrite !e. exact (exp_affine_convex _ _ x y lam A B h0 h1 hA hB).
  Qed.

  (** * 2. A bound gives log-convexity *)

  Lemma log_convex_of_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hpos : forall x, C x -> 0 < F x)
    (hb : forall x y t, C x -> C y -> 0 ≤ t -> t ≤ 1
          -> F (t * x + (1 - t) * y) ≤ Rpower (F x) t * Rpower (F y) (1 - t))
    : IsLogConvexOn C F.
  Proof.
    refine (hpos, convex_on_intro (fun x y t hx hy h0 h1 => _)).
    pose proof (ln_le _ _ (hpos _ (hC x y t hx hy h0 h1)) (hb x y t hx hy h0 h1)) as l.
    rewrite (ln_mult _ _ (Rpower_pos _ _) (Rpower_pos _ _)) in l. unfold Rpower in l.
    rewrite !ln_exp in l. exact l.
  Qed.

  (** [K (λ / A · A + (1 - λ) / B · B) = K]. *)
  Lemma holder_weights `{lem : ExcludedMiddle} `{ua : Univalence}
    (K A B t : R) (hA : 0 < A) (hB : 0 < B)
    : K * (t * / A * A + (1 - t) * / B * B) = K.
  Proof. cfield_paths. split; apply Rlt_neq; assumption. Qed.

  (** * 3. Over [[a, b]] *)

  Theorem artin_log_convex `{lem : ExcludedMiddle} `{ua : Univalence}
    (φ : R -> R) (a b : R) (ha : 0 < a)
    (hφ : forall t, a ≤ t -> t ≤ b -> 0 < φ t) (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hF : forall x, C x
          -> {pr : Riemann_integrable (artin_integrand φ x) a b & RiemannInt _ a b pr = F x})
    (hpos : forall x, C x -> 0 < F x)
    : IsLogConvexOn C F.
  Proof.
    refine (log_convex_of_bound C hC F hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    destruct (hF x hx) as [px ex], (hF y hy) as [py ey], (hF _ (hC x y t hx hy h0 h1)) as [pz ez].
    pose (s := squeezed_scal (Rpower (F x) t * Rpower (F y) (1 - t)) _ a b _
                 (squeezed_plus _ _ a b _ _
                    (squeezed_scal (t * / F x) _ a b _ (integrable_squeezed _ a b px))
                    (squeezed_scal ((1 - t) * / F y) _ a b _ (integrable_squeezed _ a b py)))).
    pose proof (RiemannInt_le _ _ a b pz (squeeze_integrable _ a b _ s)
                  (fun u h1' h2' => artin_integrand_convex φ x y t (F x) (F y) u (hφ u h1' h2')
                                      h0 h1 hA hB)) as le.
    rewrite (RiemannInt_squeeze _ a b _ _ s), ez, ex, ey, holder_weights in le; assumption.
  Qed.

  (** * 4. Improper integrals *)

  Theorem artin_log_convex_from `{lem : ExcludedMiddle} `{ua : Univalence}
    (φ : R -> R) (a : R) (ha : 0 < a)
    (hφ : forall t, a ≤ t -> 0 < φ t) (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hF : forall x, C x -> is_improper_from (artin_integrand φ x) a (F x))
    (hpos : forall x, C x -> 0 < F x)
    : IsLogConvexOn C F.
  Proof.
    refine (log_convex_of_bound C hC F hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (improper_from_le _ _ a _ _
                  (fun u hu => artin_integrand_convex φ x y t (F x) (F y) u (hφ u hu) h0 h1 hA hB)
                  (hF _ (hC x y t hx hy h0 h1))
                  (improper_from_scal (Rpower (F x) t * Rpower (F y) (1 - t)) _ a _
                     (improper_from_plus _ _ a _ _
                        (improper_from_scal (t * / F x) _ a _ (hF x hx))
                        (improper_from_scal ((1 - t) * / F y) _ a _ (hF y hy))))) as le.
    rewrite holder_weights in le; assumption.
  Qed.

  Theorem artin_log_convex_left `{lem : ExcludedMiddle} `{ua : Univalence}
    (φ : R -> R) (b : R) (hb : 0 < b)
    (hφ : forall t, 0 < t -> t ≤ b -> 0 < φ t) (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hF : forall x, C x -> is_improper_left (artin_integrand φ x) 0 b (F x))
    (hpos : forall x, C x -> 0 < F x)
    : IsLogConvexOn C F.
  Proof.
    refine (log_convex_of_bound C hC F hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (improper_left_le _ _ 0 b _ _ hb
                  (fun u h1' h2' => artin_integrand_convex φ x y t (F x) (F y) u (hφ u h1' h2')
                                      h0 h1 hA hB)
                  (hF _ (hC x y t hx hy h0 h1))
                  (improper_left_scal (Rpower (F x) t * Rpower (F y) (1 - t)) _ 0 b _
                     (improper_left_plus _ _ 0 b _ _
                        (improper_left_scal (t * / F x) _ 0 b _ (hF x hx))
                        (improper_left_scal ((1 - t) * / F y) _ 0 b _ (hF y hy))))) as le.
    rewrite holder_weights in le; assumption.
  Qed.

  (** Over [(0, ∞)], as [Γ] is taken: the head [L x] over [(0, 1]] plus
      the tail [M x] over [[1, ∞)]. *)
  Theorem artin_log_convex_line `{lem : ExcludedMiddle} `{ua : Univalence}
    (φ : R -> R) (hφ : forall t, 0 < t -> 0 < φ t)
    (C : R -> HProp) (hC : IsConvex R C) (L M : R -> R)
    (hL : forall x, C x -> is_improper_left (artin_integrand φ x) 0 1 (L x))
    (hM : forall x, C x -> is_improper_from (artin_integrand φ x) 1 (M x))
    (hpos : forall x, C x -> 0 < L x + M x)
    : IsLogConvexOn C (fun x => L x + M x).
  Proof.
    refine (log_convex_of_bound C hC _ hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (hC x y t hx hy h0 h1) as hz.
    set (A := L x + M x) in *. set (B := L y + M y) in *.
    set (K := Rpower A t * Rpower B (1 - t)). set (p := t * / A). set (q := (1 - t) * / B).
    pose proof (fun u (hu : 0 < u) => artin_integrand_convex φ x y t A B u (hφ u hu) h0 h1 hA hB)
      as pt.
    pose proof (improper_left_le _ _ 0 1 _ _ Rlt_0_1 (fun u h1' _ => pt u h1') (hL _ hz)
                  (improper_left_scal K _ 0 1 _
                     (improper_left_plus _ _ 0 1 _ _ (improper_left_scal p _ 0 1 _ (hL x hx))
                        (improper_left_scal q _ 0 1 _ (hL y hy))))) as il.
    pose proof (improper_from_le _ _ 1 _ _ (fun u hu => pt u (Rlt_le_trans _ _ _ Rlt_0_1 hu))
                  (hM _ hz)
                  (improper_from_scal K _ 1 _
                     (improper_from_plus _ _ 1 _ _ (improper_from_scal p _ 1 _ (hM x hx))
                        (improper_from_scal q _ 1 _ (hM y hy))))) as it.
    pose proof (holder_weights K A B t hA hB) as e.
    assert (e' : K * (p * L x + q * L y) + K * (p * M x + q * M y)
                 = K * (t * / A * A + (1 - t) * / B * B))
      by (unfold p, q, A, B; cring_paths).
    clearbody K p q A B. linarith.
  Qed.

End Integrals.
