(** Artin's log-convex integrals improper at a finite end. Under
    [ExcludedMiddle], for [φ] positive on the interval of integration
    except at an improper end, [x ↦ ∫ φ(t) tˣ⁻¹ dt] is log-convex on
    every convex set of [x] where the integral exists and is positive:
    over [(a, b]], improper at a finite left end [a]
    ([artin_log_convex_left_at], which LogConvexIntegral's
    [artin_log_convex_left] proves at [a = 0]); over [[a, b)],
    improper at a finite right end [b] ([artin_log_convex_right], with
    ImproperRight's integral); and over [(a, b)], improper at both
    ends, as a head over [(a, m]] plus a tail over [[m, b)]
    ([artin_log_convex_open]). Each is LogConvexIntegral's bound
    [F z ≤ F(x)^λ F(y)^(1-λ)] for [z = λ x + (1 - λ) y], from the
    pointwise [artin_integrand_convex] integrated.

    Original; the statement is E. Artin, The Gamma Function, transl.
    M. Butler (Holt, Rinehart and Winston, 1964), Theorem 1.9, p. 10,
    read on the rendered page. Artin asks [φ] positive and continuous in
    the interior of the interval and the integral to exist; here [φ] is
    positive on the interval less its improper ends, continuity is
    replaced by the existence of the integrals, and the integral's
    positivity is a hypothesis, as in LogConvexIntegral. [tˣ⁻¹] is
    LogConvexIntegral's [artin_integrand], read through [Rpower], so the
    statements do not ask [a ≥ 0], though Artin's integrals lie in
    [t > 0].

    Contents:
    1. A finite left end
    2. A finite right end
    3. Both ends

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Rpower ImproperLeft ImproperRight
  LogConvex LogConvexIntegral.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section Improper.

  (** * 1. A finite left end *)

  Theorem artin_log_convex_left_at (φ : R -> R) (a b : R) (ab : a < b)
    (hφ : forall t, a < t -> t ≤ b -> 0 < φ t) (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hF : forall x, C x -> is_improper_left (artin_integrand φ x) a b (F x))
    (hpos : forall x, C x -> 0 < F x)
    : IsLogConvexOn C F.
  Proof.
    refine (log_convex_of_bound C hC F hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (improper_left_le _ _ a b _ _ ab
                  (fun u h1' h2' => artin_integrand_convex φ x y t (F x) (F y) u (hφ u h1' h2')
                                      h0 h1 hA hB)
                  (hF _ (hC x y t hx hy h0 h1))
                  (improper_left_scal (Rpower (F x) t * Rpower (F y) (1 - t)) _ a b _
                     (improper_left_plus _ _ a b _ _
                        (improper_left_scal (t * / F x) _ a b _ (hF x hx))
                        (improper_left_scal ((1 - t) * / F y) _ a b _ (hF y hy))))) as le.
    rewrite holder_weights in le; assumption.
  Qed.

  (** * 2. A finite right end *)

  Theorem artin_log_convex_right (φ : R -> R) (a b : R) (ab : a < b)
    (hφ : forall t, a ≤ t -> t < b -> 0 < φ t) (C : R -> HProp) (hC : IsConvex R C) (F : R -> R)
    (hF : forall x, C x -> is_improper_right (artin_integrand φ x) a b (F x))
    (hpos : forall x, C x -> 0 < F x)
    : IsLogConvexOn C F.
  Proof.
    refine (log_convex_of_bound C hC F hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (improper_right_le _ _ a b _ _ ab
                  (fun u h1' h2' => artin_integrand_convex φ x y t (F x) (F y) u (hφ u h1' h2')
                                      h0 h1 hA hB)
                  (hF _ (hC x y t hx hy h0 h1))
                  (improper_right_scal (Rpower (F x) t * Rpower (F y) (1 - t)) _ a b _
                     (improper_right_plus _ _ a b _ _
                        (improper_right_scal (t * / F x) _ a b _ (hF x hx))
                        (improper_right_scal ((1 - t) * / F y) _ a b _ (hF y hy))))) as le.
    rewrite holder_weights in le; assumption.
  Qed.

  (** * 3. Both ends *)

  (** Over [(a, b)]: the head [L x] over [(a, m]] plus the tail [M x]
      over [[m, b)], for any [m] between. *)
  Theorem artin_log_convex_open (φ : R -> R) (a m b : R) (am : a < m) (mb : m < b)
    (hφ : forall t, a < t -> t < b -> 0 < φ t)
    (C : R -> HProp) (hC : IsConvex R C) (L M : R -> R)
    (hL : forall x, C x -> is_improper_left (artin_integrand φ x) a m (L x))
    (hM : forall x, C x -> is_improper_right (artin_integrand φ x) m b (M x))
    (hpos : forall x, C x -> 0 < L x + M x)
    : IsLogConvexOn C (fun x => L x + M x).
  Proof.
    refine (log_convex_of_bound C hC _ hpos (fun x y t hx hy h0 h1 => _)).
    pose proof (hpos x hx) as hA. pose proof (hpos y hy) as hB.
    pose proof (hC x y t hx hy h0 h1) as hz.
    set (A := L x + M x) in *. set (B := L y + M y) in *.
    set (K := Rpower A t * Rpower B (1 - t)). set (p := t * / A). set (q := (1 - t) * / B).
    pose proof (fun u (h1' : a < u) (h2' : u < b)
                => artin_integrand_convex φ x y t A B u (hφ u h1' h2') h0 h1 hA hB) as pt.
    pose proof (improper_left_le _ _ a m _ _ am
                  (fun u h1' h2' => pt u h1' (Rle_lt_trans _ _ _ h2' mb)) (hL _ hz)
                  (improper_left_scal K _ a m _
                     (improper_left_plus _ _ a m _ _ (improper_left_scal p _ a m _ (hL x hx))
                        (improper_left_scal q _ a m _ (hL y hy))))) as il.
    pose proof (improper_right_le _ _ m b _ _ mb
                  (fun u h1' h2' => pt u (Rlt_le_trans _ _ _ am h1') h2') (hM _ hz)
                  (improper_right_scal K _ m b _
                     (improper_right_plus _ _ m b _ _ (improper_right_scal p _ m b _ (hM x hx))
                        (improper_right_scal q _ m b _ (hM y hy))))) as ir.
    pose proof (holder_weights K A B t hA hB) as e.
    assert (e' : K * (p * L x + q * L y) + K * (p * M x + q * M y)
                 = K * (t * / A * A + (1 - t) * / B * B))
      by (unfold p, q, A, B; cring_paths).
    clearbody K p q A B. linarith.
  Qed.

End Improper.

End Classical.
