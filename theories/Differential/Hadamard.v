(** Hadamard's lemma on a star-shaped open set. For an open
    [U ⊆ R]ⁿ star-shaped about [c] and [f] smooth on [U], there are
    [g₁, …, gₙ] smooth on [U] with

      [f(x) = f(c) + Σⱼ (xⱼ - cⱼ) gⱼ(x)]  on [U],  [gⱼ(c) = ∂ⱼf(c)]

    ([hadamard]). Here [gⱼ(x) = ∫₀¹ ∂ⱼf(c + t(x - c)) dt]. Its family
    of iterated partials is [∂_w gⱼ(x) = ∫₀¹ t^|w| ∂_w ∂ⱼf(c + t(x - c)) dt]
    ([hadamard_family]): Analysis/RadialIntegral's [radial_partial]
    gives the partials, and Analysis/RadialContinuity's
    [radial_integral_continuous] their continuity. The decomposition is
    the fundamental theorem of calculus along [t ↦ f(c + t(x - c))].

    The family of [f] is given under [merely] ([IsSmoothOn]), so the
    [gⱼ] are too: the statement is a mere existence. The integrals are
    read off [integral_choice] (Analysis/IntegralRel), by excluded
    middle.

    Original, following Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 1.7, p. 6, where [U] is all of [R]ⁿ and the
    [gⱼ] are his [hᵢ].

    Contents:
    1. Continuity of the family
    2. The family of [gⱼ]
    3. The decomposition
    4. Hadamard's lemma

    Layer: Differential.
    Dependencies: CkOn, FormSums; Tensor IteratedPartialsOpen; Analysis
    RadialIntegral, RadialContinuity, Integral, IntegralLinear,
    IntegralRel, FTC, Derivatives, OpenSubsets, OpenVec,
    PartialIncrement, LineDerivative, ContinuityVec, FrechetDerivative;
    LinearAlgebra DotProduct; Algebra Module, FreeModule; Combinatorics
    ListSum; Numbers Linarith; Reals Axioms, Ring, Pow; Hierarchy List,
    FinSets, Operations, Notations; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives Integral IntegralLinear IntegralRel FTC
  FrechetDerivative ContinuityVec OpenVec OpenSubsets PartialIncrement LineDerivative
  RadialIntegral RadialContinuity.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Differential Require Import CkOn FormSums.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Hadamard.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (c : fvec (R := R) n) (sU : IsStarShaped U c)
    (f : fvec (R := R) n -> R) (Q : list (Fin n) -> fvec (R := R) n -> R)
    (hQ : forall K, prod (IsIteratedPartialsOn U K f Q) (PartialsContinuousOn U K Q)).

  (** * 1. Continuity of the family *)

  (** Each [Q w] has the continuous partials [Q (l :: w)], so is
      continuous on [U]. *)
  Lemma family_continuous (w : list (Fin n)) (y : fvec (R := R) n) (uy : U y)
    : continuous_at_vec (fun z (_ : Fin 1) => Q w z) y.
  Proof.
    exact (continuous_of_partials_on U oU (fun z (_ : Fin 1) => Q w z) (fun z _ l => Q (l :: w) z)
             (fun z uz _ l => snd (fst (hQ (length w).+1)) w (leq_refl _) z uz l)
             (fun z uz _ => snd (hQ (length w).+1) w (leq_refl _) z uz) y uy).
  Qed.

  (** * 2. The family of [gⱼ] *)

  (** [∂_w gⱼ(y) = ∫₀¹ t^|w| ∂_w ∂ⱼf(c + t(y - c)) dt] on [U]. *)
  Definition hadamard_choice (j : Fin n)
    : {I : list (Fin n) * fvec (R := R) n -> R
       & forall p, U (snd p) -> is_integral (fun t => pow t (length (fst p))
                                   * Q (fst p ++ [j]) (radial_point c (snd p) t)) 0 1 (I p)}
    := integral_choice (fun p => U (snd p))
         (fun p t => pow t (length (fst p)) * Q (fst p ++ [j]) (radial_point c (snd p) t)) 0 1
         (fun p up => radial_integrable U c sU (Q (fst p ++ [j])) (length (fst p))
                        (family_continuous (fst p ++ [j])) (snd p) up).

  Definition hadamard_family (j : Fin n) : list (Fin n) -> fvec (R := R) n -> R
    := fun w y => (hadamard_choice j).1 (w, y).

  Example hadamard_family_at (j : Fin n) (w : list (Fin n)) (y : fvec (R := R) n)
    : hadamard_family j w y = (hadamard_choice j).1 (w, y)
    := idpath.

  Lemma hadamard_family_integral (j : Fin n) (w : list (Fin n)) (y : fvec (R := R) n) (uy : U y)
    : is_integral (fun t => pow t (length w) * Q (w ++ [j]) (radial_point c y t)) 0 1
        (hadamard_family j w y).
  Proof. exact ((hadamard_choice j).2 (w, y) uy). Qed.

  (** It is a family of continuous iterated partials of every order. *)
  Theorem hadamard_family_smooth (j : Fin n) (K : nat)
    : prod (IsIteratedPartialsOn U K (hadamard_family j nil) (hadamard_family j))
        (PartialsContinuousOn U K (hadamard_family j)).
  Proof.
    split; [split|].
    - intros y _. reflexivity.
    - intros w _ y uy i.
      exact (radial_partial U c sU oU (Q (w ++ [j])) (fun z l => Q (l :: w ++ [j]) z)
               (fun z uz l => snd (fst (hQ (length (w ++ [j])).+1)) (w ++ [j]) (leq_refl _) z uz l)
               (fun z uz => snd (hQ (length (w ++ [j])).+1) (w ++ [j]) (leq_refl _) z uz)
               (length w) (hadamard_family j w) (hadamard_family_integral j w) y uy i _
               (hadamard_family_integral j (i :: w) y uy)).
    - intros w _ y uy. apply continuous_at_vec_of_coords; intro i.
      exact (radial_integral_continuous U c sU oU (Q ((i :: w) ++ [j]))
               (family_continuous ((i :: w) ++ [j])) (length (i :: w)) (hadamard_family j (i :: w))
               (hadamard_family_integral j (i :: w)) y uy).
  Qed.

  Corollary hadamard_smooth (j : Fin n) : IsSmoothOn U (hadamard_family j nil).
  Proof. exact (tr (hadamard_family j; hadamard_family_smooth j)). Qed.

  (** * 3. The decomposition *)

  (** [f(x) = f(c) + Σⱼ (xⱼ - cⱼ) gⱼ(x)] on [U]. *)
  Theorem hadamard_decomposition (x : fvec (R := R) n) (ux : U x)
    : f x = f c + sum_fin n (fun j => (x j - c j) * hadamard_family j nil x).
  Proof.
    assert (h01 : (0 : R) ≤ 1) by linarith.
    pose proof (fun j => radial_integrable U c sU (Q [j]) 0 (family_continuous [j]) x ux) as pj.
    destruct (is_integral_sum_fin n
                (fun j t => (x j - c j) * (pow t 0 * Q [j] (radial_point c x t))) 0 1
                (fun j => (x j - c j) * hadamard_family j nil x) h01
                (fun j => Riemann_integrable_scal _ _ 0 1 (pj j))
                (fun j => is_integral_scal _ _ 0 1 _ (pj j) (hadamard_family_integral j nil x ux)))
      as [pS hS].
    (** The integrand is the derivative of [t ↦ f(c + t(x - c))]. *)
    assert (hd : forall t, 0 ≤ t -> t ≤ 1
                 -> derivable_pt_lim (fun s => Q nil (radial_point c x s)) t
                      (sum_fin n (fun j => (x j - c j) * (pow t 0 * Q [j] (radial_point c x t))))).
    { intros t h0 h1.
      pose proof (grad_of_partials_on U oU (Q nil) (fun y i => Q [i] y)
                    (fun y uy i => snd (fst (hQ 1)) nil (leq_refl _) y uy i)
                    (fun y uy => snd (hQ 1) nil (leq_refl _) y uy) _ (snd sU x ux t h0 h1)) as g.
      pose proof (line_deriv (Q nil) c (x - c) _ t g) as d.
      refine (transport (derivable_pt_lim _ t) _ d).
      unfold dot. apply sum_fin_ext; intro j.
      change (Q [j] (radial_point c x t) * (x j - c j)
              = (x j - c j) * (1 * Q [j] (radial_point c x t))).
      ring_paths. }
    pose proof (FTC_Riemann _ _ 0 1 pS hd) as e.
    assert (e1 : radial_point c x 1 = x)
      by (apply path_forall; intro i; change (c i + 1 * (x i - c i) = x i); ring_paths).
    assert (e0 : radial_point c x 0 = c)
      by (apply path_forall; intro i; change (c i + 0 * (x i - c i) = c i); ring_paths).
    cbn beta in e. rewrite e1, e0, (fst (fst (hQ 0)) x ux), (fst (fst (hQ 0)) c (fst sU)) in e.
    rewrite (is_integral_unique _ 0 1 _ _ pS hS (transport (is_integral _ 0 1) e
                                                    (RiemannInt_is_integral _ 0 1 pS))).
    ring_paths.
  Qed.

  (** [gⱼ(c) = ∂ⱼf(c)]. *)
  Theorem hadamard_center (j : Fin n) : rpartial f c j (hadamard_family j nil c).
  Proof.
    assert (h01 : (0 : R) ≤ 1) by linarith.
    assert (ec : forall t, pow t 0 * Q [j] (radial_point c c t) = Q [j] c).
    { intro t. assert (e : radial_point c c t = c)
        by (apply path_forall; intro i; change (c i + t * (c i - c i) = c i); ring_paths).
      rewrite e. change (1 * Q [j] c = Q [j] c). ring_paths. }
    pose proof (Riemann_integrable_const (Q [j] c) 0 1 h01) as pc.
    pose proof (is_integral_unique _ 0 1 _ _ pc
                  (is_integral_ext _ _ 0 1 _ ec (hadamard_family_integral j nil c (fst sU)))
                  (transport (is_integral _ 0 1) (RiemannInt_const _ 0 1 pc)
                     (RiemannInt_is_integral _ 0 1 pc))) as e.
    assert (e' : hadamard_family j nil c = Q [j] c) by (rewrite e; ring_paths).
    rewrite e'.
    exact (rpartial_eq_on U oU (Q nil) f c (fst sU) j _ (fun z uz => fst (fst (hQ 1)) z uz)
             (snd (fst (hQ 1)) nil (leq_refl _) c (fst sU) j)).
  Qed.

End Hadamard.

(** * 4. Hadamard's lemma *)

Theorem hadamard `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (c : fvec (R := R) n) (sU : IsStarShaped U c) (f : fvec (R := R) n -> R)
  (hf : IsSmoothOn U f)
  : merely {g : Fin n -> fvec (R := R) n -> R
            & prod (forall j, IsSmoothOn U (g j))
                (prod (forall x, U x -> f x = f c + sum_fin n (fun j => (x j - c j) * g j x))
                   (forall j, rpartial f c j (g j c)))}.
Proof.
  strip_truncations. destruct hf as [Q hQ]. apply tr.
  exact (fun j => hadamard_family U oU c sU f Q hQ j nil;
         (hadamard_smooth U oU c sU f Q hQ, (hadamard_decomposition U oU c sU f Q hQ,
          hadamard_center U oU c sU f Q hQ))).
Qed.
