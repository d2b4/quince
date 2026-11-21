(** The generalized Gronwall inequality: if [ψ t ≤ α t + ∫ₐᵗ β ψ] on [[a, b]], with [β ≥ 0] there,
    then [ψ t ≤ α t + ∫ₐᵗ α (s) β (s) e^{B t - B s} ds], where [B t = ∫ₐᵗ β]; and if moreover [α]
    is nondecreasing on [[a, b]], then [ψ t ≤ α t e^{B t}].

    The integrals are section 5's [primitive] of continuous functions, so [α], [β] and [ψ] are
    continuous on all of [R]. [e^{B t - B s}] is Teschl's [exp (∫ₛᵗ β)]. For a fixed [t], the
    function [s ↦ e^{B t - B s} ∫ₐˢ β ψ - ∫ₐˢ α (r) β (r) e^{B t - B r} dr] has derivative
    [e^{B t - B s} β (s) (ψ s - ∫ₐˢ β ψ - α s) ≤ 0] and is [0] at [a], so it is at most [0] at
    [t], which is [gronwall_general_integral]. This is Teschl's computation with
    [φ = e^{-B}], multiplied through by [e^{B t}] so that no division is needed. For
    nondecreasing [α], [s ↦ ∫ₐˢ α (r) β (r) e^{B t - B r} dr + α t e^{B t - B s}] decreases on
    [[a, t]], which bounds the integral by [α t (e^{B t} - 1)] ([gronwall_monotone]).

    Original; G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, the author's
    preliminary version of the AMS book (preface dated April 2012), section 2.4, Lemma 2.7
    (Generalized Gronwall's inequality), (2.34)–(2.36), p. 42, its proof, p. 43, and
    Problem 2.11, p. 48, for the second claim. Teschl states no regularity of [α], [β], [ψ];
    his proof differentiates [∫₀ᵗ β ψ] and integrates [α β φ].

    Contents:
    1. The kernel of (2.35)
    2. The generalized Gronwall inequality
    3. A nondecreasing [α]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp ExpDerivative ChainRule Continuity Derivatives MeanValue
  Primitive.

Local Open Scope hierarchy_scope.

Section GronwallGeneral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    (beta : R -> R) (cb : forall x, continuity_pt beta x) (a : R).

  Local Notation B := (primitive beta cb a).

  (** * 1. The kernel of (2.35) *)

  (** [s ↦ e^{B t - B s}] has derivative [- β s e^{B t - B s}]. *)
  Lemma derivable_pt_lim_exp_shift (t s : R)
    : derivable_pt_lim (fun s => exp (B t - B s)) s (exp (B t - B s) * (0 - beta s)).
  Proof.
    exact (derivable_pt_lim_comp (fun s => B t - B s) exp s _ _
             (derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_const (B t) s)
                (derivable_pt_lim_primitive beta cb a s))
             (derivable_pt_lim_exp _)).
  Qed.

  (** Teschl's integrand [α (s) β (s) exp (∫ₛᵗ β)] in (2.35). *)
  Definition gronwall_kernel (alpha : R -> R) (t s : R) : R
    := alpha s * beta s * exp (B t - B s).

  (** On the diagonal [s = t] the kernel is [α t β t]. *)
  Example gronwall_kernel_diag (alpha : R -> R) (t : R)
    : gronwall_kernel alpha t t = alpha t * beta t.
  Proof.
    unfold gronwall_kernel. assert (e : B t - B t = 0) by cring_paths.
    rewrite e, exp_0. cring_paths.
  Qed.

  Lemma gronwall_kernel_continuous (alpha : R -> R) (ca : forall x, continuity_pt alpha x)
      (t : R)
    : forall s, continuity_pt (gronwall_kernel alpha t) s.
  Proof.
    intro s. unfold gronwall_kernel.
    exact (continuity_pt_mult _ _ s (continuity_pt_mult _ _ s (ca s) (cb s))
             (derivable_continuous_pt _ s _ (derivable_pt_lim_exp_shift t s))).
  Qed.

  (** * 2. The generalized Gronwall inequality *)

  Context (alpha psi : R -> R) (ca : forall x, continuity_pt alpha x)
    (cpsi : forall x, continuity_pt psi x) (b : R)
    (beta0 : forall s, a ≤ s -> s ≤ b -> 0 ≤ beta s).

  Local Notation P := (primitive (fun s => beta s * psi s)
                         (fun x => continuity_pt_mult _ _ x (cb x) (cpsi x)) a).
  Local Notation K t := (primitive (gronwall_kernel alpha t)
                           (gronwall_kernel_continuous alpha ca t) a).

  Context (h : forall t, a ≤ t -> t ≤ b -> psi t ≤ alpha t + P t).

  (** Teschl's [∫₀ᵗ β ψ ≤ ∫₀ᵗ α (s) β (s) φ (s) / φ (t) ds], p. 43. *)
  Lemma gronwall_general_integral (t : R) (t1 : a ≤ t) (t2 : t ≤ b) : P t ≤ K t t.
  Proof.
    pose (G' := fun s => (exp (B t - B s) * (0 - beta s) * P s
                          + exp (B t - B s) * (beta s * psi s))
                         - gronwall_kernel alpha t s).
    assert (hd : forall s,
               derivable_pt_lim (fun s => exp (B t - B s) * P s - K t s) s (G' s)).
    { intro s.
      exact (derivable_pt_lim_minus _ _ s _ _
               (derivable_pt_lim_mult _ _ s _ _ (derivable_pt_lim_exp_shift t s)
                  (derivable_pt_lim_primitive _ _ a s))
               (derivable_pt_lim_primitive _ _ a s)). }
    assert (hn : forall s, a < s -> s < t -> 0 ≤ - G' s).
    { intros s s1 s2.
      pose proof (Rlt_le_incl _ _ s1) as s1'.
      pose proof (Rle_trans _ _ _ (Rlt_le_incl _ _ s2) t2) as s2'.
      pose proof (h s s1' s2') as hs.
      assert (e : - G' s = exp (B t - B s) * (beta s * (alpha s + P s - psi s))).
      { unfold G', gronwall_kernel. cring_paths. }
      rewrite e.
      refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_pos _))
                (Rmult_le_pos _ _ (beta0 s s1' s2') _)).
      linarith. }
    pose proof (increasing_of_deriv_on (fun s => - (exp (B t - B s) * P s - K t s))
                  (fun s => - G' s) a t (fun s _ _ => derivable_pt_lim_opp _ s _ (hd s))
                  hn t1) as k.
    cbn beta in k. rewrite !primitive_a in k.
    assert (e : B t - B t = 0) by cring_paths. rewrite e, exp_0 in k.
    assert (e0 : - (exp (B t - 0) * 0 - 0) = 0) by cring_paths. rewrite e0 in k.
    linarith.
  Qed.

  (** Teschl's (2.35). *)
  Theorem gronwall_general (t : R) (t1 : a ≤ t) (t2 : t ≤ b) : psi t ≤ alpha t + K t t.
  Proof.
    pose proof (h t t1 t2) as ht. pose proof (gronwall_general_integral t t1 t2) as k.
    linarith.
  Qed.

  (** * 3. A nondecreasing [α] *)

  (** Teschl's (2.36), his Problem 2.11. *)
  Corollary gronwall_monotone
      (mono : forall s u, a ≤ s -> s ≤ u -> u ≤ b -> alpha s ≤ alpha u)
      (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
    : psi t ≤ alpha t * exp (B t).
  Proof.
    pose (F' := fun s => gronwall_kernel alpha t s
                         + alpha t * (exp (B t - B s) * (0 - beta s))).
    assert (hd : forall s,
               derivable_pt_lim (fun s => K t s + alpha t * exp (B t - B s)) s (F' s)).
    { intro s.
      exact (derivable_pt_lim_plus _ _ s _ _ (derivable_pt_lim_primitive _ _ a s)
               (derivable_pt_lim_scal (alpha t) _ s _ (derivable_pt_lim_exp_shift t s))). }
    assert (hn : forall s, a < s -> s < t -> 0 ≤ - F' s).
    { intros s s1 s2.
      pose proof (Rlt_le_incl _ _ s1) as s1'.
      pose proof (Rlt_le_incl _ _ s2) as s2'.
      pose proof (Rle_trans _ _ _ s2' t2) as s3.
      pose proof (mono s t s1' s2' t2) as ms.
      assert (e : - F' s = exp (B t - B s) * (beta s * (alpha t - alpha s))).
      { unfold F', gronwall_kernel. cring_paths. }
      rewrite e.
      refine (Rmult_le_pos _ _ (Rlt_le_incl _ _ (exp_pos _))
                (Rmult_le_pos _ _ (beta0 s s1' s3) _)).
      linarith. }
    pose proof (increasing_of_deriv_on (fun s => - (K t s + alpha t * exp (B t - B s)))
                  (fun s => - F' s) a t (fun s _ _ => derivable_pt_lim_opp _ s _ (hd s))
                  hn t1) as k.
    cbn beta in k. rewrite !primitive_a in k.
    assert (e : B t - B t = 0) by cring_paths. rewrite e, exp_0 in k.
    assert (e0 : B t - 0 = B t) by cring_paths. rewrite e0 in k.
    pose proof (gronwall_general t t1 t2) as g.
    linarith.
  Qed.

End GronwallGeneral.

(** A constant [α = c] is nondecreasing, so [ψ ≤ c + ∫ₐᵗ β ψ] gives [ψ t ≤ c e^{B t}]. *)
Example gronwall_monotone_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (beta psi : R -> R) (cb : forall x, continuity_pt beta x)
    (cpsi : forall x, continuity_pt psi x) (a b c : R)
    (beta0 : forall s, a ≤ s -> s ≤ b -> 0 ≤ beta s)
    (h : forall t, a ≤ t -> t ≤ b
         -> psi t ≤ c + primitive (fun s => beta s * psi s)
                          (fun x => continuity_pt_mult _ _ x (cb x) (cpsi x)) a t)
    (t : R) (t1 : a ≤ t) (t2 : t ≤ b)
  : psi t ≤ c * exp (primitive beta cb a t).
Proof.
  exact (gronwall_monotone beta cb a (fun _ => c) psi (fun x => continuity_pt_const c x) cpsi b
           beta0 h (fun s u _ _ _ => Rle_refl c) t t1 t2).
Qed.
