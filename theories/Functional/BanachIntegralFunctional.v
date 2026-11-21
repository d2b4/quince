(** A bounded linear functional [φ : V -> C] commutes with the integral
    of a uniformly continuous map into a complex Banach space: if [I] is
    the integral of [f] on [[a, b]], then [φ ∘ f] has section 25's
    scalar integral [φ I] there ([has_vec_integral_functional]). The
    real and imaginary parts of [φ ∘ f] are uniformly continuous, so
    their Riemann sums on equal pieces converge to their integrals
    ([RiemannSumLimit.riemann_sum_converges]); those sums are the parts
    of [φ] of the sums of [f] ([vec_riemann_sum_functional]), which
    converge to [φ I] since [|φ x| ≤ K ‖x‖].

    Written here, following Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), Lemma 6.13, p. 50, read for this file: its
    forward direction, for [f] uniformly continuous rather than
    continuous, and with the integral of Definition 6.12 taken along
    equal pieces (BanachIntegral). Shapiro refers to Rudin 3.27 for the
    proof; the converse, which Shapiro leaves to the reader, is not
    proved here.

    Contents:
    1. Sums through a functional
    2. The functional commutes with the integral

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import UniformContinuity.
From Quince.Analysis Require Import Integral.
From Quince.Analysis Require Import RiemannSum.
From Quince.Analysis Require Import RiemannSumLimit.
From Quince.Analysis Require Import LipschitzIntegrable.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Complex Require Import CIntegral.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachRiemann.
From Quince.Functional Require Import BanachIntegral.

Local Open Scope hierarchy_scope.

Section BanachIntegralFunctional.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsBanachModule V Cmod nrm}.

  Context (phi : V -> C) `{!IsModuleHom (R := C) phi} (K : R) (hK : 0 ≤ K)
    (hphi : forall x, Cmod (phi x) ≤ K * nrm x).

  (** * 1. Sums through a functional *)

  (** The parts of [φ] of a sum of [f] are the real Riemann sums of the
      parts of [φ ∘ f]. *)
  Lemma vec_riemann_sum_functional (f : R -> V) (a h : R) (n : nat)
    : prod (Re (phi (vec_riemann_sum f a h n)) = riemann_sum (fun t => Re (phi (f t))) a h n)
           (Im (phi (vec_riemann_sum f a h n)) = riemann_sum (fun t => Im (phi (f t))) a h n).
  Proof.
    revert a. induction n as [| n IH]; intro a.
    - cbn [vec_riemann_sum riemann_sum]. rewrite (modulehom_zero phi). split; reflexivity.
    - cbn [vec_riemann_sum].
      rewrite riemann_sum_S, riemann_sum_S, (modulehom_plus phi), (modulehom_scalar phi).
      destruct (IH (a + h)) as [p q].
      change (scalar (C_of_R h) (phi (f a))) with (C_of_R h * phi (f a)).
      rewrite <- p, <- q. split; cbn; cring_paths.
  Qed.

  (** * 2. The functional commutes with the integral *)

  (** One real part [p] of [φ ∘ f] ([Re] or [Im]) is integrable with
      integral [p (φ I)]. *)
  Lemma has_vec_integral_part (p : C -> R) (pm : forall z w, p (z - w) = p z - p w)
    (pl : forall z, Rabs (p z) ≤ Cmod z) (f : R -> V) (a b : R) (I : V) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab nrm f a b) (hI : has_vec_integral nrm f a b I)
    (ps : forall n, p (phi (vec_riemann_seq f a b n))
                    = riemann_sum (fun t => p (phi (f t))) a ((b - a) / INR (S n)) (S n))
    : {pr : Riemann_integrable (fun t => p (phi (f t))) a b & RiemannInt _ a b pr = p (phi I)}.
  Proof.
    assert (close : forall x y, Rabs (p (phi x) - p (phi y)) ≤ K * nrm (x - y)).
    { intros x y. rewrite <- pm, <- (modulehom_minus phi).
      exact (Rle_trans _ _ _ (pl _) (hphi _)). }
    assert (hK1 : 0 < K + 1) by linarith.
    assert (nK : K + 1 <> 0) by exact (fun z => Rlt_irrefl _ (Rlt_rewrite_r z hK1)).
    assert (small : forall e, 0 < e -> {e' : R & prod (0 < e') (K * e' < e)}).
    { intros e he. exists (e / (K + 1)).
      assert (ee : (K + 1) * (e / (K + 1)) = e) by (cfield_paths; exact nK).
      assert (pos : 0 < e / (K + 1)).
      { apply (Rmult_lt_reg_l _ _ _ hK1). rewrite ee.
        assert (z : (K + 1) * 0 = 0) by cring_paths. rewrite z. exact he. }
      split; [exact pos |].
      assert (ee' : K * (e / (K + 1)) + e / (K + 1) = (K + 1) * (e / (K + 1))) by cring_paths.
      rewrite ee in ee'. linarith. }
    assert (hup : uniform_continuity_ab (fun t => p (phi (f t))) a b).
    { intros e he. destruct (small e he) as [e' [he' ke]].
      refine (Trunc_functor (-1) _ (hu e' he')). intros [d [hd m]].
      refine (d; (hd, fun y z k1 k2 k3 k4 k5 => _)).
      refine (Rle_lt_trans _ _ _ (close (f y) (f z)) (Rle_lt_trans _ _ _ _ ke)).
      exact (Rmult_le_compat_l _ _ _ hK (Rlt_le_incl _ _ (m y z k1 k2 k3 k4 k5))). }
    exists (uniform_continuity_integrable _ a b hab hup).
    refine (UL_sequence _ _ _ (riemann_sum_converges _ a b hab hup _) _).
    intros eps heps. destruct (small eps heps) as [e' [he' ke]].
    refine (Trunc_functor (-1) _ (hI e' he')). intros [N hN]. exists N. intros n hn.
    unfold Rdist. rewrite <- ps.
    refine (Rle_lt_trans _ _ _ (close _ _) (Rle_lt_trans _ _ _ _ ke)).
    rewrite (normed_minus_sym Cmod nrm).
    exact (Rmult_le_compat_l _ _ _ hK (Rlt_le_incl _ _ (hN n hn))).
  Qed.

  (** [φ (∫ f) = ∫ φ ∘ f]. *)
  Theorem has_vec_integral_functional (f : R -> V) (a b : R) (I : V) (hab : a ≤ b)
    (hu : vec_uniform_continuity_ab nrm f a b) (hI : has_vec_integral nrm f a b I)
    : C_has_integral (fun t => phi (f t)) a b (phi I).
  Proof.
    assert (rm : forall z w : C, Re (z - w) = Re z - Re w)
      by (intros [x y] [x' y']; cbn; cring_paths).
    assert (im : forall z w : C, Im (z - w) = Im z - Im w)
      by (intros [x y] [x' y']; cbn; cring_paths).
    destruct (has_vec_integral_part Re rm Rabs_Re_le f a b I hab hu hI
                (fun n => fst (vec_riemann_sum_functional f a _ (S n)))) as [pr1 e1].
    destruct (has_vec_integral_part Im im Rabs_Im_le f a b I hab hu hI
                (fun n => snd (vec_riemann_sum_functional f a _ (S n)))) as [pr2 e2].
    exists (pr1, pr2). apply path_C; assumption.
  Qed.

End BanachIntegralFunctional.
