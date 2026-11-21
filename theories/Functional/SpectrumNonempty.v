(** The spectrum of an element of a complex Banach algebra is nonempty
    ([spectrum_nonempty]), under the prime filter principle that the
    complex Hahn–Banach theorem takes. If [σ(a)] were empty, the
    resolvent [R z = (a − z 1)⁻¹] ([Resolvent.resolvent]) would be defined on all
    of [C]. It satisfies the resolvent identity
    [R w − R z = (w − z) R w R z] ([resolvent_identity]), so for a
    bounded functional [φ] the map [φ ∘ R] is entire with derivative
    [φ (R z R z)] ([resolvent_deriv]); and [(|z| − ‖a‖) ‖R z‖ ≤ 1]
    ([resolvent_decay]), so [φ ∘ R] tends to [0] at infinity
    ([resolvent_vanishing]). Hence [φ (R 0) = 0] for every such [φ], by
    [CLiouville.entire_vanishing_zero]; a norming functional of [R 0]
    ([NormingFunctional.norming_functional]) then gives [R 0 = 0],
    against [a R 0 = 1].

    Original. This follows Shapiro, MAT520 Lecture Notes (Princeton,
    typeset 2025-12-10), the nonemptiness part of Theorem 6.23,
    pp. 51–53 (p. 52 rendered), read for this file, with Theorem 6.20
    (p. 51), which its proof uses and which is not proved here. The
    differences: Shapiro shows [φ ∘ R] is bounded and entire, applies
    the Banach-valued Liouville theorem 6.20 to make [R] constant, and
    contradicts the derivative [R' = R²] computed on p. 52; here no
    global bound and no Banach-valued Liouville are needed, since [φ ∘ R] tends to [0] at infinity and so
    vanishes at [0] by Cauchy's estimate on one circle, and one
    functional, norming at [R 0], ends the proof. The derivative is that
    of the scalar map [φ ∘ R], as in Shapiro's weak form, with the bound
    [‖R w‖ ≤ 2 ‖R z‖] near [z] ([resolvent_near]) for its continuity.
    Shapiro's Hahn–Banach is free in ZFC; here it is the hypothesis
    [HasPrimeFilters] of [hahn_banach_complex].

    Contents:
    1. A functional of the resolvent is entire and vanishes at infinity
    2. The spectrum is nonempty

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
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Reals Require Import Positivity.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Algebra Require Import AlgebraOver.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Complex Require Import CDerivative.
From Quince.Complex Require Import CLiouville.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import NormedInstances.
From Quince.Functional Require Import BanachAlgebra.
From Quince.Functional Require Import BanachSpectrum.
From Quince.Functional Require Import NormingFunctional.
From Quince.Functional Require Import Resolvent.

Local Open Scope hierarchy_scope.

Section Nonempty.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {A : Type} `{Plus A, Mult A, Zero A, One A, Neg A, Scalar C A} (nrm : A -> R)
    `{!IsBanachAlgebra A Cmod nrm}.

  (** * 1. A functional of the resolvent is entire and vanishes at infinity *)

  Section Functional.

    Context (a : A) (ne : forall z, ~ spectrum a z).

    Context (phi : A -> C) `{!IsModuleHom (R := C) phi}
      (hphi : forall v, Cmod (phi v) ≤ nrm v).

    Lemma resolvent_quotient (z h : C) (hh : h <> 0)
      : (phi (resolvent nrm a ne (z + h)) - phi (resolvent nrm a ne z)) / h
        = phi (resolvent nrm a ne (z + h) * resolvent nrm a ne z).
    Proof.
      rewrite <- (modulehom_minus phi), resolvent_identity, (modulehom_scalar phi).
      assert (e : z + h - z = h) by cring_paths. rewrite e.
      change (scalar h ?v) with (h * v). cfield_paths. exact hh.
    Qed.

    (** [(φ ∘ R)' = φ (R R)]: Shapiro's [φ' = φ²], read through [φ]. *)
    Theorem resolvent_deriv (z : C)
      : C_derivable_pt_lim (fun w => phi (resolvent nrm a ne w)) z (phi (resolvent nrm a ne z * resolvent nrm a ne z)).
    Proof.
      intros eps he.
      set (r := nrm (resolvent nrm a ne z)).
      pose proof (normed_nonneg (abs := Cmod) (resolvent nrm a ne z)) as r0. fold r in r0.
      set (K := 2 * r * r * r).
      assert (K0 : 0 ≤ K) by (unfold K; positivity).
      assert (p1 : 0 < 2 * r + 2) by linarith.
      assert (p2 : 0 < K + 1) by linarith.
      set (d := Rmin (/ (2 * r + 2)) (eps / (K + 1))).
      assert (d0 : 0 < d) by (apply Rmin_pos; [exact (Rinv_pos _ p1) | positivity]).
      apply tr. exists d. split; [exact d0 |]. intros h hh hd.
      assert (eh : h - 0 = h) by cring_paths. rewrite eh in hd.
      pose proof (Rlt_le_trans _ _ _ hd (Rmin_l _ _)) as d1.
      pose proof (Rlt_le_trans _ _ _ hd (Rmin_r _ _)) as d2.
      pose proof (Cmod_nonneg h) as h0.
      pose proof (Rmult_lt_compat_r _ _ _ p1 d1) as m1.
      assert (i1 : / (2 * r + 2) * (2 * r + 2) = 1).
      { apply decfield_inv_l. intros e'. rewrite e' in p1. linarith. }
      rewrite i1 in m1.
      assert (ez : z + h - z = h) by cring_paths.
      assert (near : 2 * (Cmod (z + h - z) * r) ≤ 1).
      { rewrite ez.
        assert (q : Cmod h * (2 * r + 2) = 2 * (Cmod h * r) + 2 * Cmod h) by cring_paths.
        linarith. }
      pose proof (resolvent_near nrm a ne z (z + h) near) as nb. fold r in nb.
      rewrite (resolvent_quotient z h hh).
      rewrite <- (modulehom_minus phi), <- (balg_mult_minus_r Cmod nrm), resolvent_identity.
      refine (Rle_lt_trans _ _ _ (hphi _) _).
      refine (Rle_lt_trans _ _ _ (balg_submult Cmod nrm _ _) _).
      rewrite (normed_scalar (abs := Cmod)), ez. fold r.
      pose proof (balg_submult Cmod nrm (resolvent nrm a ne (z + h)) (resolvent nrm a ne z)) as s. fold r in s.
      pose proof (Rmult_le_compat_r _ _ _ r0 nb) as nb'.
      pose proof (Rmult_le_compat_l _ _ _ h0 (Rle_trans _ _ _ s nb')) as a1.
      pose proof (Rmult_le_compat_r _ _ _ r0 a1) as a2.
      pose proof (Rmult_lt_compat_r _ _ _ p2 d2) as m2.
      assert (i2 : eps / (K + 1) * (K + 1) = eps).
      { cfield_paths. intros e'. rewrite e' in p2. linarith. }
      rewrite i2 in m2.
      assert (q1 : Cmod h * (2 * r * r) * r = Cmod h * K) by (unfold K; cring_paths).
      assert (q2 : Cmod h * (K + 1) = Cmod h * K + Cmod h) by cring_paths.
      linarith.
    Qed.

    (** [|φ (R z)| ≤ ε] for [|z| > ‖a‖ + 1/ε]. *)
    Theorem resolvent_vanishing (eps : R) (he : 0 < eps)
      : merely {r : R & forall z, r < Cmod z -> Cmod (phi (resolvent nrm a ne z)) ≤ eps}.
    Proof.
      apply tr. exists (nrm a + / eps). intros z hz.
      refine (Rle_trans _ _ _ (hphi _) _).
      pose proof (resolvent_decay nrm a ne z) as D.
      set (Rz := resolvent nrm a ne z) in *.
      assert (g : / eps < Cmod z - nrm a) by linarith.
      pose proof (normed_nonneg (abs := Cmod) Rz) as n0.
      pose proof (Rmult_le_compat_r _ _ _ n0 (Rlt_le_incl _ _ g)) as m.
      pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ he) (Rle_trans _ _ _ m D)) as k.
      assert (e1 : eps * (/ eps * nrm Rz) = nrm Rz).
      { cfield_paths. intros e'. rewrite e' in he. linarith. }
      assert (e2 : eps * 1 = eps) by cring_paths.
      rewrite e1, e2 in k. exact k.
    Qed.

  End Functional.

  (** * 2. The spectrum is nonempty *)

  (** The nonemptiness part of Shapiro's Theorem 6.23. *)
  Theorem spectrum_nonempty `{!HasPrimeFilters ((A -> R) -> HProp)} (a : A)
    : merely {z : C & spectrum a z}.
  Proof.
    destruct (LEM (merely {z : C & spectrum a z}) _) as [m | n]; [exact m |].
    apply Empty_rec.
    pose (ne := fun z (s : spectrum a z) => n (tr (z; s))).
    set (x := resolvent nrm a ne 0).
    assert (hx : x <> 0).
    { intros e. pose proof (resolvent_l nrm a ne 0) as p. fold x in p.
      rewrite e, ring_mult_0_r in p. pose proof (ap nrm p) as q.
      rewrite (normed_norm_zero (K := C) Cmod nrm), (balg_norm_one Cmod nrm) in q.
      pose proof Rlt_0_1. linarith. }
    pose proof (norming_functional nrm x hx) as m. strip_truncations.
    destruct m as [phi [[hphi hx'] hb]].
    pose proof (entire_vanishing_zero _ _ (resolvent_deriv a ne phi hb)
                  (resolvent_vanishing a ne phi hb)) as z.
    cbn beta in z. fold x in z. rewrite hx' in z.
    exact (hx (normed_zero x (ap Re z))).
  Qed.

End Nonempty.
