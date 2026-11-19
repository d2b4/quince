(** Residues and poles: a map's residue at [p] is the integral around small
    circles, and it is the coefficient of the principal part ([residue_coefficient]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Definition 9.2.1 and Theorem
    9.2.2 (p. 144), read in the authors' PDF on the rendered page. A residue
    here is the value of the integral around small circles, which Beck's
    Corollary 8.3.9 gives for his coefficient [c₋₁].

    Contents:
    1. Poles and residues
    2. The residue is the principal part's coefficient

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations DecField Power CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus.
From Quince.Complex Require Import CDerivative CIntegral CPathIntegral CCircle CWinding
  CDiscPrimitive CCoefficient CAnalyticDeriv CPrincipalPart.
Local Open Scope hierarchy_scope.

Section Residue.

  (** * 1. Poles and residues *)

  (** [res] is the residue of [f] at [p]: the integral of [f] around every small
      circle about [p] is [2πi res]. *)
  Definition IsResidue `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (p res : C) : Type
    := merely {rho : R & ((0 < rho) * (forall s, 0 < s -> s ≤ rho
         -> has_path_integral f (Ccircle p s) (Ccircle' s) 0 (2 * pi)%hierarchy
              (C_of_R (2 * pi) * Ci * res)%hierarchy))%type}.

  (** Near [p], [f] is [g / (z - p)ᵐ] with [g] holomorphic. *)
  Definition IsPole `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (p : C) : Type
    := {m : nat & {g : C -> C & {g' : C -> C & {rho : R & ((0 < rho)
         * holomorphic_on (Cdisc p rho) g g'
         * (forall z, Cdisc p rho z -> z <> p -> f z = g z / npow (z - p) m))%type}}}}.

  (** [1 / (z - p)] has residue [1] at [p], and a pole there of order one. *)
  Example isresidue_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) : IsResidue (fun z => / (z - p)) p 1.
  Proof.
    apply tr. exists 1. refine (Rlt_0_1, fun s hs _ => _).
    assert (e : C_of_R (2 * pi) * Ci * 1 = C_of_R (2 * pi) * Ci) by cring_paths.
    rewrite e. exact (Ccircle_integral_inv p s hs).
  Qed.

  Example ispole_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) : IsPole (fun z => / (z - p)) p.
  Proof.
    refine (1%nat; (fun _ => 1; (fun _ => 0; (1; ((Rlt_0_1, fun z _ => _), fun z _ _ => _))))).
    - exact (C_derivable_pt_lim_const 1 z).
    - cbn [npow]. assert (e1 : (z - p) * 1 = z - p) by cring_paths. rewrite e1. cring_paths.
  Qed.

  (** * 2. The residue is the principal part's coefficient *)

  Lemma Ccircle_center_dist `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) (s : R) (hs : 0 < s) : Cmod (p - p) < s.
  Proof.
    assert (e : p - p = 0) by cring_paths. rewrite e, Cmod_0. exact hs.
  Qed.

  Lemma Cdisc_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) (rho s t : R) (hs : 0 ≤ s) (hl : s < rho)
    : Cdisc p rho (Ccircle p s t).
  Proof.
    unfold Cdisc. rewrite (Ccircle_dist p s t hs). exact hl.
  Qed.

  (** On a disc, a map with a derivative at every point integrates to [0] around
      a circle in it. *)
  Lemma Ccircle_integral_disc `{lem : ExcludedMiddle} `{ua : Univalence}
    (h : C -> C) (c : C) (rho r : R) (hr : 0 ≤ r) (hl : r < rho)
    (hh : forall z, Cdisc c rho z -> {l : C & C_derivable_pt_lim h z l})
    : has_path_integral h (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0.
  Proof.
    destruct (C_disc_values c rho (fun z l => C_derivable_pt_lim h z l) hh) as [h' hd].
    assert (dc : Cdisc c rho c).
    { unfold Cdisc. assert (e : c - c = 0) by cring_paths. rewrite e, Cmod_0. linarith. }
    exact (cauchy_disc h h' c c rho (fun z dz _ => hd z dz)
             (C_derivable_continuous _ _ _ (hd c dc))
             (Ccircle c r) (Ccircle' r) 0 (2 * pi) nil
             (Ccircle_piecewise c r) (Ccircle_closed c r)
             (fun t _ _ => Cdisc_circle c rho r t hr hl)).
  Qed.

  Lemma residue_coefficient `{lem : ExcludedMiddle} `{ua : Univalence}
    (f P h : C -> C) (p a res : C) (rho : R) (prho : 0 < rho)
    (hP : IsPrincipalPart p P a)
    (hh : forall z, Cdisc p rho z -> {l : C & C_derivable_pt_lim h z l})
    (he : forall z, Cdisc p rho z -> z <> p -> f z = P z + h z)
    (hres : IsResidue f p res)
    : a = res.
  Proof.
    pose proof two_pi_i_neq_0 as n2.
    destruct (C_decpaths a res) as [e | n]; [exact e | refine (Empty_rec _)].
    refine (Trunc_rec _ hres). intros [r0 [pr0 hr0]].
    pose proof (Rmin_pos _ _ prho pr0) as pm.
    pose proof (Rhalf_pos _ pm) as ps.
    pose proof (Rhalf_lt_self _ pm) as ls.
    pose proof (Rmin_l rho r0) as m1. pose proof (Rmin_r rho r0) as m2.
    set (s := Rmin rho r0 / 2) in *.
    assert (s1 : s < rho) by linarith.
    assert (s2 : s ≤ r0) by linarith.
    pose proof (Rlt_le_incl _ _ ps) as s0.
    pose proof (hr0 s ps s2) as I1.
    pose proof (snd (fst hP) p s (Ccircle_center_dist p s ps)) as IP.
    pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _ IP
                  (Ccircle_integral_disc h p rho s s0 s1 hh)) as L.
    assert (I2 : has_path_integral f (Ccircle p s) (Ccircle' s) 0 (2 * pi)
                   (C_of_R (2 * pi) * Ci * a)).
    { assert (e : C_of_R (2 * pi) * Ci * a + 1 * 0 = C_of_R (2 * pi) * Ci * a) by cring_paths.
      rewrite e in L.
      refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
      rewrite (he _ (Cdisc_circle p rho s t s0 s1) (Ccircle_center_neq p s t ps)). cring_paths. }
    pose proof (C_has_integral_unique _ _ _ _ _ I2 I1) as U.
    apply n.
    pose proof (decfield_inv_l _ n2) as ei.
    set (W := C_of_R (2 * pi) * Ci) in *.
    transitivity ((/ W * W) * a); [rewrite ei; cring_paths |].
    transitivity (/ W * (W * a)); [cring_paths | rewrite U].
    transitivity ((/ W * W) * res); [cring_paths | rewrite ei; cring_paths].
  Qed.

End Residue.
