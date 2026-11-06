(** A map with its principal part at [p] taken away ([pole_removed]): it has a
    derivative at [p], its derivatives elsewhere stay, and its residues and poles
    at other points are unchanged.

    Original; no source, as the step of the induction in
    Complex/CResidueTheorem.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations DecField Power.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListNoDup.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CDerivative CIntegral CPathIntegral CCircle CAnalyticDeriv
  CLaurent CPrincipalPart CResidue.
Local Open Scope hierarchy_scope.

Section Removed.

  Context `{ExcludedMiddle}.

  (** [f] with the principal part at [p] taken away, and the value at [p] from
      the holomorphic rest. *)
  Definition pole_removed (f P h : C -> C) (p z : C) : C
    := match C_decpaths z p with
       | inl _ => h p
       | inr _ => f z - P z
       end.

  Example pole_removed_at (f P h : C -> C) (p : C) : pole_removed f P h p p = h p.
  Proof.
    unfold pole_removed. destruct (C_decpaths p p) as [_ | n]; [reflexivity | destruct (n idpath)].
  Qed.

  Lemma pole_removed_off (f P h : C -> C) (p z : C) (n : z <> p)
    : pole_removed f P h p z = f z - P z.
  Proof.
    unfold pole_removed. destruct (C_decpaths z p) as [q | _]; [destruct (n q) | reflexivity].
  Qed.

  Lemma Cdist_pos (z p : C) (n : z <> p) : 0 < Cmod (z - p).
  Proof. exact (Cmod_pos _ (C_sub_neq z p n)). Qed.

  (** A point within [|z - p|] of [z] is not [p]. *)
  Lemma Cball_neq (z p u : C) (hu : Cmod (u - z) < Cmod (z - p)) : u <> p.
  Proof.
    intro e. rewrite e in hu.
    assert (e1 : p - z = - (z - p)) by cring_paths.
    rewrite e1, Cmod_neg in hu. exact (Rlt_irrefl _ hu).
  Qed.

  (** The map with [p] removed has a derivative at [p]. *)
  Lemma pole_removed_at_deriv (f P h : C -> C) (p : C) (rho : R) (prho : 0 < rho)
    (hh : forall z, Cdisc p rho z -> {l : C & C_derivable_pt_lim h z l})
    (he : forall z, Cdisc p rho z -> z <> p -> f z = P z + h z)
    : {l : C & C_derivable_pt_lim (pole_removed f P h p) p l}.
  Proof.
    destruct (hh p (Ccircle_center_dist p rho prho)) as [l hl].
    refine (l; C_derivable_pt_lim_ball _ _ p l rho prho (fun u hu => _) hl).
    destruct (C_decpaths u p) as [q | n].
    - rewrite q. exact (pole_removed_at f P h p)^.
    - rewrite (pole_removed_off _ _ _ _ _ n), (he u hu n). cring_paths.
  Qed.

  (** Off [p], it has a derivative where [f] has. *)
  Lemma pole_removed_off_deriv (f P h : C -> C) (p a z l : C) (hP : IsPrincipalPart p P a)
    (n : z <> p) (hf : C_derivable_pt_lim f z l)
    : {m : C & C_derivable_pt_lim (pole_removed f P h p) z m}.
  Proof.
    destruct (fst (fst hP) z n) as [m hm].
    refine (_; C_derivable_pt_lim_ball _ _ z _ _ (Cdist_pos z p n) (fun u hu => _)
                 (C_derivable_pt_lim_minus _ _ z _ _ hf hm)).
    exact (pole_removed_off _ _ _ _ _ (Cball_neq z p u hu))^.
  Qed.

  (** Another residue is unchanged. *)
  Lemma pole_removed_residue (f P h : C -> C) (p q a res : C) (hP : IsPrincipalPart p P a)
    (n : q <> p) (hres : IsResidue f q res)
    : IsResidue (pole_removed f P h p) q res.
  Proof.
    refine (Trunc_functor (-1) _ hres). intros [r0 [pr0 hr0]].
    pose proof (Cdist_pos q p n) as pd.
    assert (e1 : Cmod (p - q) = Cmod (q - p)).
    { assert (e : p - q = - (q - p)) by cring_paths. rewrite e, Cmod_neg. reflexivity. }
    pose proof (Rmin_pos _ _ pr0 (Rhalf_pos _ pd)) as pm.
    pose proof (Rmin_l r0 (Cmod (q - p) / 2)) as m1.
    pose proof (Rmin_r r0 (Cmod (q - p) / 2)) as m2.
    pose proof (Rhalf_lt_self _ pd) as h2.
    exists (Rmin r0 (Cmod (q - p) / 2)). refine (pm, fun s hs hl => _).
    assert (s1 : s ≤ r0) by linarith.
    assert (s2 : s < Cmod (p - q)) by (rewrite e1; linarith).
    pose proof (Rlt_le_incl _ _ hs) as s0.
    pose proof (path_integral_linear _ _ (- 1) _ _ _ _ _ _ (hr0 s hs s1) (snd hP q s s0 s2)) as L.
    assert (e : C_of_R (2 * pi) * Ci * res + - 1 * 0 = C_of_R (2 * pi) * Ci * res)
      by cring_paths.
    rewrite e in L.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
    assert (nc : Ccircle q s t <> p).
    { refine (Ccircle_misses q p s t s0 _). intro r. rewrite r in s2. exact (Rlt_irrefl _ s2). }
    rewrite (pole_removed_off _ _ _ _ _ nc). cring_paths.
  Qed.

  (** Another pole stays a pole. *)
  Lemma pole_removed_pole (f P h : C -> C) (p q a : C) (hP : IsPrincipalPart p P a)
    (n : q <> p) (hpole : IsPole f q)
    : IsPole (pole_removed f P h p) q.
  Proof.
    destruct hpole as [m [g [g' [r0 [[pr0 hg] he]]]]].
    pose proof (Cdist_pos q p n) as pd.
    pose proof (Rmin_pos _ _ pr0 pd) as pm.
    pose proof (Rmin_l r0 (Cmod (q - p))) as m1.
    pose proof (Rmin_r r0 (Cmod (q - p))) as m2.
    set (rho := Rmin r0 (Cmod (q - p))) in *.
    assert (away : forall z, Cdisc q rho z -> z <> p).
    { intros z dz. unfold Cdisc in dz. exact (Cball_neq q p z (Rlt_le_trans _ _ _ dz m2)). }
    assert (dG : forall z, Cmod (z - q) < rho
                 -> {l : C & C_derivable_pt_lim (fun w => g w - P w * npow (w - q) m) z l}).
    { intros z dz.
      destruct (fst (fst hP) z (away z dz)) as [l hl].
      exact (_; C_derivable_pt_lim_minus _ _ z _ _ (hg z (Rlt_le_trans _ _ _ dz m1))
                  (C_derivable_pt_lim_mult _ _ z _ _ hl (C_derivable_npow_sub q m z))). }
    destruct (C_disc_values q rho _ dG) as [G' hG'].
    refine (m; (fun w => g w - P w * npow (w - q) m; (G'; (rho; ((pm, hG'), fun z dz nz => _))))).
    rewrite (pole_removed_off _ _ _ _ _ (away z dz)),
      (he z (Rlt_le_trans _ _ _ dz m1) nz).
    pose proof (decfield_inv_l _ (Cnpow_neq_0 _ (C_sub_neq z q nz) m)) as ei.
    set (X := npow (z - q) m) in *.
    transitivity (g z / X - P z * (/ X * X)); [rewrite ei; cring_paths | cring_paths].
  Qed.

End Removed.
