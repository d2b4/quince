(** The residue theorem on a circle, for finitely many isolated singularities
    inside it, poles or essential ([residue_theorem_circle]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Theorem 9.2.2 (p. 144), read in
    the authors' PDF on the rendered page. Beck takes any path homotopic to [0]
    in a region, and subdivides it into circles around the singularities; Beck
    proves that only finitely many lie inside the path, and allows others outside
    it. Here the path is a circle, the singularities are a given list, all inside
    it, and [f] has a derivative everywhere else on a larger disc. Each
    singularity is taken away in turn by subtracting its principal part (Complex/CIsolatedSplit, Complex/CPoleRemoved).
    The singularities are listed without repetition, since a repeated one would
    count its residue twice.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListNoDup.
From Quince.Analysis Require Import Pi Complex ComplexModulus ComplexExp.
From Quince.Complex Require Import CDerivative CIntegral CPathIntegral CCircle CWinding
  CPowerDerivative CPrincipalPart CResidue CPoleRemoved CIsolatedSplit.
Local Open Scope hierarchy_scope.

Section ResidueTheorem.

  (** A point off a finite list is a positive distance from all of it. *)
  Lemma list_isolated `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) (ps : list C) (hn : forall q, InList q ps -> q <> p)
    : {d : R & ((0 < d) * (forall q, InList q ps -> d ≤ Cmod (q - p)))%type}.
  Proof.
    induction ps as [| x ps IH].
    - exact (1; (Rlt_0_1, fun q i => Empty_rec i)).
    - destruct (IH (fun q i => hn q (inr i))) as [d [pd hd]].
      pose proof (Cdist_pos x p (hn x (inl idpath))) as px.
      refine (Rmin (Cmod (x - p)) d; (Rmin_pos _ _ px pd, fun q i => _)).
      destruct i as [e | j].
      + destruct e. exact (Rmin_l _ _).
      + exact (Rle_trans _ _ _ (Rmin_r _ _) (hd q j)).
  Qed.

  Lemma residue_aux `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0) (res : C -> C) (ps : list C)
    : forall (f : C -> C)
        (hd : list_nodup ps)
        (hin : forall p, InList p ps -> Cmod (p - c) < r)
        (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
              -> {l : C & C_derivable_pt_lim f z l})
        (hres : forall p, InList p ps -> IsResidue f p (res p)),
      has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 ps).
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    induction ps as [| p ps IH]; intros f hd hin hf hres.
    - assert (e : C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 nil = (0 : C))
        by (cbn [fold_right]; cring_paths).
      rewrite e.
      exact (Ccircle_integral_disc f c R0 r hr0 hrR (fun z dz => hf z dz (fun _ i => Empty_rec i))).
    - destruct hd as [np hd].
      pose proof (fun q (i : InList q ps) => (inr i : InList q (p :: ps))) as tl.
      pose proof (inl idpath : InList p (p :: ps)) as hp.
      assert (nq : forall q, InList q ps -> q <> p).
      { intros q i e. apply np. rewrite <- e. exact i. }
      destruct (list_isolated p ps nq) as [d [pd hd']].
      pose proof (hin p hp) as ip.
      assert (pR : 0 < R0 - Cmod (p - c)) by linarith.
      pose proof (Rmin_pos _ _ pR pd) as pm.
      pose proof (Rmin_l (R0 - Cmod (p - c)) d) as m1.
      pose proof (Rmin_r (R0 - Cmod (p - c)) d) as m2.
      assert (hfp : forall z, Cdisc p (Rmin (R0 - Cmod (p - c)) d) z -> z <> p
                    -> {l : C & C_derivable_pt_lim f z l}).
      { intros z dz n.
        assert (dc : Cdisc c R0 z).
        { unfold Cdisc in *. pose proof (Cmod_triangle (z - p) (p - c)) as T.
          assert (e : z - p + (p - c) = z - c) by cring_paths.
          rewrite e in T. linarith. }
        refine (hf z dc (fun q i => _)).
        destruct i as [e | j].
        - intro ez. apply n. exact (ez @ e^).
        - intro ez. pose proof (hd' q j) as K. rewrite <- ez in K. unfold Cdisc in dz.
          linarith. }
      destruct (isolated_split f p _ pm hfp) as [P [a [h [rho [[[prho hP] hh] he']]]]].
      pose proof (residue_coefficient f P h p a _ rho prho hP hh he' (hres p hp)) as ea.
      assert (hf1 : forall z, Cdisc c R0 z -> (forall q, InList q ps -> z <> q)
                    -> {l : C & C_derivable_pt_lim (pole_removed f P h p) z l}).
      { intros z dz nz.
        destruct (C_decpaths z p) as [q | n].
        - rewrite q. exact (pole_removed_at_deriv f P h p rho prho hh he').
        - assert (na : forall q, InList q (p :: ps) -> z <> q).
          { intros q [e | j].
            - intro ez. apply n. exact (ez @ e^).
            - exact (nz q j). }
          destruct (hf z dz na) as [l hl].
          exact (pole_removed_off_deriv f P h p a z l hP n hl). }
      pose proof (IH (pole_removed f P h p) hd (fun q i => hin q (tl q i)) hf1
                    (fun q i => pole_removed_residue f P h p q a _ hP (nq q i) (hres q (tl q i))))
        as I1.
      pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _ I1 (snd (fst hP) c r (hin p hp))) as L.
      cbn [fold_right].
      assert (e : C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 ps
                  + 1 * (C_of_R (2 * pi) * Ci * a)
                  = C_of_R (2 * pi) * Ci * (res p + fold_right (fun p s => res p + s) 0 ps)).
      { rewrite ea. cring_paths. }
      rewrite e in L.
      refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun t => _) L).
      assert (nc : Ccircle c r t <> p).
      { refine (Ccircle_misses c p r t hr0 _). intro q. pose proof (hin p hp) as l.
        rewrite q in l. exact (Rlt_irrefl _ l). }
      rewrite (pole_removed_off _ _ _ _ _ nc). cring_paths.
  Qed.

  (** Beck, Theorem 9.2.2, on a circle, for a given list of singularities inside it
      and none elsewhere in the disc of radius [R0]. *)
  Theorem residue_theorem_circle `{lem : ExcludedMiddle} `{ua : Univalence}
    (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (ps : list C) (res : C -> C) (hd : list_nodup ps)
    (hin : forall p, InList p ps -> Cmod (p - c) < r)
    (hf : forall z, Cdisc c R0 z -> (forall p, InList p ps -> z <> p)
          -> C_derivable_pt_lim f z (f' z))
    (hres : forall p, InList p ps -> IsResidue f p (res p))
    : has_path_integral f (Ccircle c r) (Ccircle' r) 0 (2 * pi)
        (C_of_R (2 * pi) * Ci * fold_right (fun p s => res p + s) 0 ps).
  Proof.
    exact (residue_aux c R0 r hr hrR res ps f hd hin
             (fun z dz nz => (_; hf z dz nz)) hres).
  Qed.

End ResidueTheorem.

(** One simple pole: the integral of [1 / (z - p)] is [2πi]. *)
Example residue_theorem_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (c p : C) (r : R) (hr : 0 < r)
  (hp : Cmod (p - c) < r)
  : has_path_integral (fun z => / (z - p)) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * fold_right (fun _ s => 1 + s) 0 (p :: nil)).
Proof.
  assert (lt : r < r + 1) by (pose proof Rlt_0_1; linarith).
  refine (residue_aux c (r + 1) r hr lt (fun _ => 1) (p :: nil) _ (_, tt) _ _ _).
  - intros [].
  - intros q [e | []]. destruct e. exact hp.
  - intros z _ nz.
    exact (C_derivable_inv_sub_id p z (nz p (inl idpath))).
  - intros q [e | []]. destruct e. exact (isresidue_inv p).
Qed.

(** One essential singularity: the integral of [exp (1 / (z - p))] is [2πi]. *)
Example residue_theorem_exp_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (c p : C) (r : R) (hr : 0 < r)
  (hp : Cmod (p - c) < r)
  : has_path_integral (fun z => Cexp (/ (z - p))) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
      (C_of_R (2 * pi) * Ci * fold_right (fun _ s => 1 + s) 0 (p :: nil)).
Proof.
  assert (lt : r < r + 1) by (pose proof Rlt_0_1; linarith).
  refine (residue_aux c (r + 1) r hr lt (fun _ => 1) (p :: nil) _ (_, tt) _ _ _).
  - intros [].
  - intros q [e | []]. destruct e. exact hp.
  - intros z _ nz.
    pose proof (nz p (inl idpath)) as n.
    destruct (C_derivable_inv_sub_id p z n) as [l hl].
    exact (_; C_derivable_pt_lim_comp _ Cexp z _ _ hl (C_derivable_pt_lim_Cexp _)).
  - intros q [e | []]. destruct e. exact (isresidue_exp_inv p).
Qed.
