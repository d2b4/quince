(** The increment of a Fréchet-differentiable map, its continuity at the
    point, the chain rule, and maps that agree near a point.

    If [f] has the derivative [L] at [x], then [‖f (x + h) - f x‖ ≤ C ‖h‖]
    for small [h] ([fderiv_increment]), so [f] is continuous at [x]
    ([fderiv_continuous]). With [k = f (x + h) - f x], the remainder of
    [g ∘ f] is [r_g k + M (r_f h)] ([fremainder_compose]), and the increment
    bound makes both small against [h] ([fderiv_compose]). Maps that agree
    near [x] have the same derivative there ([fderiv_local]), which lets a
    total map stand for a map on a ball.

    The results take [ExcludedMiddle] but no choice.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), section 2.1, p. 4, and 2.1.4, p. 5, for
    the statements, there for [f : U → V] and [g : V → G] on open sets of
    Banach spaces, here for total maps between normed spaces;
    Analysis/VecChainRule is the proof on [Rⁿ] it follows.

    Contents:
    1. The increment and continuity
    2. The chain rule
    3. Maps that agree near a point

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.
From Quince.Differential Require Import FDeriv.

Local Open Scope hierarchy_scope.

Section FDerivChain.

  Context {E F G : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} `{Plus G} `{Zero G} `{Neg G} `{Scalar R G} (nE : E -> R) (nF : F -> R)
    (nG : G -> R).

  (** * 1. The increment and continuity *)

  Lemma fremainder_split `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (f : E -> F) (x : E) (L : E -> F) (h : E)
    : f (x + h) - f x = fremainder f x L h + L h.
  Proof.
    exact (group_inv_op_cancel_r (op := plus) _ _)^.
  Qed.

  Lemma fderiv_increment `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
    : merely {d : R & {C : R & prod (prod (0 < d) (0 ≤ C))
        (forall h, nE h < d -> nF (f (x + h) - f x) ≤ C * nE h)}}.
  Proof.
    destruct hf as [lf sf].
    pose proof (bounded_const nE nF L) as bL.
    refine (Trunc_rec _ bL). intros [c [pc hc]].
    refine (Trunc_functor (-1) _ (sf 1 Rlt_0_1)). intros [d [pd h1]].
    refine (d; (1 + c; ((pd, _), fun h hh => _))); [linarith |].
    rewrite (fremainder_split f x L h).
    pose proof (normed_triangle (abs := Rabs) (nrm := nF) (fremainder f x L h) (L h)) as t.
    pose proof (h1 h hh) as b1. rewrite Rmult_1_l in b1.
    pose proof (hc h) as b2.
    assert (k : (1 + c) * nE h = nE h + c * nE h) by cring_paths.
    rewrite k. linarith.
  Qed.

  Theorem fderiv_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
    : forall eps : R, 0 < eps
      -> merely {d : R & prod (0 < d) (forall h, nE h < d -> nF (f (x + h) - f x) < eps)}.
  Proof.
    intros eps pe.
    refine (Trunc_functor (-1) _ (fderiv_increment f x L hf)). intros [d [C [[pd pC] b]]].
    assert (pC1 : 0 < C + 1) by linarith.
    pose proof (Rdiv_pos _ _ pe pC1) as pq.
    refine (Rmin d (eps / (C + 1)); (Rmin_pos _ _ pd pq, fun h hh => _)).
    pose proof (b h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as b1.
    pose proof (Rmult_lt_compat_l _ _ _ pC1 (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b2.
    assert (e1 : (C + 1) * (eps / (C + 1)) = eps).
    { cfield_paths. repeat split; positivity. }
    assert (e2 : (C + 1) * nE h = C * nE h + nE h) by cring_paths.
    rewrite e1, e2 in b2.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h).
    linarith.
  Qed.

  (** * 2. The chain rule *)

  Lemma fremainder_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      (f : E -> F) (g : F -> G) (x : E) (L : E -> F) (M : F -> G)
    `{!IsModuleHom (R := R) M} (h : E)
    : fremainder (fun y => g (f y)) x (fun v => M (L v)) h
      = fremainder g (f x) M (f (x + h) - f x) + M (fremainder f x L h).
  Proof.
    unfold fremainder.
    assert (e : f x + (f (x + h) - f x) = f (x + h)).
    { refine (abgroup_comm (op := plus) _ _ @ _).
      exact (group_inv_op_cancel_r (op := plus) _ _). }
    rewrite e, (modulehom_minus M (f (x + h) - f x) (L h)).
    refine (_ @ sg_assoc (op := plus) _ _ _).
    refine (ap (plus _) _).
    exact (group_inv_op_cancel_l (op := plus) _ _)^.
  Qed.

  Theorem fderiv_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      (f : E -> F) (g : F -> G) (x : E) (L : E -> F) (M : F -> G)
    (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nF nG g (f x) M)
    : HasFDerivAt nE nG (fun y => g (f y)) x (fun v => M (L v)).
  Proof.
    pose proof (fderiv_increment f x L hf) as inc.
    destruct hf as [lf sf], hg as [lg sg].
    refine (isboundedlinear_compose nE nF nG L M, fun eps pe => _).
    pose proof (bounded_const nF nG M) as bM.
    refine (Trunc_rec _ bM). intros [cM [pM hM]].
    refine (Trunc_rec _ inc). intros [d1 [C [[pd1 pC] h1]]].
    assert (pC1 : 0 < C + 1) by linarith.
    assert (pM1 : 0 < cM + 1) by linarith.
    pose proof (Rdiv_pos _ _ pe (Rmult_lt_0_compat _ _ Rlt_0_2 pC1)) as pe1.
    pose proof (Rdiv_pos _ _ pe (Rmult_lt_0_compat _ _ Rlt_0_2 pM1)) as pe2.
    set (e1 := eps / (2 * (C + 1))) in *. set (e2 := eps / (2 * (cM + 1))) in *.
    refine (Trunc_rec _ (sg e1 pe1)). intros [d2 [pd2 h2]].
    refine (Trunc_rec _ (sf e2 pe2)). intros [d3 [pd3 h3]].
    pose proof (Rdiv_pos _ _ pd2 pC1) as pd2'.
    apply tr. exists (Rmin d1 (Rmin (d2 / (C + 1)) d3)).
    refine (Rmin_pos _ _ pd1 (Rmin_pos _ _ pd2' pd3), fun h hh => _).
    pose proof (Rlt_le_trans _ _ _ hh (Rmin_l _ _)) as hh1.
    pose proof (Rlt_le_trans _ _ _ (Rlt_le_trans _ _ _ hh (Rmin_r _ _)) (Rmin_l _ _)) as hh2.
    pose proof (Rlt_le_trans _ _ _ (Rlt_le_trans _ _ _ hh (Rmin_r _ _)) (Rmin_r _ _)) as hh3.
    rewrite (fremainder_compose f g x L M h).
    set (k := f (x + h) - f x).
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) h) as n0.
    pose proof (h1 h hh1) as b1. change (nF k ≤ C * nE h) in b1.
    assert (e3 : (C + 1) * nE h = C * nE h + nE h) by cring_paths.
    assert (kd : nF k < d2).
    { pose proof (Rmult_lt_compat_l _ _ _ pC1 hh2) as q.
      assert (q1 : (C + 1) * (d2 / (C + 1)) = d2).
      { cfield_paths. repeat split; positivity. }
      rewrite q1, e3 in q. linarith. }
    assert (b1' : nF k ≤ (C + 1) * nE h).
    { rewrite e3. linarith. }
    pose proof (Rle_trans _ _ _ (h2 k kd) (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pe1) b1'))
      as b2'.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe2) n0) as b0.
    pose proof (Rle_trans _ _ _ (hM (fremainder f x L h)) (Rmult_le_compat_l _ _ _ pM (h3 h hh3))) as b3.
    assert (k1 : e1 * ((C + 1) * nE h) = eps / 2 * nE h).
    { unfold e1. cfield_paths. repeat split; positivity. }
    assert (k2 : cM * (e2 * nE h) + e2 * nE h = eps / 2 * nE h).
    { unfold e2. cfield_paths. repeat split; positivity. }
    assert (k3 : eps / 2 * nE h + eps / 2 * nE h = eps * nE h).
    { cfield_paths. repeat split; positivity. }
    pose proof (normed_triangle (abs := Rabs) (nrm := nG) (fremainder g (f x) M k)
                  (M (fremainder f x L h))) as t.
    rewrite k1 in b2'.
    linarith.
  Qed.

  (** * 3. Maps that agree near a point *)

  Theorem fderiv_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (f g : E -> F) (x : E) (L : E -> F) (r : R) (pr : 0 < r)
    (e : forall h, nE h < r -> f (x + h) = g (x + h)) (hf : HasFDerivAt nE nF f x L)
    : HasFDerivAt nE nF g x L.
  Proof.
    destruct hf as [lf sf]. refine (lf, fun eps pe => _).
    assert (ex : f x = g x).
    { assert (z : nE 0 < r).
      { rewrite (normed_norm_zero Rabs nE). exact pr. }
      pose proof (e 0 z) as e0.
      rewrite (monoid_unit_r (op := plus) x) in e0. exact e0. }
    refine (Trunc_functor (-1) _ (sf eps pe)). intros [d [pd h1]].
    refine (Rmin d r; (Rmin_pos _ _ pd pr, fun h hh => _)).
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as b.
    unfold fremainder in b |- *.
    rewrite <- ex, <- (e h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))). exact b.
  Qed.

End FDerivChain.
