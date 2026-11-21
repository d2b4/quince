(** The Fréchet derivative between real normed spaces. [f : E -> F] has
    the derivative [L] at [x] when [L] is bounded linear and the remainder
    [fremainder f x L h = f (x + h) - f x - L h] is small against [h]: for
    every [ε > 0], merely some [δ > 0] has [‖r h‖ ≤ ε ‖h‖] when [‖h‖ < δ]
    ([HasFDerivAt]). This is section 5's [HasDerivativeAt] with norms in
    place of squared dot products, and FDerivEuclid proves the two agree
    on [Rⁿ].

    The derivative is unique: [L - L'] is small against every [h] near [0],
    and a linear map sees the whole space in a small ball. Constants,
    bounded linear maps, sums and scalar multiples are differentiable.
    FDerivChain has continuity and the chain rule.

    The results take [ExcludedMiddle] and, through the reals, [Univalence], but no
    choice. The [Funext] of [fderiv_unique], whose conclusion is an equality of
    functions, comes from [Univalence].

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), section 2.1, p. 4, its definition,
    Exercise 6 and the example of a linear map, and 2.1.1, p. 4, for the
    statements. Wang's [f] is a map on an open [U ⊂ E] between Banach
    spaces; here [f] is total on [E] and the spaces are normed, and
    FDerivChain's [fderiv_local] passes a derivative between maps that
    agree near the point. Mathlib's [HasFDerivAt] and Coquelicot's
    [filterdiff] for the shape.

    Contents:
    1. The remainder and the derivative
    2. Uniqueness
    3. Constants, bounded linear maps, sums and scalars
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities MinMax Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Analysis Require Import Sequences.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear.

Local Open Scope hierarchy_scope.

(** * 1. The remainder and the derivative *)

Definition fremainder {E F : Type} `{Plus E} `{Plus F, Neg F} (f : E -> F) (x : E) (L : E -> F)
  (h : E) : F
  := f (x + h) - f x - L h.

Definition fsmall {E F : Type} `{Plus E} `{Plus F, Neg F} (nE : E -> R) (nF : F -> R)
  (f : E -> F) (x : E) (L : E -> F) : Type
  := forall eps : R, 0 < eps
     -> merely {d : R & prod (0 < d)
          (forall h, nE h < d -> nF (fremainder f x L h) ≤ eps * nE h)}.

Definition HasFDerivAt {E F : Type} `{Plus E, Scalar R E} `{Plus F, Neg F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (f : E -> F) (x : E) (L : E -> F) : Type
  := prod (IsBoundedLinear (K := R) nE nF L) (fsmall nE nF f x L).

Section FDeriv.

  Context {E F G : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} `{Plus G} `{Zero G} `{Neg G} `{Scalar R G} (nE : E -> R) (nF : F -> R)
    (nG : G -> R).

  (** * 2. Uniqueness *)

  (** At [h = t v], with [t] small enough to put [h] in both balls, the
      triangle inequality bounds [t ‖L v - L' v‖] by [2 ε t ‖v‖]. Dividing by
      [t] removes the ball. *)
  Lemma fsmall_diff_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (x : E) (L L' : E -> F) `{!IsModuleHom (R := R) L}
    `{!IsModuleHom (R := R) L'} (s : fsmall nE nF f x L) (s' : fsmall nE nF f x L')
    (v : E) (eps : R) (pe : 0 < eps)
    : nF (L v - L' v) ≤ (eps + eps) * nE v.
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) v) as nv.
    assert (pm : 0 < nE v + 1) by linarith.
    refine (Trunc_rec _ (s eps pe)). intros [d1 [pd1 h1]].
    refine (Trunc_rec _ (s' eps pe)). intros [d2 [pd2 h2]].
    pose proof (Rmin_pos _ _ pd1 pd2) as pd.
    set (d := Rmin d1 d2) in *.
    pose proof (Rdiv_pos _ _ pd pm) as pt.
    set (t := d / (nE v + 1)) in *.
    assert (nh : nE (scalar t v) = t * nE v).
    { rewrite (normed_scalar (abs := Rabs) (nrm := nE)).
      exact (ap (fun a => a * nE v) (Rabs_pos_eq _ (Rlt_le_incl _ _ pt))). }
    assert (small : t * nE v < d).
    { assert (e1 : t * (nE v + 1) = d).
      { unfold t. cfield_paths. repeat split; positivity. }
      assert (e2 : t * (nE v + 1) = t * nE v + t) by cring_paths.
      rewrite e2 in e1. linarith. }
    assert (s1 : nE (scalar t v) < d1).
    { rewrite nh. exact (Rlt_le_trans _ _ _ small (Rmin_l _ _)). }
    assert (s2 : nE (scalar t v) < d2).
    { rewrite nh. exact (Rlt_le_trans _ _ _ small (Rmin_r _ _)). }
    pose proof (h1 _ s1) as b1. pose proof (h2 _ s2) as b2.
    unfold fremainder in b1, b2. rewrite nh in b1, b2.
    pose proof (normed_minus_split Rabs nF (L (scalar t v)) (f (x + scalar t v) - f x)
                  (L' (scalar t v))) as tri.
    rewrite (normed_minus_sym Rabs nF (L (scalar t v)) (f (x + scalar t v) - f x)) in tri.
    assert (e3 : L (scalar t v) - L' (scalar t v) = scalar t (L v - L' v)).
    { rewrite (modulehom_scalar L), (modulehom_scalar L'), scalar_plus_r, scalar_neg_r.
      reflexivity. }
    rewrite e3, (normed_scalar (abs := Rabs) (nrm := nF)),
      (Rabs_pos_eq _ (Rlt_le_incl _ _ pt)) in tri.
    apply (Rmult_le_reg_l _ _ _ pt).
    assert (e4 : t * ((eps + eps) * nE v) = eps * (t * nE v) + eps * (t * nE v)) by cring_paths.
    rewrite e4. linarith.
  Qed.

  Lemma fsmall_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (x : E) (L L' : E -> F) `{!IsModuleHom (R := R) L}
    `{!IsModuleHom (R := R) L'} (s : fsmall nE nF f x L) (s' : fsmall nE nF f x L') (v : E)
    : L v = L' v.
  Proof.
    pose proof (normed_nonneg (abs := Rabs) (nrm := nE) v) as nv.
    assert (pm : 0 < nE v + 1) by linarith.
    assert (key : forall e : R, 0 < e -> nF (L v - L' v) < e).
    { intros e pe.
      pose proof (Rdiv_pos _ _ pe (Rmult_lt_0_compat _ _ Rlt_0_2 pm)) as pq.
      set (q := e / (2 * (nE v + 1))) in *.
      pose proof (fsmall_diff_bound f x L L' s s' v q pq) as b.
      assert (e1 : (q + q) * (nE v + 1) = e).
      { unfold q. cfield_paths. repeat split; positivity. }
      assert (e2 : (q + q) * (nE v + 1) = (q + q) * nE v + (q + q)) by cring_paths.
      rewrite e2 in e1. linarith. }
    pose proof (Rle_0_epsilon _ key) as z.
    pose proof (Rle_antisym _ _ z (normed_nonneg (abs := Rabs) (nrm := nF) _)) as e0.
    pose proof (normed_zero (abs := Rabs) (nrm := nF) _ e0) as e1.
    refine ((group_inv_op_cancel_r (op := plus) (L v) (L' v))^ @ _).
    rewrite e1. exact (monoid_unit_l (op := plus) _).
  Qed.

  Lemma fderiv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (f : E -> F) (x : E) (L L' : E -> F)
    (hL : HasFDerivAt nE nF f x L) (hL' : HasFDerivAt nE nF f x L') : L = L'.
  Proof.
    destruct hL as [lL sL], hL' as [lL' sL'].
    apply path_forall; intro v.
    exact (fsmall_unique f x L L' sL sL' v).
  Qed.

  (** * 3. Constants, bounded linear maps, sums and scalars *)

  Lemma fsmall_of_vanishing `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} (f : E -> F) (x : E) (L : E -> F)
    (z : forall h, fremainder f x L h = 0) : fsmall nE nF f x L.
  Proof.
    intros eps pe. refine (tr (1; (Rlt_0_1, fun h _ => _))).
    rewrite z, (normed_norm_zero Rabs nF).
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (normed_nonneg (abs := Rabs) (nrm := nE) h)).
  Qed.

  Theorem fderiv_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (c : F) (x : E) : HasFDerivAt nE nF (fun _ => c) x (fun _ => 0).
  Proof.
    refine (isboundedlinear_zero Rabs nE nF, fsmall_of_vanishing _ _ _ (fun h => _)).
    unfold fremainder. rewrite (group_inv_r (op := plus) c).
    exact (group_inv_r (op := plus) 0).
  Qed.

  Theorem fderiv_bounded_linear `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (A : E -> F) `{!IsBoundedLinear (K := R) nE nF A} (x : E)
    : HasFDerivAt nE nF A x A.
  Proof.
    refine (_, fsmall_of_vanishing _ _ _ (fun h => _)).
    unfold fremainder. rewrite (modulehom_plus A), (abgroup_comm (op := plus) (A x) (A h)),
      (group_op_inv_cancel_r (op := plus)).
    exact (group_inv_r (op := plus) _).
  Qed.

  Theorem fderiv_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed1 : !IsNormed F nF} (f g : E -> F) (x : E) (L L' : E -> F)
    (hf : HasFDerivAt nE nF f x L) (hg : HasFDerivAt nE nF g x L')
    : HasFDerivAt nE nF (fun y => f y + g y) x (fun v => L v + L' v).
  Proof.
    destruct hf as [lf sf], hg as [lg sg].
    refine (isboundedlinear_plus Rabs nE nF L L', fun eps pe => _).
    pose proof (Rdiv_pos _ _ pe Rlt_0_2) as pq.
    refine (Trunc_rec _ (sf _ pq)). intros [d1 [pd1 h1]].
    refine (Trunc_rec _ (sg _ pq)). intros [d2 [pd2 h2]].
    refine (tr (Rmin d1 d2; (Rmin_pos _ _ pd1 pd2, fun h hh => _))).
    assert (e : fremainder (fun y => f y + g y) x (fun v => L v + L' v) h
                = fremainder f x L h + fremainder g x L' h).
    { unfold fremainder.
      rewrite (abgroup_minus_interchange (op := plus) (f (x + h)) (g (x + h)) (f x) (g x)).
      exact (abgroup_minus_interchange (op := plus) _ _ _ _). }
    rewrite e.
    pose proof (h1 h (Rlt_le_trans _ _ _ hh (Rmin_l _ _))) as b1.
    pose proof (h2 h (Rlt_le_trans _ _ _ hh (Rmin_r _ _))) as b2.
    pose proof (normed_triangle (abs := Rabs) (nrm := nF) (fremainder f x L h)
                  (fremainder g x L' h)) as t.
    assert (k : eps / 2 * nE h + eps / 2 * nE h = eps * nE h).
    { cfield_paths. repeat split; positivity. }
    linarith.
  Qed.

  Theorem fderiv_scal `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (c : R) (f : E -> F) (x : E) (L : E -> F) (hf : HasFDerivAt nE nF f x L)
    : HasFDerivAt nE nF (fun y => scalar c (f y)) x (fun v => scalar c (L v)).
  Proof.
    destruct hf as [lf sf].
    refine (isboundedlinear_scalar Rabs nE nF c L, fun eps pe => _).
    pose proof (Rabs_pos c) as pc.
    assert (pc1 : 0 < Rabs c + 1) by linarith.
    pose proof (Rdiv_pos _ _ pe pc1) as pq.
    set (q := eps / (Rabs c + 1)) in *.
    refine (Trunc_functor (-1) _ (sf q pq)). intros [d [pd h1]].
    refine (d; (pd, fun h hh => _)).
    assert (e : fremainder (fun y => scalar c (f y)) x (fun v => scalar c (L v)) h
                = scalar c (fremainder f x L h)).
    { unfold fremainder. rewrite !scalar_plus_r, !scalar_neg_r. reflexivity. }
    rewrite e, (normed_scalar (abs := Rabs) (nrm := nF)).
    pose proof (Rmult_le_compat_l _ _ _ pc (h1 h hh)) as b.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ pq) (normed_nonneg (abs := Rabs) (nrm := nE) h))
      as b0.
    assert (e1 : (Rabs c + 1) * q = eps).
    { unfold q. cfield_paths. repeat split; positivity. }
    assert (k : Rabs c * (q * nE h) + q * nE h = eps * nE h).
    { rewrite <- e1. cring_paths. }
    linarith.
  Qed.

End FDeriv.

(** * 4. Examples *)

Example fremainder_mult `{ua : Univalence} (a x h : R)
  : fremainder (fun y => a * y) x (fun v => a * v) h = 0.
Proof.
  unfold fremainder. cring_paths.
Qed.

Example fsmall_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (c x : R) : fsmall Rabs Rabs (fun _ => c) x (fun _ => 0).
Proof.
  exact (snd (fderiv_const Rabs Rabs c x)).
Qed.

Example hasfderivat_id `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : HasFDerivAt Rabs Rabs (fun y : R => y) x (fun v => v).
Proof.
  exact (fderiv_bounded_linear Rabs Rabs idmap x).
Qed.
