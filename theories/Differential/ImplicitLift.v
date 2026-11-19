(** The lift [(x, y) ↦ (x, f (x, y))] of a map [f : E × F → G], to which
    the implicit function theorem (Differential/ImplicitFunction) applies
    the inverse function theorem. Where [f] has derivative [L] at [p], the
    lift has derivative [v ↦ (fst v, L v)] ([fderiv_implicit_lift]); where
    [f] is strictly differentiable with derivative [D], so is the lift
    ([strict_implicit_lift]). When [w ↦ D (0, w)] has a bounded inverse
    [C], the lift's derivative has the bounded inverse
    [(u, z) ↦ (u, C (z - D (u, 0)))] ([lift_inverse_left],
    [lift_inverse_right]): Lebl's "complete the basis" for the linear case.

    No excluded middle and no choice are used.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National Taiwan
    University (dated 2012-04-26), 3.3, p. 11, the lift of its proof, read
    in the author's PDF on 2026-11-07, and J. Lebl, *Basic Analysis II*,
    version 6.3 (2026-05-15), the "complete the basis" remark after
    Proposition 8.5.5, p. 55, read in the text.

    Contents:
    1. The lift and its derivative
    2. The inverse of the derivative
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax Abs.
From Quince.Algebra Require Import Module ModuleHom ProductRing ProductModule.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear ProductNorm.
From Quince.Differential Require Import FDeriv StrictDeriv InverseFunctionDeriv.

Local Open Scope hierarchy_scope.

(** * 1. The lift and its derivative *)

Definition implicit_lift {E F G : Type} (f : E * F -> G) (p : E * F) : E * G := (fst p, f p).

Section ImplicitLift.

  Context {E F G : Type} `{Plus E} `{Zero E} `{Neg E} `{Scalar R E} `{Plus F} `{Zero F} `{Neg F}
    `{Scalar R F} `{Plus G} `{Zero G} `{Neg G} `{Scalar R G} (nE : E -> R) (nF : F -> R)
    (nG : G -> R).

  Lemma prod_norm_zero_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed2 : !IsNormed G nG}
      (x : E) (hx : x = 0) (z : G) : prod_norm nE nG (x, z) = nG z.
  Proof.
    unfold prod_norm; cbn. rewrite hx, (normed_norm_zero Rabs nE).
    exact (Rmax_right _ _ (normed_nonneg (abs := Rabs) z)).
  Qed.

  Lemma lift_first_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} (a h : E) : (a + h) - a - h = 0.
  Proof. rewrite plus_minus_cancel_l. exact (group_inv_r (op := plus) h). Qed.

  Theorem fderiv_implicit_lift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      (f : E * F -> G) (p : E * F) (L : E * F -> G)
    (hf : HasFDerivAt (prod_norm nE nF) nG f p L)
    : HasFDerivAt (prod_norm nE nF) (prod_norm nE nG) (implicit_lift f) p (fun v => (fst v, L v)).
  Proof.
    destruct hf as [hL hs]. refine (isboundedlinear_pair Rabs nE nG (prod_norm nE nF) fst L, _).
    intros eps pe. refine (Trunc_functor (-1) _ (hs eps pe)). intros [d [pd hd]].
    refine (d; (pd, fun h hh => _)).
    change (prod_norm nE nG ((fst p + fst h) - fst p - fst h, fremainder f p L h)
            ≤ eps * prod_norm nE nF h).
    rewrite (prod_norm_zero_fst _ (lift_first_zero _ _)). exact (hd h hh).
  Qed.

  Theorem strict_implicit_lift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed2 : !IsNormed G nG}
      (f : E * F -> G) (D : E * F -> G) (p0 : E * F)
    (hs : IsStrictAt (prod_norm nE nF) nG f D p0)
    : IsStrictAt (prod_norm nE nF) (prod_norm nE nG) (implicit_lift f) (fun v => (fst v, D v)) p0.
  Proof.
    intros eps pe. refine (Trunc_functor (-1) _ (hs eps pe)). intros [d [pd hd]].
    refine (d; (pd, fun u w hu hw => _)).
    change (prod_norm nE nG ((fst u - fst u) - (fst w - fst w), (f u - D u) - (f w - D w))
            ≤ eps * prod_norm nE nF (u - w)).
    rewrite (group_inv_r (op := plus) (fst u)), (group_inv_r (op := plus) (fst w)).
    rewrite (prod_norm_zero_fst _ (group_inv_r (op := plus) 0)). exact (hd u w hu hw).
  Qed.

  (** The section [x ↦ (x, c)] has derivative [u ↦ (u, 0)]. *)
  Theorem fderiv_pair_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed2 : !IsNormed G nG} (c : G) (a : E)
    : HasFDerivAt nE (prod_norm nE nG) (fun x => (x, c)) a (fun u => (u, 0)).
  Proof.
    refine (isboundedlinear_pair Rabs nE nG nE idmap (fun _ => 0), _).
    intros eps pe. refine (tr (1; (Rlt_0_1, fun h _ => _))).
    change (prod_norm nE nG ((a + h) - a - h, c - c - 0) ≤ eps * nE h).
    rewrite (prod_norm_zero_fst _ (lift_first_zero _ _)), (group_inv_r (op := plus) c),
      (group_inv_r (op := plus) 0), (normed_norm_zero Rabs nG).
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ pe) (normed_nonneg (abs := Rabs) h)).
  Qed.

  (** * 2. The inverse of the derivative *)

  Context (D : E * F -> G) (C : G -> F) `{IsBoundedLinear1 : !IsBoundedLinear (K := R) nG nF C}
    (hCD : forall w, C (D (0, w)) = w) (hDC : forall z, D (0, C z) = z).

  Definition lift_inverse (q : E * G) : E * F := (fst q, C (snd q - D (fst q, 0))).

  Global Instance isboundedlinear_lift_inverse `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      `{IsBoundedLinear0 : !IsBoundedLinear (K := R) (prod_norm nE nF) nG D}
    : IsBoundedLinear (K := R) (prod_norm nE nG) (prod_norm nE nF) lift_inverse.
  Proof.
    pose proof (isboundedlinear_pair Rabs nE nF (prod_norm nE nG) fst (fun _ => 0)) as i1.
    pose proof (isboundedlinear_compose (prod_norm nE nG) (prod_norm nE nF) nG _ D) as i2.
    pose proof (isboundedlinear_neg Rabs (prod_norm nE nG) nG _ (IsBoundedLinear0 := i2)) as i3.
    pose proof (isboundedlinear_plus Rabs (prod_norm nE nG) nG snd _ (IsBoundedLinear1 := i3)) as i4.
    pose proof (isboundedlinear_compose (prod_norm nE nG) nG nF _ C (IsBoundedLinear0 := i4)) as i5.
    exact (isboundedlinear_pair Rabs nE nF (prod_norm nE nG) fst _ (IsBoundedLinear1 := i5)).
  Qed.

  Lemma minus_pair_fst `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF}
      (v : E * F) : v - (fst v, 0) = (0, snd v).
  Proof.
    change ((fst v - fst v, snd v - 0) = (0, snd v)).
    exact (path_prod' (group_inv_r (op := plus) (fst v))
             (ap (plus (snd v)) (group_inv_unit (op := plus)) @ monoid_unit_r (op := plus) _)).
  Qed.

  Lemma lift_inverse_left `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      `{IsBoundedLinear0 : !IsBoundedLinear (K := R) (prod_norm nE nF) nG D}
      (v : E * F) : lift_inverse (fst v, D v) = v.
  Proof.
    unfold lift_inverse; cbn. rewrite <- (modulehom_minus D), minus_pair_fst, hCD. reflexivity.
  Qed.

  Lemma lift_inverse_right `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsNormed0 : !IsNormed E nE} `{IsNormed1 : !IsNormed F nF} `{IsNormed2 : !IsNormed G nG}
      `{IsBoundedLinear0 : !IsBoundedLinear (K := R) (prod_norm nE nF) nG D}
      (q : E * G) : (fst (lift_inverse q), D (lift_inverse q)) = q.
  Proof.
    unfold lift_inverse; cbn.
    assert (e : (fst q, C (snd q - D (fst q, 0))) = (fst q, 0) + (0, C (snd q - D (fst q, 0)))).
    { exact (path_prod' (monoid_unit_r (op := plus) _)^ (monoid_unit_l (op := plus) _)^). }
    rewrite e, (modulehom_plus D), hDC.
    exact (ap (pair (fst q)) (abgroup_comm (op := plus) _ _ @ group_inv_op_cancel_r (op := plus) _ _)).
  Qed.

End ImplicitLift.

(** * 3. Examples *)

Example implicit_lift_at (f : R * R -> R) (x y : R) : implicit_lift f (x, y) = (x, f (x, y))
  := idpath.

Example lift_inverse_at (D : R * R -> R) (C : R -> R) (u z : R)
  : lift_inverse D C (u, z) = (u, C (z - D (u, 0)))
  := idpath.
