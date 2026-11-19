(** Derivations at a point are local. On a Hausdorff manifold, a
    derivation [X] at [p] is [0] on a smooth function [f] that is [0] on
    an open neighbourhood [O] of [p] ([derivation_zero_near]): a bump
    [b] in [O] with [b(p) > 0] (Differential/BumpCover's [bump_at])
    has [b f = 0], so [0 = X (b f) = b(p) X f + f(p) X b = b(p) X f].
    By linearity, [X f = X g] when [f = g] near [p]
    ([derivation_local]): [X] reads only the germ of [f] at [p].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, 1.8
    (p. 6): "using (1.5), it may easily be seen that a derivation of
    [C^∞(M)] at [x] factors to a derivation of [C^∞ₓ(M, R)]"; the bump
    here is a single chart bump, so no partition of unity is needed.

    Contents:
    1. Derivations are local

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets CRingTactic.
From Quince.Reals Require Import Axioms Ring Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Atlas BumpCover Tangent.

Local Open Scope hierarchy_scope.

(** * 1. Derivations are local *)

Section Local.

  (** [0] near [p] gives [X f = 0]. *)
  Theorem derivation_zero_near `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (p : M) (X : tangent_space psi Vc p)
    (f : smooth_function psi Vc) (O : M -> HProp) (oO : is_open O) (op : O p)
    (hf : forall z, O z -> f.1 z = 0)
    : X.1 f = 0.
  Proof.
    pose proof (bump_at Uc phi psi Vc O oO p op) as b. strip_truncations.
    destruct b as [b [[[sb nb] kb] pb]]. strip_truncations. destruct kb as [K [[cK sK] zK]].
    pose proof (snd X.2 (b; sb) f (issmoothfunction_mult Uc phi psi Vc _ _ sb f.2)) as e.
    assert (q : ((fun x => (b; sb).1 x * f.1 x); issmoothfunction_mult Uc phi psi Vc _ _ sb f.2)
                = smooth_const Uc phi psi Vc 0).
    { apply path_smooth_function. intro x. cbn. destruct (LEM (K x) _) as [k | nk].
      - rewrite (hf x (sK x k)). cring_paths.
      - rewrite (zK x nk). cring_paths. }
    rewrite q, derivation_const, (hf p op) in e. cbn in e.
    assert (e' : b p * X.1 f = 0).
    { transitivity (b p * X.1 f + 0 * X.1 (b; sb)); [cring_paths|]. exact e^. }
    transitivity ((inv (b p) * b p) * X.1 f).
    { rewrite (Rinv_l_left _ (Rlt_neq _ pb)). cring_paths. }
    transitivity (inv (b p) * (b p * X.1 f)); [cring_paths|]. rewrite e'. cring_paths.
  Qed.

  (** Equal near [p] gives equal values of [X]. *)
  Theorem derivation_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (p : M) (X : tangent_space psi Vc p)
    (f g : smooth_function psi Vc) (O : M -> HProp) (oO : is_open O) (op : O p)
    (h : forall z, O z -> f.1 z = g.1 z)
    : X.1 f = X.1 g.
  Proof.
    pose proof (issmoothfunction_plus Uc phi psi Vc _ _
                  (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const Uc phi psi Vc 1).2 f.2)
                  (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const Uc phi psi Vc (- 1)).2 g.2))
      as hd.
    pose proof (fst X.2 f g 1 (- 1) hd) as e.
    rewrite (derivation_zero_near Uc phi psi Vc p X (_; hd) O oO op) in e.
    - transitivity (X.1 g + (1 * X.1 f + - 1 * X.1 g)); [cring_paths | rewrite <- e; cring_paths].
    - intros z oz. cbn. rewrite (h z oz). cring_paths.
  Qed.

End Local.
