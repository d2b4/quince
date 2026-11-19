(** Homotopy invariance of de Rham cohomology on open sets. Let [h] be smooth on
    [U × R] with values in [V], and [φₑ x = h (x, e)]. For a closed smooth form
    [w] on [V], [φ₁* w - φ₀* w] is exact on [U] ([homotopy_pullback_exact]), so
    [φ₀] and [φ₁] induce one map [derham V k → derham U k] ([derham_homotopy]).
    [h* w] is closed on the cylinder, [φₑ* w] is its restriction at height [e],
    and [Differential/CylinderExact] compares the restrictions.

    The homotopy is taken smooth on all of [U × R], as Michor does, not on
    [U × [0, 1]].

    Original, over [Differential/CylinderExact] and [DeRhamPullback]. Michor, *Topics
    in Differential Geometry* (2008), author's PDF, 11.4 (p. 132), and Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017), Theorem 10.8 and
    Corollary 10.9 (p. 129).

    Contents:
    1. The ends of a homotopy
    2. Homotopy invariance

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.Analysis Require Import OpenVec OpenSubsets PartialIncrement CylinderIntegral.
From Quince.Differential Require Import CkOn SmoothOn ChartJacobian Forms Pullback ClosedForms DeRham
  DeRhamPullback CylinderOp CylinderExact.

Local Open Scope hierarchy_scope.

Section Homotopy.

  Context `{Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (h : fvec (R := R) n.+1 -> fvec (R := R) m)
    (hh : MapsInto (cyl_over U) V h) (Jh : fvec (R := R) n.+1 -> matrix (R := R) m n.+1).

  Local Notation oC := (isopenvec_cyl_over U oU).

  (** * 1. The ends of a homotopy *)

  Lemma homotopy_end_into (e : R) : MapsInto U V (fun x => h (cyl_point x e)).
  Proof. intros x ux. exact (hh _ ux). Qed.

  Lemma homotopy_end_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      (sh : IsSmoothMapOn (cyl_over U) h) (e : R) : IsSmoothMapOn U (fun x => h (cyl_point x e)).
  Proof.
    intro l.
    exact (issmoothon_compose U oU (cyl_over U) oC (fun x => cyl_point x e) (fun z => h z l)
             (fun x ux => ux) (issmoothmapon_cyl_point U oU e) (sh l)).
  Qed.

  (** The restriction of [h* w] at height [e] is [φₑ* w], for any Jacobian of
      [φₑ]. *)
  Lemma pullback_cyl_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (sh : IsSmoothMapOn (cyl_over U) h)
      (hJh : forall z, cyl_over U z -> forall l j, rpartial (fun y => h y l) z j (Jh z l j))
      {k : nat} (e : R) (Je : fvec (R := R) n -> matrix (R := R) m n)
    (hJe : forall y, U y -> forall l j, rpartial (fun z => h (cyl_point z e) l) y j (Je y l j))
    (w : form m k) (y : fvec (R := R) n) (uy : U y) (v : Fin k -> fvec (R := R) n)
    : pullback (fun x => cyl_point x e) (fun _ => cyl_jacobian) (pullback h Jh w) y v
      = pullback (fun x => h (cyl_point x e)) Je w y v.
  Proof.
    rewrite (pullback_compose (fun x => cyl_point x e) (fun _ => cyl_jacobian) h Jh w).
    assert (eJ : matrix_mult (Jh (cyl_point y e)) cyl_jacobian = Je y).
    { apply path_forall; intro l. apply path_forall; intro j.
      exact (rpartial_compose_value U oU (cyl_over U) oC (fun x => cyl_point x e) (fun z => h z l)
               (fun x ux => ux) (issmoothmapon_cyl_point U oU e) (sh l) y uy j
               (Jh (cyl_point y e) l) (hJh _ uy l) (fun i => cyl_jacobian i j)
               (fun i => rpartial_cyl_point e y i j) (Je y l j) (hJe y uy l j))^. }
    unfold pullback. rewrite eJ. reflexivity.
  Qed.

  (** * 2. Homotopy invariance *)

  Theorem homotopy_pullback_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      (sh : IsSmoothMapOn (cyl_over U) h)
      (hJh : forall z, cyl_over U z -> forall l j, rpartial (fun y => h y l) z j (Jh z l j))
      {k : nat} (w : form m k) (hw : IsSmoothFormOn V w)
    (cw : IsClosedOn V w) (J1 J0 : fvec (R := R) n -> matrix (R := R) m n)
    (hJ1 : forall y, U y -> forall l j, rpartial (fun z => h (cyl_point z 1) l) y j (J1 y l j))
    (hJ0 : forall y, U y -> forall l j, rpartial (fun z => h (cyl_point z 0) l) y j (J0 y l j))
    : IsExactOn U (form_sub (pullback (fun x => h (cyl_point x 1)) J1 w)
                    (pullback (fun x => h (cyl_point x 0)) J0 w)).
  Proof.
    pose proof (pullback_smooth (cyl_over U) oC V oV h hh sh Jh hJh w hw) as s.
    pose proof (pullback_closed (cyl_over U) oC V oV h hh sh Jh hJh w hw cw) as c.
    refine (isexacton_ext U _ _ (fun y v uy => _) (cylinder_exact U oU _ s c)).
    unfold form_sub.
    rewrite (pullback_cyl_point sh hJh 1 J1 hJ1 w y uy v), (pullback_cyl_point sh hJh 0 J0 hJ0 w y uy v).
    reflexivity.
  Qed.

  Theorem derham_homotopy `{lem : ExcludedMiddle} `{ua : Univalence}
      (sh : IsSmoothMapOn (cyl_over U) h)
      (hJh : forall z, cyl_over U z -> forall l j, rpartial (fun y => h y l) z j (Jh z l j))
      (J1 J0 : fvec (R := R) n -> matrix (R := R) m n)
    (hJ1 : forall y, U y -> forall l j, rpartial (fun z => h (cyl_point z 1) l) y j (J1 y l j))
    (hJ0 : forall y, U y -> forall l j, rpartial (fun z => h (cyl_point z 0) l) y j (J0 y l j))
    (k : nat) (c : derham V k)
    : derham_pullback U oU V oV _ (homotopy_end_into 1) (homotopy_end_smooth sh 1) J1 hJ1 k c
      = derham_pullback U oU V oV _ (homotopy_end_into 0) (homotopy_end_smooth sh 0) J0 hJ0 k c.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    exact (homotopy_pullback_exact sh hJh a.1 (fst a.2) (snd a.2) J1 J0 hJ1 hJ0).
  Qed.

End Homotopy.
