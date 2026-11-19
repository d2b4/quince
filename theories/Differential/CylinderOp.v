(** The cylinder operator. For [η] a [(k+1)]-form on [U × R], [κ η] is the
    [k]-form on [U] whose value at [x] on [v] is the integral over [[0, 1]] of
    [η] at [(x, t)] with [∂/∂t] in the first slot and [v] after it
    ([IsCylinderOp]); it exists ([cyl_op_exists]) and is a smooth form
    ([issmoothformon_cyl_op]), and its first partials are the integrals of those
    of [η] ([cyl_op_partial_value]). With it are the inclusion [x ↦ (x, e)] and
    its Jacobian ([cyl_jacobian]).

    Original, over [Differential/CylinderSmooth] and [ClosedForms]. Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017), p. 128: the
    operator [κ] takes the part of a form on the cylinder that involves [dt] and
    integrates it over the unit interval, there on [M × [0, 1]], here on [U × R].

    Contents:
    1. The inclusion at height [e]
    2. The operator

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.Analysis Require Import Derivatives Integral IntegralRel OpenVec PartialIncrement
  ContinuityVec CylinderIntegral CylinderPartial.
From Quince.Differential Require Import CkOn SmoothOn Forms Pullback ChartExtDeriv VecPrepend
  PrependAlternating HomotopyOpForm ClosedForms CylinderSmooth.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The inclusion at height [e] *)

Section Inclusion.

  Context `{Funext} {n : nat}.

  (** The Jacobian of [x ↦ (x, e)], the same at every height. *)
  Definition cyl_jacobian : matrix (R := R) n.+1 n
    := fun l j => match l with inl q => kronecker n q j | inr _ => 0 end.

  Example cyl_jacobian_last (j : Fin n) : cyl_jacobian (inr tt) j = 0 := idpath.

  Lemma matrix_apply_cyl_jacobian `{ua : Univalence}
      (u : fvec (R := R) n) : matrix_apply cyl_jacobian u = cyl_point u 0.
  Proof.
    apply path_forall; intros [q | []].
    - change (sum_fin n (fun j => kronecker n q j * u j) = u q).
      refine (_ @ sum_kronecker n u q). apply sum_fin_ext; intro j. cring_paths.
    - change (sum_fin n (fun j => 0 * u j) = 0).
      refine (_ @ sum_fin_zero n). apply sum_fin_ext; intro j. cring_paths.
  Qed.

  Lemma rpartial_cyl_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : R) (y : fvec (R := R) n) (l : Fin n.+1) (j : Fin n)
    : rpartial (fun z => cyl_point z e l) y j (cyl_jacobian l j).
  Proof.
    destruct l as [q | []].
    - exact (transport (rpartial _ y j) (kronecker_symm n j q) (rpartial_coord q y j)).
    - exact (derivable_pt_lim_const e 0).
  Qed.

  (** Summing against [∂/∂t] reads off the last coordinate. *)
  Lemma sum_fbasis_last `{ua : Univalence} (X : Fin n.+1 -> R)
    : sum_fin n.+1 (fun j => fbasis n.+1 (inr tt) j * X j) = X (inr tt).
  Proof.
    rewrite fbasis_cyl_last.
    change (sum_fin n (fun q => 0 * X (inl q)) + 1 * X (inr tt) = X (inr tt)).
    assert (e : sum_fin n (fun q => 0 * X (inl q)) = 0).
    { refine (_ @ sum_fin_zero n). apply sum_fin_ext; intro j. cring_paths. }
    rewrite e. cring_paths.
  Qed.

  (** A vector of [Rⁿ] in [Rⁿ⁺¹] has no last coordinate. *)
  Lemma sum_cyl_vec `{ua : Univalence} (a : fvec (R := R) n) (X : Fin n.+1 -> R)
    : sum_fin n.+1 (fun j => matrix_apply cyl_jacobian a j * X j)
      = sum_fin n (fun q => a q * X (inl q)).
  Proof.
    rewrite matrix_apply_cyl_jacobian.
    change (sum_fin n (fun q => a q * X (inl q)) + 0 * X (inr tt)
            = sum_fin n (fun q => a q * X (inl q))).
    cring_paths.
  Qed.

End Inclusion.

Section Inclusion'.

  Context `{Funext} {n : nat}.

  Lemma issmoothmapon_cyl_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (e : R)
    : IsSmoothMapOn U (fun x => cyl_point x e).
  Proof.
    intros [q | []].
    - exact (issmoothon_coord U oU q).
    - exact (issmoothon_const U oU e).
  Qed.

End Inclusion'.

(** * 2. The operator *)

(** [∂/∂t], then the vectors [u] of [Rⁿ] in [Rⁿ⁺¹]. *)
Definition cyl_slot `{Funext} {n k : nat} (u : Fin k -> fvec (R := R) n)
  : Fin k.+1 -> fvec (R := R) n.+1
  := fprepend (fbasis n.+1 (inr tt)) (fun i => matrix_apply cyl_jacobian (u i)).

Example cyl_slot_first `{Funext} {n k : nat} (u : Fin k -> fvec (R := R) n)
  : cyl_slot u fin_zero = fbasis n.+1 (inr tt)
  := fprepend_zero _ _.

Definition IsCylinderOp `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (eta : form n.+1 k.+1)
  (kap : form n k) : Type
  := forall x, U x -> forall v, is_integral (fun t => eta (cyl_point x t) (cyl_slot v)) 0 1 (kap x v).

(** [κ] sends the zero form to the zero form. *)
Example iscylinderop_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp)
  : IsCylinderOp (k := k) U (fun _ _ => 0) (fun _ _ => 0).
Proof.
  intros x ux v. assert (h01 : (0 : R) ≤ 1) by linarith.
  exact (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_const 0 0 1 h01)
           (Riemann_integrable_const 0 0 1 h01) (fun _ _ _ => idpath) is_integral_zero).
Qed.

Section Operator.

  Context `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (eta : form n.+1 k.+1).

  Lemma cyl_op_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (he : IsSmoothFormOn (cyl_over U) eta) : {kap : form n k & IsCylinderOp U eta kap}.
  Proof.
    destruct (integral_choice (fun xv : fvec (R := R) n * (Fin k -> fvec (R := R) n) => U (fst xv))
                (fun xv t => eta (cyl_point (fst xv) t) (cyl_slot (snd xv))) 0 1
                (fun xv ux => cyl_integrable U _ (cyl_smooth_continuous U oU _ (snd he _))
                                (fst xv) ux)) as [I hI].
    exists (fun x v => I (x, v)). intros x ux v. exact (hI (x, v) ux).
  Qed.

  Lemma isformon_cyl_op `{lem : ExcludedMiddle} `{ua : Univalence}
      (he : IsSmoothFormOn (cyl_over U) eta)
      (kap : form n k) (hk : IsCylinderOp U eta kap) : IsFormOn U kap.
  Proof.
    intros x ux.
    refine (integral_isform (fun t u => eta (cyl_point x t) (cyl_slot u)) (kap x) (fun t _ _ => _)
              (fun u => cyl_integrable U _ (cyl_smooth_continuous U oU _ (snd he _)) x ux)
              (fun u => hk x ux u)).
    assert (hw : IsFormOn (cyl_over U)
                   (fun z (u' : Fin k -> fvec (R := R) n.+1) => eta z (fprepend (fbasis n.+1 (inr tt)) u'))).
    { intros z uz. destruct (fst he z uz) as [m a].
      exact (multilinear_fprepend_fixed _ _, alternating_fprepend_fixed _ _). }
    exact (isformon_pullback U (cyl_over U) (fun y => cyl_point y t) (fun _ => cyl_jacobian)
             (fun y uy => uy) _ hw x ux).
  Qed.

  Lemma issmoothformon_cyl_op `{lem : ExcludedMiddle} `{ua : Univalence}
      (he : IsSmoothFormOn (cyl_over U) eta) (kap : form n k) (hk : IsCylinderOp U eta kap)
    : IsSmoothFormOn U kap.
  Proof.
    exact (isformon_cyl_op he kap hk,
           fun v => issmoothon_cylinder_integral U oU _ (snd he _) (fun y => kap y v)
                      (fun y uy => hk y uy v)).
  Qed.

  (** The first partials of [η]. *)
  Local Notation D he := (fun i => form_family (cyl_over U) (isopenvec_cyl_over U oU) eta (snd he) [i]).

  (** Any first partial of [κ η] is the integral of a first partial of [η]. *)
  Lemma cyl_op_partial_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (he : IsSmoothFormOn (cyl_over U) eta) (kap : form n k) (hk : IsCylinderOp U eta kap)
    (Dk : Fin n -> form n k) (hD : IsFormDerivOn U kap Dk) (x : fvec (R := R) n) (ux : U x)
    (u : Fin k -> fvec (R := R) n) (j : Fin n)
    : is_integral (fun t => (D he) (inl j) (cyl_point x t) (cyl_slot u)) 0 1 (Dk j x u).
  Proof.
    set (c := fun z => eta z (cyl_slot u)).
    pose proof (cyl_integrable U _ (fun z uz =>
      continuous_at_vec_coord (cyl_gradient U oU c (snd he _)) z (inl j)
        (cyl_gradient_continuous U oU c (snd he _) z uz)) x ux) as p.
    pose proof (RiemannInt_is_integral _ 0 1 p) as q.
    pose proof (cylinder_partial U oU c (cyl_gradient U oU c (snd he _))
                  (cyl_gradient_partial U oU c (snd he _))
                  (cyl_gradient_continuous U oU c (snd he _)) (fun y => kap y u)
                  (fun y uy => hk y uy u) x ux j _ q) as r.
    rewrite (uniqueness_limite _ _ _ _ (hD x ux u j) r). exact q.
  Qed.

End Operator.
