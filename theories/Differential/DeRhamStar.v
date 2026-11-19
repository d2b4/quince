(** De Rham cohomology of a star-shaped open set. Let [U] be open in [Rⁿ] and
    star-shaped about [x₀]. Then [Hᵏ⁺¹(U)] has one element ([derham_star_zero],
    [contr_derham_star]), and [H⁰(U)] is [R] ([derham_star_degree_zero]): a closed
    [0]-form is constant on [U] ([star_closed_const]).

    [Differential/DeRhamHomotopy] applies to the contraction of
    [Differential/StarContraction]: its end at [1] is the identity, and its end at
    [0] is constant, whose pullback vanishes in degree at least [1] ([star_exact]).

    [Differential/Poincare] also has a primitive [K w] of a closed form, without
    its smoothness, so it does not give [IsExactOn]; this file does not use it.

    Original, over [Differential/DeRhamHomotopy]. Sjamaar, *Manifolds and
    Differential Forms*, revised edition (2017), Theorem 10.17 (p. 131) and Theorem
    10.25 (p. 135); Michor, *Topics in Differential Geometry* (2008), author's PDF,
    11.12 (p. 138). Both state it for a contractible manifold; here [U] is
    star-shaped and open in [Rⁿ].

    Contents:
    1. Closed forms are exact
    2. The cohomology

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.Tensor Require Import Multilinear.
From Quince.Analysis Require Import OpenVec CylinderIntegral RadialIntegral.
From Quince.Differential Require Import Forms Pullback ClosedForms DeRham DeRhamHomotopy
  StarContraction.

Local Open Scope hierarchy_scope.

Section Star.

  Context `{Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (x0 : fvec (R := R) n) (sU : IsStarShaped U x0).

  Local Notation oC := (isopenvec_cyl_over U oU).
  Local Notation h := (star_homotopy x0).

  (** * 1. Closed forms are exact *)

  (** [φ₁* w - φ₀* w] is exact, in every degree. *)
  Lemma star_ends_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (hw : IsSmoothFormOn U w) (cw : IsClosedOn U w)
    : IsExactOn U (form_sub
        (pullback (fun x => h (cyl_point x 1)) (fun _ => identity_matrix n) w)
        (pullback (fun x => h (cyl_point x 0)) (fun _ _ _ => 0) w)).
  Proof.
    exact (homotopy_pullback_exact U oU U oU h (star_homotopy_into U x0 sU) (smooth_jacobian (cyl_over U) oC h (star_homotopy_smooth U oU x0))
             (star_homotopy_smooth U oU x0)
             (smooth_jacobian_spec (cyl_over U) oC h (star_homotopy_smooth U oU x0))
             w hw cw _ _ (fun y _ l j => star_jacobian_one x0 y l j)
             (fun y _ l j => star_jacobian_zero x0 y l j)).
  Qed.

  Lemma star_pullback_one `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (y : fvec (R := R) n)
    (v : Fin k -> fvec (R := R) n)
    : pullback (fun x => h (cyl_point x 1)) (fun _ => identity_matrix n) w y v = w y v.
  Proof.
    change (w (h (cyl_point y 1)) (fun i => matrix_apply (identity_matrix n) (v i))
            = w y v).
    rewrite (star_end_one x0), (path_forall _ _ (fun i => matrix_apply_identity (v i))).
    reflexivity.
  Qed.

  (** The pullback through the constant map vanishes in degree at least [1]. *)
  Lemma star_pullback_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k.+1) (hw : IsFormOn U w) (y : fvec (R := R) n)
    (v : Fin k.+1 -> fvec (R := R) n)
    : pullback (fun x => h (cyl_point x 0)) (fun _ _ _ => 0) w y v = 0.
  Proof.
    change (w (h (cyl_point y 0)) (fun i => matrix_apply (fun _ _ => 0) (v i)) = 0).
    rewrite (star_end_zero x0).
    pose proof (fst (hw x0 (fst sU))).
    refine (multilinear_zero (R := R) (w x0) _ (inr tt) _).
    apply path_forall; intro l. refine (sum_fin_vanish _ _ (fun q => _)). cring_paths.
  Qed.

  (** Sjamaar, Theorem 10.17. *)
  Theorem star_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k.+1) (hw : IsSmoothFormOn U w) (cw : IsClosedOn U w)
    : IsExactOn U w.
  Proof.
    refine (isexacton_ext U _ _ (fun y v _ => _) (star_ends_exact w hw cw)).
    unfold form_sub. rewrite star_pullback_one, (star_pullback_zero w (fst hw)). cring_paths.
  Qed.

  (** A closed [0]-form is constant on [U]. *)
  Theorem star_closed_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : form n 0) (hw : IsSmoothFormOn U w) (cw : IsClosedOn U w)
    (x : fvec (R := R) n) (ux : U x) (v : Fin 0 -> fvec (R := R) n)
    : w x v = w x0 v.
  Proof.
    pose proof (ap10 (star_ends_exact w hw cw x ux) v) as e.
    change (pullback (fun x => h (cyl_point x 1)) (fun _ => identity_matrix n) w x v
            - pullback (fun x => h (cyl_point x 0)) (fun _ _ _ => 0) w x v = 0) in e.
    rewrite star_pullback_one in e.
    change (w x v - w (h (cyl_point x 0))
              (fun i => matrix_apply (fun _ _ => 0) (v i)) = 0) in e.
    rewrite (star_end_zero x0) in e.
    assert (ev : (fun i : Fin 0 => matrix_apply (R := R) (fun _ _ => 0) (v i)) = v).
    { apply path_forall; intros []. }
    rewrite ev in e.
    refine (_ @ ap (fun t => t + w x0 v) e @ _).
    - cring_paths.
    - change (0 + w x0 v = w x0 v). cring_paths.
  Qed.

  (** * 2. The cohomology *)

  Theorem derham_star_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (c : derham U k.+1) : c = derham_zero U oU k.+1.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a.
    exact (derham_exact U oU a (star_exact a.1 (fst a.2) (snd a.2))).
  Qed.

  Global Instance contr_derham_star `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) : Contr (derham U k.+1)
    := Build_Contr _ (derham_zero U oU k.+1) (fun c => (derham_star_zero k c)^).

  (** The value of a closed [0]-form at [x₀]. *)
  Definition derham_star_value `{lem : ExcludedMiddle} `{ua : Univalence} : derham U 0 -> R.
  Proof.
    refine (Quotient_rec (cohomologous U 0) R (fun a => a.1 x0 (fun i : Fin 0 => Empty_rec i)) _).
    intros a b h.
    pose proof (ap10 (h x0 (fst sU)) (fun i : Fin 0 => Empty_rec i)) as e.
    change (a.1 x0 (fun i : Fin 0 => Empty_rec i) - b.1 x0 (fun i : Fin 0 => Empty_rec i) = 0) in e.
    refine (_ @ ap (fun t => t + b.1 x0 (fun i : Fin 0 => Empty_rec i)) e @ _).
    - cring_paths.
    - change (0 + b.1 x0 (fun i : Fin 0 => Empty_rec i) = b.1 x0 (fun i : Fin 0 => Empty_rec i)).
      cring_paths.
  Defined. (* computes: the Example derham_star_value_const *)

  Example derham_star_value_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
    : derham_star_value (class_of _ (closed_const U oU c)) = c
    := idpath.

  (** Sjamaar, Theorem 10.25, in degree [0]. *)
  Theorem derham_star_degree_zero `{lem : ExcludedMiddle} `{ua : Univalence} : derham U 0 <~> R.
  Proof.
    refine (equiv_adjointify derham_star_value (fun c => class_of _ (closed_const U oU c))
              (fun c => idpath) _).
    refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    intros x ux. apply path_forall; intro v.
    change (a.1 x0 (fun i : Fin 0 => Empty_rec i) - a.1 x v = 0).
    rewrite (star_closed_const a.1 (fst a.2) (snd a.2) x ux v).
    assert (ev : (fun i : Fin 0 => Empty_rec i) = v).
    { apply path_forall; intros []. }
    rewrite ev. cring_paths.
  Qed.

End Star.

(** The whole of [Rⁿ], star-shaped about any point, has no cohomology above degree [0]. *)
Example contr_derham_full `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (x0 : fvec (R := R) n) (k : nat)
  : Contr (derham (fun _ : fvec (R := R) n => Build_HProp Unit) k.+1)
  := contr_derham_star _ isopenvec_full x0 (isstarshaped_full x0) k.
