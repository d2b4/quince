(** The reciprocal of a positive smooth function, and the smooth step
    after a smooth function, on a manifold. The [k]-th derivative of
    [1/t] at [t ≠ 0] is [c_k (1/t)^(k+1)], with [c₀ = 1] and
    [c_(k+1) = -(k+1) c_k] ([rinv_deriv], [rinv_deriv_derivable]), so
    [1/t] is smooth on [t > 0] ([rinv_smooth], by Differential/SmoothOne's
    [issmoothon_tower_on]). On a manifold, a map smooth on an open set
    of [R] after a smooth function with values in it is smooth
    ([issmoothfunction_post]): read through a chart it is a composite
    (Differential/SmoothOn's [issmoothon_compose]). So [1/g] and [f/g]
    are smooth for a positive smooth [g] ([issmoothfunction_inv],
    [issmoothfunction_div]), and Michor's step [h ∘ f] is smooth
    ([issmoothfunction_step]). Examples: [rinv_deriv] at [0] and [1].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 5):
    [g_n = h(f_n) h(1/n - f_1) ⋯ h(1/n - f_(n-1))] and the quotients
    [g_n / g].

    Contents:
    1. The derivatives of the reciprocal
    2. The reciprocal is smooth on the positive half line
    3. On a manifold

    Layer: Differential.
    Dependencies: CkOn, SmoothOn, SmoothLocal, SmoothOne, Chart, Atlas,
    ClosedBall;
    Analysis OpenVec, Derivatives, ChainRule, Reciprocal, SmoothStep;
    Topology Space, EuclideanCompact; Algebra FreeModule; Reals Axioms,
    Derived, Ring, Pow, Order; Hierarchy FinSets, Operations, Notations;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Pow Order.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec Derivatives ChainRule Reciprocal SmoothStep.
From Quince.Topology Require Import Space EuclideanCompact.
From Quince.Differential Require Import CkOn SmoothOn SmoothLocal SmoothOne Chart Atlas
  ClosedBall.

Local Open Scope hierarchy_scope.

(** * 1. The derivatives of the reciprocal *)

Fixpoint rinv_coef (k : nat) : R
  := match k with
     | O => 1
     | S k' => - INR (S k') * rinv_coef k'
     end.

(** [c_k (1/t)^(k+1)]. *)
Definition rinv_deriv (k : nat) (t : R) : R := rinv_coef k * pow (/ t) (S k).

Example rinv_deriv_zero (t : R) : rinv_deriv 0 t = 1 * (/ t * 1) := idpath.

Example rinv_deriv_one (t : R) : rinv_deriv 1 t = - INR 1 * 1 * (/ t * (/ t * 1)) := idpath.

Lemma Rinv_sq (t : R) (ht : t <> 0) : / (t * t) = / t * / t.
Proof.
  assert (e2 : (t * t) * (/ t * / t) = 1).
  { refine (_ @ ap (fun s => s * s) (Rinv_l t ht) @ _); ring_paths. }
  assert (n2 : t * t <> 0).
  { intro z. rewrite z in e2. apply R1_neq_R0. refine (e2^ @ _). ring_paths. }
  refine ((Rmult_1_r _)^ @ ap (fun s => / (t * t) * s) e2^ @ _).
  refine (_ @ ap (fun s => s * (/ t * / t)) (Rinv_l (t * t) n2) @ _); ring_paths.
Qed.

Lemma rinv_deriv_derivable (k : nat) (t : R) (ht : t <> 0)
  : derivable_pt_lim (rinv_deriv k) t (rinv_deriv (S k) t).
Proof.
  pose proof (derivable_pt_lim_inv (fun y => y) t 1 ht (derivable_pt_lim_id t)) as hi.
  pose proof (derivable_pt_lim_scal (rinv_coef k) _ t _
                (derivable_pt_lim_comp _ _ t _ _ hi (derivable_pt_lim_pow (/ t) k))) as h.
  refine (transport (derivable_pt_lim (rinv_deriv k) t) _ h).
  change (rinv_coef k * (INR k.+1 * pow (/ t) k * (-1 * / (t * t)))
          = (- INR k.+1 * rinv_coef k) * (/ t * (/ t * pow (/ t) k))).
  rewrite (Rinv_sq t ht). ring_paths.
Qed.

(** * 2. The reciprocal is smooth on the positive half line *)

(** [t > 0], on [R¹]. *)
Definition pos_line : fvec (R := R) 1 -> HProp := fun y => Build_HProp (0 < y fin_last).

Example pos_line_at (y : fvec (R := R) 1) : pos_line y = Build_HProp (0 < y fin_last) := idpath.

Section Smooth.

  Context `{ExcludedMiddle} `{Funext}.

  Lemma isopenvec_pos_line : IsOpenVec pos_line.
  Proof. exact (isopenvec_cylinder fin_last _ (open_half_line 0)). Qed.

  Theorem rinv_smooth : IsSmoothOn pos_line (fun y => / y fin_last).
  Proof.
    refine (issmoothon_ext _ _ _ (fun y _ => _)
              (issmoothon_tower_on rinv_deriv pos_line
                 (fun k y hy => rinv_deriv_derivable k _ (Rlt_neq _ hy)))).
    change (1 * (/ y fin_last * 1) = / y fin_last). ring_paths.
  Qed.

  (** * 3. On a manifold *)

  Context {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  (** A map smooth on an open set [P] of [R], after a smooth function
      with values in [P]. *)
  Theorem issmoothfunction_post (P : R -> HProp)
    (oP : IsOpenVec (fun y : fvec (R := R) 1 => P (y fin_last))) (h : R -> R)
    (hh : IsSmoothOn (fun y : fvec (R := R) 1 => P (y fin_last)) (fun y => h (y fin_last)))
    (f : M -> R) (hf : IsSmoothFunction psi Vc f) (hP : forall z, P (f z))
    : IsSmoothFunction psi Vc (fun z => h (f z)).
  Proof.
    intro i.
    refine (issmoothon_compose (Vc i) (atlas_open_cod Uc phi psi Vc i) _ oP
              (fun y _ => f (psi i y)) (fun y => h (y fin_last)) (fun y _ => hP _) _ hh).
    intro k. exact (hf i).
  Qed.

  Theorem issmoothfunction_inv (g : M -> R) (hg : IsSmoothFunction psi Vc g)
    (pg : forall z, 0 < g z)
    : IsSmoothFunction psi Vc (fun z => / g z).
  Proof.
    exact (issmoothfunction_post (fun s => Build_HProp (0 < s)) isopenvec_pos_line
             (fun s => / s) rinv_smooth g hg pg).
  Qed.

  Theorem issmoothfunction_div (f g : M -> R) (hf : IsSmoothFunction psi Vc f)
    (hg : IsSmoothFunction psi Vc g) (pg : forall z, 0 < g z)
    : IsSmoothFunction psi Vc (fun z => f z / g z).
  Proof.
    exact (issmoothfunction_mult Uc phi psi Vc f _ hf (issmoothfunction_inv g hg pg)).
  Qed.

  (** Michor's [h ∘ f]. *)
  Theorem issmoothfunction_step (f : M -> R) (hf : IsSmoothFunction psi Vc f)
    : IsSmoothFunction psi Vc (fun z => smooth_step (f z)).
  Proof.
    exact (issmoothfunction_post (fun _ => Build_HProp Unit) isopenvec_full smooth_step
             (smooth_step_smooth _) f hf (fun _ => tt)).
  Qed.

End Smooth.
