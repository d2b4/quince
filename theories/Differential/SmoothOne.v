(** Smooth maps of one variable. A tower [D 0, D 1, …] of maps
    [R → R], each with the next as its derivative at every point, makes
    [x ↦ D 0 (x₀)] smooth on any subset of [R¹] ([issmoothon_tower]),
    and a tower at the points of [U] makes it smooth on [U]
    ([issmoothon_tower_on]):
    the family [w ↦ D (length w)] serves for every order, its partials
    are one-variable derivatives along the one coordinate, and each is
    continuous since it is differentiable (Analysis/Gradient's
    [deriv_lift1]). So the smooth step of Analysis/SmoothStep is smooth
    ([smooth_step_smooth]). Example: the coordinate of [R¹], the tower
    [t, 1, 0, 0, …].

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4).

    Contents:
    1. Towers of derivatives
    2. The smooth step

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List Fin FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import Derivatives ChainRule FrechetDerivative
  Gradient SmoothStep.
From Quince.Differential Require Import CkOn SmoothLocal.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Towers of derivatives *)

Section Tower.

  Context `{Funext}.

  Lemma fin_one_last (i : Fin 1) : i = fin_last.
  Proof. destruct i as [[] | []]. reflexivity. Qed.

  (** A tower of derivatives at the points of [U] gives a smooth map
      on [U]. *)
  Theorem issmoothon_tower_on (D : nat -> R -> R) (U : fvec (R := R) 1 -> HProp)
    (hD : forall k y, U y -> derivable_pt_lim (D k) (y fin_last) (D (S k) (y fin_last)))
    : IsSmoothOn U (fun x => D 0%nat (x fin_last)).
  Proof.
    apply tr. exists (fun w x => D (length w) (x fin_last)). intro K. split; [split|].
    - intros y _. reflexivity.
    - intros w _ y uy i. rewrite (fin_one_last i).
      refine (derivable_pt_lim_ext (fun t => D (length w) (y fin_last + t)) _ 0 _ _
                (derivable_pt_lim_shift _ _ 0 _ _)).
      2:{ assert (e : y fin_last + 0 = y fin_last) by cring_paths. rewrite e. exact (hD _ _ uy). }
      intro t. apply ap. change (y fin_last + t = y fin_last + t * 1). cring_paths.
    - intros w _ y uy.
      assert (ey : (fun _ : Fin 1 => y fin_last) = y).
      { apply path_forall; intro i. rewrite (fin_one_last i). reflexivity. }
      refine (transport (continuous_at_vec (lift1 (D (S (length w))))) ey _).
      exact (deriv_continuous _ _ _ (deriv_lift1 _ _ _ (hD (S (length w)) y uy))).
  Qed.

  (** A tower of derivatives gives a smooth map on [R¹]. *)
  Theorem issmoothon_tower (D : nat -> R -> R)
    (hD : forall k t, derivable_pt_lim (D k) t (D (S k) t)) (U : fvec (R := R) 1 -> HProp)
    : IsSmoothOn U (fun x => D 0%nat (x fin_last)).
  Proof. exact (issmoothon_tower_on D U (fun k y _ => hD k (y fin_last))). Qed.

End Tower.

(** * 2. The smooth step *)

Theorem smooth_step_smooth `{Funext} (U : fvec (R := R) 1 -> HProp)
  : IsSmoothOn U (fun x => smooth_step (x fin_last)).
Proof.
  refine (issmoothon_ext U _ _ (fun y _ => (smooth_step_deriv (y fin_last))^)
            (issmoothon_tower step_deriv step_deriv_derivable U)).
Qed.

(** The coordinate of [R¹] is smooth, by the tower [t, 1, 0, 0, …]. *)
Example issmoothon_coord_one `{Funext} (U : fvec (R := R) 1 -> HProp)
  : IsSmoothOn U (fun x => x fin_last)
  := issmoothon_tower (fun k => match k with O => idmap | S O => fun _ => 1 | _ => fun _ => 0 end)
       (fun k t => match k with
                   | O => derivable_pt_lim_id t
                   | S O => derivable_pt_lim_const 1 t
                   | S (S _) => derivable_pt_lim_const 0 t
                   end) U.

End Classical.
