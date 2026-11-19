(** The exterior derivative of a form read on an open subset of the half-space. A
    form [a] on such an [A] is [C¹] as a local restriction, in the manner of
    Differential/HalfSpace's [IsSmoothHalf]: near [y] it agrees on [A] with a form
    [F] on an open [W] that has partials [P] of order [1] ([IsHalfExtension]). The
    partials at [y] do not depend on [F], because a line through [y] stays in the
    half-space on one side of [0] ([halfextension_partial_eq], from
    Differential/HalfJacobian's [rpartial_half_unique]). So [IsHalfExtDeriv A a Da],
    that [Da y] is [d F] at [y] for an extension at each [y], fixes [Da] on [A]
    ([ishalfextderiv_unique]), with any extension computing it
    ([ishalfextderiv_value]). A form on an open set containing [A] has its own [d]
    as this derivative ([ishalfextderiv_of_form]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
    takes forms on the half-space as smooth in step 1 of the proof of Theorem 9.9
    (p. 119); this file says what that means where the form lives on an open subset
    of the half-space, with Michor's half-space [x₀ ≤ 0] (Differential/HalfSpace).

    Contents:
    1. Extensions
    2. The partials do not depend on the extension
    3. The exterior derivative

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Notations.
From Quince.Reals Require Import Axioms MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec PartialIncrement.
From Quince.Differential Require Import HalfSpace HalfJacobian Forms FormSums ExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Extensions *)

(** Near [y], [a] agrees on [A] with a form [F] on [W], with partials [P] of order [1]. *)
Definition IsHalfExtension `{lem : ExcludedMiddle} `{ua : Univalence}
    {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (a : form n.+1 k)
  (y : fvec (R := R) n.+1) (W : fvec (R := R) n.+1 -> HProp) (F : form n.+1 k)
  (P : list (Fin n.+1) -> form n.+1 k) : Type
  := prod (prod (IsOpenVec W) (W y))
       (prod (prod (IsFormOn W F) (IsFormPartialsOn W 1 F P))
          (forall z v, W z -> A z -> F z v = a z v)).

Example ishalfextension_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (a : form n.+1 k)
  (y : fvec (R := R) n.+1) (W : fvec (R := R) n.+1 -> HProp) (F : form n.+1 k)
  (P : list (Fin n.+1) -> form n.+1 k)
  : IsHalfExtension A a y W F P
    = prod (prod (IsOpenVec W) (W y))
        (prod (prod (IsFormOn W F) (IsFormPartialsOn W 1 F P))
           (forall z v, W z -> A z -> F z v = a z v))
  := idpath.

(** [Da y] is [d F] at [y] for an extension of [a] at each [y] of [A]. *)
Definition IsHalfExtDeriv `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (a : form n.+1 k)
  (Da : form n.+1 k.+1) : Type
  := forall y, A y -> merely {W : fvec (R := R) n.+1 -> HProp & {F : form n.+1 k
       & {P : list (Fin n.+1) -> form n.+1 k
          & prod (IsHalfExtension A a y W F P) (Da y = ext_deriv (fun j => P (j :: nil)) y)}}}.

Example ishalfextderiv_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (a : form n.+1 k)
  (Da : form n.+1 k.+1)
  : IsHalfExtDeriv A a Da
    = forall y, A y -> merely {W : fvec (R := R) n.+1 -> HProp & {F : form n.+1 k
        & {P : list (Fin n.+1) -> form n.+1 k
           & prod (IsHalfExtension A a y W F P) (Da y = ext_deriv (fun j => P (j :: nil)) y)}}}
  := idpath.

Section Unique.

  (** * 2. The partials do not depend on the extension *)

  (** Any function with a partial at [y], agreeing with [a v] on [A] near [y]. *)
  Theorem halfextension_partial_eq `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
      (a : form n.+1 k) (y : fvec (R := R) n.+1) (ay : A y)
    (W : fvec (R := R) n.+1 -> HProp) (F : form n.+1 k) (P : list (Fin n.+1) -> form n.+1 k)
    (hE : IsHalfExtension A a y W F P) (j : Fin n.+1) (v : Fin k -> fvec (R := R) n.+1)
    (g : fvec (R := R) n.+1 -> R) (l r : R) (pr : 0 < r)
    (eg : forall h, dot h h < r -> A (y + h) -> g (y + h) = a (y + h) v)
    (hg : rpartial g y j l)
    : P (j :: nil) y v = l.
  Proof.
    destruct hE as [[oW wy] [[_ hP] ea]].
    pose proof (oW y wy) as hw. strip_truncations. destruct hw as [s [ps hs]].
    refine (rpartial_half_unique A oA (fun z => F z v) g y ay j _ _ (Rmin s r)
              (Rmin_pos _ _ ps pr) (fun h hh ah => _) _ hg).
    - pose proof (Rmin_l s r) as a1. pose proof (Rmin_r s r) as a2.
      exact (ea _ v (hs h ltac:(linarith)) ah @ (eg h ltac:(linarith) ah)^).
    - refine (rpartial_eq_on W oW (fun z => P nil z v) _ y wy j _ (fst (fst (hP v))) _).
      exact (snd (fst (hP v)) nil (leq_refl 1) y wy j).
  Qed.

  (** Two extensions at [y] have the same partials there. *)
  Corollary halfextension_partials_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
      (a : form n.+1 k) (y : fvec (R := R) n.+1) (ay : A y)
    (W W' : fvec (R := R) n.+1 -> HProp) (F F' : form n.+1 k)
    (P P' : list (Fin n.+1) -> form n.+1 k)
    (hE : IsHalfExtension A a y W F P) (hE' : IsHalfExtension A a y W' F' P') (j : Fin n.+1)
    : P (j :: nil) y = P' (j :: nil) y.
  Proof.
    apply path_forall; intro v.
    destruct hE' as [[oW wy] [[hF hP] ea]].
    pose proof (oW y wy) as hw. strip_truncations. destruct hw as [s [ps hs]].
    refine (halfextension_partial_eq A oA a y ay W F P hE j v (fun z => F' z v) _ s ps
              (fun h hh ah => ea _ v (hs h hh) ah) _).
    refine (rpartial_eq_on W' oW (fun z => P' nil z v) _ y wy j _ (fst (fst (hP v))) _).
    exact (snd (fst (hP v)) nil (leq_refl 1) y wy j).
  Qed.

  (** * 3. The exterior derivative *)

  (** Any extension at [y] computes it. *)
  Theorem ishalfextderiv_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
      (a : form n.+1 k) (Da : form n.+1 k.+1) (hD : IsHalfExtDeriv A a Da)
    (y : fvec (R := R) n.+1) (ay : A y) (W : fvec (R := R) n.+1 -> HProp) (F : form n.+1 k)
    (P : list (Fin n.+1) -> form n.+1 k) (hE : IsHalfExtension A a y W F P)
    : Da y = ext_deriv (fun j => P (j :: nil)) y.
  Proof.
    pose proof (hD y ay) as h. strip_truncations. destruct h as [W' [F' [P' [hE' e]]]].
    refine (e @ ext_deriv_at _ _ y _). intro j.
    exact (halfextension_partials_unique A oA a y ay W' W F' F P' P hE' hE j).
  Qed.

  Theorem ishalfextderiv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (oA : IsOpenHalf A)
      (a : form n.+1 k) (Da Da' : form n.+1 k.+1) (hD : IsHalfExtDeriv A a Da)
    (hD' : IsHalfExtDeriv A a Da') (y : fvec (R := R) n.+1) (ay : A y)
    : Da y = Da' y.
  Proof.
    pose proof (hD' y ay) as h. strip_truncations. destruct h as [W [F [P [hE e]]]].
    exact (ishalfextderiv_value A oA a Da hD y ay W F P hE @ e^).
  Qed.

  (** A form on an open set containing [A] has its own [d] as the derivative. *)
  Theorem ishalfextderiv_of_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp)
      (W : fvec (R := R) n.+1 -> HProp) (oW : IsOpenVec W)
    (hA : forall y, A y -> W y) (F : form n.+1 k) (P : list (Fin n.+1) -> form n.+1 k)
    (hF : IsFormOn W F) (hP : IsFormPartialsOn W 1 F P)
    : IsHalfExtDeriv A F (ext_deriv (fun j => P (j :: nil))).
  Proof.
    intros y ay. apply tr. exists W, F, P. split; [|reflexivity].
    exact ((oW, hA y ay), ((hF, hP), fun z v _ _ => idpath)).
  Qed.

End Unique.
