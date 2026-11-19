(** De Rham cohomology on an open set of [Rⁿ]. [derham U k] is the set quotient
    of the closed smooth forms by "the difference is exact" ([cohomologous]),
    which is an equivalence relation, so two closed forms have one class exactly
    when they are cohomologous ([path_derham]). In degree [0] different constants
    have different classes on an inhabited [U] ([derham_const_inj]), so the
    quotient does not collapse.

    Original, over [Differential/ClosedForms]. Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 11.1 (p. 131), the definition of [Hᵏ], and
    11.2 (p. 131), [H⁰], the locally constant functions, of which this file proves only
    [derham_const_inj]; Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), section 10.3, before Theorem 10.25 (p. 135): [α ∼ β] when
    [α - β] is exact.

    Contents:
    1. [derham]
    2. The equivalence relation
    3. Degree zero

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives OpenVec.
From Quince.Differential Require Import SmoothOn Forms FormSums ClosedForms.

Local Open Scope hierarchy_scope.

(** * 1. [derham] *)

Section Definitions.

  Definition closed_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (k : nat) : Type
    := {w : form n k & prod (IsSmoothFormOn U w) (IsClosedOn U w)}.

  Definition cohomologous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp)
      (k : nat) (a b : closed_form U k) : Type
    := IsExactOn U (form_sub a.1 b.1).

  Definition derham `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp)
      (k : nat) : Type := Quotient (cohomologous U k).

  (** In degree [0], cohomologous means equal on [U]. *)
  Example cohomologous_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (a b : closed_form U 0)
    : cohomologous U 0 a b = forall x, U x -> (fun v => a.1 x v - b.1 x v) = fun _ => 0
    := idpath.

End Definitions.

(** * 2. The equivalence relation *)

Section Relation.

  Lemma cohomologous_refl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) (a : closed_form U k) : cohomologous U k a a.
  Proof.
    refine (isexacton_ext U _ _ (fun y v _ => _) (isexacton_zero U oU)).
    change (0 = a.1 y v - a.1 y v). cring_paths.
  Qed.

  Lemma cohomologous_sym `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) (a b : closed_form U k) (h : cohomologous U k a b)
    : cohomologous U k b a.
  Proof.
    refine (isexacton_ext U _ _ (fun y v _ => _) (isexacton_sub U oU _ _ (isexacton_zero U oU) h)).
    change (0 - (a.1 y v - b.1 y v) = b.1 y v - a.1 y v). cring_paths.
  Qed.

  Lemma cohomologous_trans `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) (a b c : closed_form U k) (h : cohomologous U k a b)
    (h' : cohomologous U k b c) : cohomologous U k a c.
  Proof.
    refine (isexacton_ext U _ _ (fun y v _ => _)
              (isexacton_sub U oU _ _ h (isexacton_sub U oU _ _ (isexacton_zero U oU) h'))).
    change ((a.1 y v - b.1 y v) - (0 - (b.1 y v - c.1 y v)) = a.1 y v - c.1 y v). cring_paths.
  Qed.

  (** The zero class. *)
  Definition closed_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) : closed_form U k
    := ((fun _ _ => 0); (issmoothformon_zero U oU, exact_closed U oU _ (isexacton_zero U oU))).

  Definition derham_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) : derham U k := class_of _ (closed_zero U oU k).

  Example closed_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (k : nat) (x : fvec (R := R) n) (v : Fin k -> fvec (R := R) n)
    : (closed_zero U oU k).1 x v = 0
    := idpath.

  (** An exact closed form has the zero class. *)
  Theorem derham_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      {k : nat} (a : closed_form U k) (he : IsExactOn U a.1)
    : class_of (cohomologous U k) a = (derham_zero U oU) k.
  Proof.
    refine (qglue _). refine (isexacton_ext U _ _ (fun y v _ => _) he).
    change (a.1 y v = a.1 y v - 0). cring_paths.
  Qed.

End Relation.

(** Two closed forms have one class exactly when they are cohomologous. *)
Theorem path_derham `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (k : nat) (a b : closed_form U k)
  : cohomologous U k a b <~> class_of (cohomologous U k) a = class_of (cohomologous U k) b.
Proof.
  exact (@path_quotient _ _ (cohomologous U k) (fun c d => _) (cohomologous_trans U oU k)
           (cohomologous_sym U oU k) (cohomologous_refl U oU k) a b).
Qed.

(** * 3. Degree zero *)

Section DegreeZero.

  (** A constant function is a closed [0]-form. *)
  Definition closed_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (c : R) : closed_form U 0.
  Proof.
    refine ((fun _ _ => c); ((_, fun v => issmoothon_const U oU c), _)).
    - intros _ _. split.
      + constructor; intros v [].
      + intros v [].
    - intros D hD x ux.
      assert (h0 : IsFormDerivOn (k := 0%nat) U (fun _ _ => c) (fun _ _ _ => 0)).
      { intros y _ v j. exact (derivable_pt_lim_const c 0). }
      refine (ext_deriv_unique U oU _ _ (fun _ _ _ => idpath) D _ hD h0 x ux @ _).
      apply path_forall; intro v. exact (ext_deriv_const_zero x v).
  Defined. (* data: the form must compute, as closed_const_at shows *)

  Example closed_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (c : R) (x : fvec (R := R) n) (v : Fin 0 -> fvec (R := R) n)
    : (closed_const U oU c).1 x v = c
    := idpath.

End DegreeZero.

(** On an inhabited [U], different constants have different classes, so the
    relation does not collapse [H⁰]. *)
Theorem derham_const_inj `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (x : fvec (R := R) n) (ux : U x) (c d : R)
  (h : class_of (cohomologous U 0) (closed_const U oU c)
       = class_of (cohomologous U 0) (closed_const U oU d))
  : c = d.
Proof.
  pose proof (ap10 ((path_derham U oU 0%nat _ _)^-1 h x ux) (fun i : Fin 0 => Empty_rec i)) as e.
  change (c - d = 0) in e.
  refine (_ @ ap (fun t => t + d) e @ _).
  - cring_paths.
  - change (0 + d = d). cring_paths.
Qed.
