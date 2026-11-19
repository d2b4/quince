(** De Rham cohomology of a manifold. [mderham k] is the set quotient of closed
    smooth [k]-forms by "the difference is exact", with two forms in one class exactly
    when they are cohomologous ([path_mderham]). In degree [0], distinct constants
    have distinct classes on a nonempty manifold ([mderham_const_inj]). The vector
    space structure, and Michor's algebra, are not built here.

    Original, over [Differential/ManifoldClosedForms]; the shape of [Differential/DeRham].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 11.1 (p. 131);
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), section 10.3
    (p. 135). Michor's [M] is second countable and metrizable and may have boundary;
    here [M] is Hausdorff with one smooth atlas, without boundary.

    Contents:
    1. The quotient
    2. Its equality
    3. Degree zero

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Analysis Require Import Derivatives.
From Quince.Differential Require Import SmoothOn SmoothLocal Forms FormSums ClosedForms Chart Atlas
  Tangent ManifoldForm FormChart ManifoldExtDeriv ManifoldClosedForms.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section MDeRham.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  #[local] Existing Instances plus_tangent scalar_tangent.

  Local Notation mform := (manifold_form psi Vc).
  Local Notation SM := (IsSmoothMForm Uc phi psi Vc).
  Local Notation CL := (IsMClosed Uc phi psi Vc).
  Local Notation EX := (IsMExact Uc phi psi Vc).
  Local Notation sub := (mform_sub psi Vc).
  Local Notation ex_ext := (ismexact_ext Uc phi psi Vc).
  Local Notation ex_zero := (ismexact_zero Uc phi psi Vc).
  Local Notation ex_sub := (ismexact_sub Uc phi psi Vc).

  (** * 1. The quotient *)

  Definition mclosed_form `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) : Type := {w : mform k & prod (SM w) (CL w)}.

  Definition mcohomologous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (k : nat) (a b : mclosed_form k) : Type := EX (sub a.1 b.1).

  Definition mderham `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) : Type := Quotient (mcohomologous k).

  Example mcohomologous_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (a b : mclosed_form 0)
    : mcohomologous 0 a b = forall p v, a.1 p v - b.1 p v = 0
    := idpath.

  Lemma mcohomologous_refl `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) (a : mclosed_form k) : mcohomologous k a a.
  Proof.
    refine (ex_ext _ _ (fun p v => _) ex_zero).
    change (0 = a.1 p v - a.1 p v). cring_paths.
  Qed.

  Lemma mcohomologous_sym `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) (a b : mclosed_form k) (h : mcohomologous k a b)
    : mcohomologous k b a.
  Proof.
    refine (ex_ext _ _ (fun p v => _) (ex_sub _ _ ex_zero h)).
    change (0 - (a.1 p v - b.1 p v) = b.1 p v - a.1 p v). cring_paths.
  Qed.

  Lemma mcohomologous_trans `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (k : nat) (a b c : mclosed_form k) (h : mcohomologous k a b)
    (h' : mcohomologous k b c) : mcohomologous k a c.
  Proof.
    refine (ex_ext _ _ (fun p v => _) (ex_sub _ _ h (ex_sub _ _ ex_zero h'))).
    change ((a.1 p v - b.1 p v) - (0 - (b.1 p v - c.1 p v)) = a.1 p v - c.1 p v). cring_paths.
  Qed.

  (** The zero class. *)
  Definition mclosed_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) : mclosed_form k
    := ((fun _ _ => 0);
        (issmoothmform_zero Uc phi psi Vc, mexact_closed Uc phi psi Vc _ ex_zero)).

  Definition mderham_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) : mderham k := class_of _ (mclosed_zero k).

  Example mclosed_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) (p : M) (v : Fin k -> tangent_space psi Vc p)
    : (mclosed_zero k).1 p v = 0
    := idpath.

  (** An exact closed form has the zero class. *)
  Theorem mderham_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (a : mclosed_form k) (he : EX a.1)
    : class_of (mcohomologous k) a = mderham_zero k.
  Proof.
    refine (qglue _). refine (ex_ext _ _ (fun p v => _) he).
    change (a.1 p v = a.1 p v - 0). cring_paths.
  Qed.

  (** * 2. Its equality *)

  Theorem path_mderham `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (k : nat) (a b : mclosed_form k)
    : mcohomologous k a b <~> class_of (mcohomologous k) a = class_of (mcohomologous k) b.
  Proof.
    exact (@path_quotient _ _ (mcohomologous k) (fun c d => _) (mcohomologous_trans k)
             (mcohomologous_sym k) (mcohomologous_refl k) a b).
  Qed.

  (** * 3. Degree zero *)

  (** A constant function is a closed [0]-form. *)
  Definition mclosed_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (c : R) : mclosed_form 0.
  Proof.
    refine ((fun _ _ => c); ((_, _), _)).
    - intro p. split.
      + constructor; intros v [].
      + intros v [].
    - intros i v.
      refine (issmoothon_ext (Vc i) (fun _ => c) _ (fun y hy => _)
                (issmoothon_const (Vc i) (atlas_open_cod Uc phi psi Vc i) c)).
      exact (chart_form_on Uc phi psi Vc (fun _ _ => c) i y hy v)^.
    - intros hw hs p X.
      refine (mform_path_chart Uc phi psi Vc (mform_d Uc phi psi Vc _ hw hs) (fun _ _ => 0) _ p X).
      intros i y hy v.
      rewrite (chart_form_mform_d Uc phi psi Vc _ hw hs i y hy v),
        (chart_form_on Uc phi psi Vc (fun _ _ => 0) i y hy v).
      set (oV := atlas_open_cod Uc phi psi Vc i).
      assert (h0 : IsFormDerivOn (k := 0%nat) (Vc i) (chart_form Uc phi psi Vc (fun _ _ => c) i)
                     (fun _ _ _ => 0)).
      { intros z hz u j.
        refine (rpartial_eq_on (Vc i) oV (fun _ => c) _ z hz j _
                  (fun t ht => (chart_form_on Uc phi psi Vc (fun _ _ => c) i t ht u)^) _).
        exact (derivable_pt_lim_const c 0). }
      refine (ap10 (ext_deriv_unique (Vc i) oV _ _ (fun _ _ _ => idpath) _ _
                      (isformderivon_chart Uc phi psi Vc _ hs i) h0 y hy) v @ _).
      exact (ext_deriv_const_zero y v).
  Defined. (* data: the form must compute, as mclosed_const_at shows *)

  Example mclosed_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (c : R) (p : M) (v : Fin 0 -> tangent_space psi Vc p)
    : (mclosed_const c).1 p v = c
    := idpath.

  (** On a nonempty manifold, distinct constants have distinct classes. *)
  Theorem mderham_const_inj `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (c d : R)
    (h : class_of (mcohomologous 0) (mclosed_const c)
         = class_of (mcohomologous 0) (mclosed_const d))
    : c = d.
  Proof.
    pose proof ((path_mderham 0%nat _ _)^-1 h p (fun i : Fin 0 => Empty_rec i)) as e.
    change (c - d = 0) in e.
    refine (_ @ ap (fun t => t + d) e @ _).
    - cring_paths.
    - change (0 + d = d). cring_paths.
  Qed.

End MDeRham.
