(** Cayley–Dickson spheroids and imaginaroids, the algebra of the
    Cayley–Dickson construction in homotopy type theory (Buchholtz and
    Rijke, arXiv:1610.01134). A Cayley–Dickson spheroid is an H-space
    [X] with a negation and a conjugation, both involutions, the
    conjugation keeping the point, a left inverse for the
    multiplication and reversing products, commuting with the negation,
    and the negation factoring out of a right factor; it then factors
    out of a left factor too, and the conjugate is a right inverse. A
    map [neg] on [A] gives a conjugation [functor_susp neg] and a
    negation [susp_neg A o functor_susp neg] on [Susp A], commuting
    involutions when [neg] is one. A Cayley–Dickson imaginaroid is a
    type [A] with an involution [neg] and an H-space on [psusp A] for
    which these satisfy the spheroid's remaining laws, so that [psusp A]
    is a spheroid.

    Buchholtz and Rijke's imaginaroid law is [x x* = 1]; upstream and
    this file ask for the left inverse [x* x = 1], the same law under
    the involutive conjugation.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.CayleyDickson, lines 1–156 (to
    [cdi_negate_susp_factornegleft]); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md). Restated: upstream's laws are
    instances of the operation classes of Coq-HoTT's
    [Classes.interfaces] ([Involutive], [LeftInverse], [DistrOpp],
    [SwapOp], [FactorNegRight]), which are re-prove names; here they are
    the fields of [IsCayleyDicksonSpheroid] and
    [IsCayleyDicksonImaginaroid] over explicit operations [neg] and
    [conj], the multiplication SyntheticHomotopy/HSpace's and its unit
    the point.

    Contents:
    1. Cayley–Dickson spheroids
    2. Negation and conjugation on suspensions
    3. Cayley–Dickson imaginaroids

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.CayleyDickson (lines 1–156:
    CayleyDicksonSpheroid, cds_factorneg_l, cds_conj_right_inv,
    conjugate_susp, negate_susp, swapop_conjugate_susp,
    involutive_conjugate_susp, involutive_negate_susp,
    CayleyDicksonImaginaroid, cds_susp_cdi); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 127 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Pointed.Core.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor SuspensionNeg.

From Quince.Hierarchy Require Import Notations.
From Quince.SyntheticHomotopy Require Import HSpace PointedSusp.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Cayley–Dickson spheroids *)

(** The seven laws [--x = x], [x** = x], [1* = 1], [(-x)* = -x*],
    [x(-y) = -(xy)], [(xy)* = y* x*] and [x* x = 1], with [x*] the
    conjugate. *)
Class IsCayleyDicksonSpheroid (X : pType) `{IsHSpace X} (neg conj : X -> X) := {
  cds_neg_involutive : forall x, neg (neg x) = x ;
  cds_conj_involutive : forall x, conj (conj x) = x ;
  cds_conj_pt : conj pt = pt ;
  cds_conj_left_inverse : forall x, conj x * x = pt ;
  cds_conj_distr : forall x y, conj (x * y) = conj y * conj x ;
  cds_swap : forall x, conj (neg x) = neg (conj x) ;
  cds_factorneg_r : forall x y, x * neg y = neg (x * y) }.

Section SpheroidProperties.

  Context {X : pType} `{IsHSpace X} {neg conj : X -> X}
    `{!IsCayleyDicksonSpheroid X neg conj}.

  Local Instance isequiv_cds_conj : IsEquiv conj
    := isequiv_adjointify conj conj cds_conj_involutive cds_conj_involutive.

  Definition cds_factorneg_l (x y : X) : neg x * y = neg (x * y).
  Proof.
    apply (equiv_inj conj).
    lhs exact (cds_conj_distr (neg x) y).
    rhs exact (cds_swap (x * y)).
    rhs exact (ap neg (cds_conj_distr x y)).
    rhs_V exact (cds_factorneg_r (conj y) (conj x)).
    apply ap.
    apply cds_swap.
  Defined. (* data: a path in an H-space, not a proposition *)

  Definition cds_conj_right_inverse (x : X) : x * conj x = pt.
  Proof.
    lhs_V exact (ap (fun y => y * conj x) (cds_conj_involutive x)).
    apply cds_conj_left_inverse.
  Defined. (* data: a path in an H-space, not a proposition *)

End SpheroidProperties.

(** * 2. Negation and conjugation on suspensions *)

Definition conjugate_susp {A : Type} (neg : A -> A) : Susp A -> Susp A
  := functor_susp neg.

Definition negate_susp {A : Type} (neg : A -> A) : Susp A -> Susp A
  := susp_neg A o conjugate_susp neg.

Example negate_susp_north {A : Type} (neg : A -> A)
  : negate_susp neg North = South
  := idpath.

Example conjugate_susp_north {A : Type} (neg : A -> A)
  : conjugate_susp neg North = North
  := idpath.

(** The two commute. *)
Definition swap_conjugate_negate_susp {A : Type} (neg : A -> A) (x : Susp A)
  : conjugate_susp neg (negate_susp neg x) = negate_susp neg (conjugate_susp neg x).
Proof.
  symmetry.
  napply susp_neg_natural.
Defined. (* data: a path in a suspension *)

(** A functor applied to an involution gives an involution. *)
Definition involutive_conjugate_susp {A : Type} (neg : A -> A)
  (inv : forall a, neg (neg a) = a) (x : Susp A)
  : conjugate_susp neg (conjugate_susp neg x) = x.
Proof.
  lhs_V napply functor_susp_compose.
  rhs_V napply functor_susp_idmap.
  napply functor2_susp.
  exact inv.
Defined. (* data: a path in a suspension *)

(** A composite of commuting involutions is an involution. *)
Definition involutive_negate_susp {A : Type} (neg : A -> A)
  (inv : forall a, neg (neg a) = a) (x : Susp A)
  : negate_susp neg (negate_susp neg x) = x.
Proof.
  unfold negate_susp.
  lhs napply ap.
  1: napply swap_conjugate_negate_susp.
  lhs napply susp_neg_inv.
  exact (involutive_conjugate_susp neg inv x).
Defined. (* data: a path in a suspension *)

(** * 3. Cayley–Dickson imaginaroids *)

Class IsCayleyDicksonImaginaroid (A : Type) (neg : A -> A)
  `{IsHSpace (psusp A)} := {
  cdi_neg_involutive : forall a, neg (neg a) = a ;
  cdi_factorneg_r : forall x y : psusp A,
    x * (negate_susp neg y : psusp A) = negate_susp neg (x * y) ;
  cdi_conj_left_inverse : forall x : psusp A,
    (conjugate_susp neg x : psusp A) * x = pt ;
  cdi_conj_distr : forall x y : psusp A,
    conjugate_susp neg (x * y)
    = (conjugate_susp neg y : psusp A) * conjugate_susp neg x }.

(** The suspension of an imaginaroid is a spheroid. *)
Global Instance iscds_susp_cdi {A : Type} {neg : A -> A} `{IsHSpace (psusp A)}
  `{!IsCayleyDicksonImaginaroid A neg}
  : IsCayleyDicksonSpheroid (psusp A) (negate_susp neg) (conjugate_susp neg).
Proof.
  snapply Build_IsCayleyDicksonSpheroid.
  - exact (involutive_negate_susp neg cdi_neg_involutive).
  - exact (involutive_conjugate_susp neg cdi_neg_involutive).
  - reflexivity.
  - exact cdi_conj_left_inverse.
  - exact cdi_conj_distr.
  - exact (swap_conjugate_negate_susp neg).
  - exact cdi_factorneg_r.
Defined. (* data: the spheroid's laws, which CayleyDicksonJoin uses *)
