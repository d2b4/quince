(** The Cayley–Dickson construction on the join of two suspensions
    (Buchholtz and Rijke, arXiv:1610.01134). For a Cayley–Dickson
    imaginaroid [A] whose multiplication on [psusp A] is associative,
    the join [pjoin (psusp A) (psusp A)] is an H-space: on the two ends
    the multiplication is the classical
    [(a, b) (c, d) = (a c - d b*, a* d + c b)], in spherical form, and
    the point [joinl North] is its unit on both sides.

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.CayleyDickson, lines 157–288 (section
    [ImaginaroidHSpace]); the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).
    Upstream's [SgOp] and [MonUnit] instances on the join are the
    operation Hierarchy's [Mult] of SyntheticHomotopy/HSpace with the
    point as unit; the double recursion is SyntheticHomotopy/JoinEmpty's
    [Join_rec2], the diamonds SyntheticHomotopy/JoinPaths'.

    Contents:
    1. Four identities in the suspension
    2. The multiplication on the join
    3. Its units

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor, CayleyDickson,
    HSpace, PointedSusp, JoinCore, JoinPaths, JoinEmpty; Hierarchy
    Suspension, Operations, Notations; HoTT Basics, Types, Pointed.Core,
    Cubical (DPath, PathSquare).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From HoTT Require Import Cubical.DPath Cubical.PathSquare.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import
  HSpace PointedSusp CayleyDickson JoinCore JoinPaths JoinEmpty.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

Section ImaginaroidHSpace.

  Context {A : Type} {neg : A -> A} `{IsHSpace (psusp A)}
    `{!IsCayleyDicksonImaginaroid A neg}
    (assoc : forall x y z : psusp A, x * (y * z) = (x * y) * z).

  (** Upstream's local instances, so that the multiplication is found
      on [Susp A], the type of [conj x]. *)
  Local Instance mult_susp : Mult (Susp A) := @hspace_op (psusp A) _.

  Local Notation ng := (negate_susp neg).
  Local Notation conj := (conjugate_susp neg).
  Local Notation one := (point (psusp A)).

  (** * 1. Four identities in the suspension *)

  Section Lemmata.

    Context (a b c d : psusp A).

    Local Definition f := (fun x : psusp A => a * (c * ng x)).
    Local Definition g := (fun y : psusp A => c * (y * b)).

    Definition cd_lemma1 : f (ng one) = a * c.
    Proof.
      unfold f; apply ap; exact (hspace_right_identity c).
    Defined. (* data: a path in the suspension *)

    Definition cd_lemma2 : f (conj c * conj a * d * conj b) = ng d * conj b.
    Proof.
      unfold f.
      rewrite 2 (cds_factorneg_r (X := psusp A) (neg := ng) (conj := conj)).
      rewrite 3 assoc.
      rewrite <- (cds_conj_distr (X := psusp A) (neg := ng) (conj := conj)).
      rewrite (cds_conj_right_inverse (X := psusp A) (neg := ng) (conj := conj)
                 (a * c)).
      rewrite (hspace_left_identity d).
      symmetry.
      apply (cds_factorneg_l (X := psusp A) (neg := ng) (conj := conj)).
    Defined. (* data: a path in the suspension *)

    Definition cd_lemma3 : g one = c * b.
    Proof.
      unfold g; apply ap; exact (hspace_left_identity b).
    Defined. (* data: a path in the suspension *)

    Definition cd_lemma4 : g (conj c * conj a * d * conj b) = conj a * d.
    Proof.
      unfold g.
      rewrite <- (assoc _ (conj b) b).
      rewrite (cds_conj_left_inverse (X := psusp A) (neg := ng) (conj := conj) b).
      rewrite (hspace_right_identity (X := psusp A) (conj c * conj a * d)).
      rewrite 2 assoc.
      rewrite (cds_conj_right_inverse (X := psusp A) (neg := ng) (conj := conj) c).
      rewrite <- assoc.
      apply hspace_left_identity.
    Defined. (* data: a path in the suspension *)

  End Lemmata.

  Arguments f {_ _}.
  Arguments g {_ _}.

  (** * 2. The multiplication on the join *)

  (** The diamond that closes the square of the double recursion. *)
  Definition cd_diamond (s : Susp A) : Diamond (ng one) s one s.
  Proof.
    revert s.
    srapply Susp_ind; hnf.
    1: by apply diamond_v_sq.
    1: by apply diamond_h_sq.
    intro a.
    apply diamond_twist.
  Defined. (* data: a square of paths in the join *)

  (** In algebraic form [(a, b) (c, d) = (a c - d b*, a* d + c b)]; this
      is its spherical form. *)
  Definition cd_op : Mult (pjoin (psusp A) (psusp A)).
  Proof.
    snapply Join_rec2.
    - exact (fun a b => joinl (a * b)).
    - exact (fun a b => joinr (conj a * b)).
    - exact (fun a b => joinr (b * a)).
    - exact (fun a b => joinl (ng b * conj a)).
    - intros; apply jglue.
    - intros; symmetry; apply jglue.
    - intros; apply jglue.
    - intros; symmetry; apply jglue.
    - intros a b c d; cbn beta.
      symmetry.
      apply sq_path.
      rewrite <- (cd_lemma1 a c), <- (cd_lemma2 a b c d).
      rewrite <- (cd_lemma3 b c), <- (cd_lemma4 a b c d).
      refine (sq_GGGG _ _ _ _ _).
      2,4: apply ap.
      1,2,3,4: srapply (Join_rec_beta_jglue _ _ (fun a b => jglue (f a) (g b))).
      refine (sq_cGcG _ _ _).
      1,2: exact (ap_V _ (jglue _ _ )).
      refine (@sq_ap _ _ _ _ _ _ _ (jglue _ _) (jglue _ _)^
                (jglue _ _) (jglue _ _)^ _).
      exact (cd_diamond _).
  Defined. (* computes: in cd_op_joinl *)

  Example cd_op_joinl (x y : psusp A)
    : cd_op (joinl x) (joinl y) = joinl (x * y)
    := idpath.

  Example cd_op_joinr (x y : psusp A)
    : cd_op (joinr x) (joinr y) = joinl (ng y * conj x)
    := idpath.

  (** * 3. Its units *)

  Definition cd_op_left_identity (x : pjoin (psusp A) (psusp A))
    : cd_op pt x = x.
  Proof.
    revert x.
    snapply Join_ind_Flr.
    1,2: exact (fun _ => ap _ (hspace_left_identity _)).
    intros a b.
    lhs napply whiskerR.
    1: exact (Join_rec_beta_jglue _ _ _ a b).
    symmetry.
    apply join_natsq.
  Defined. (* data: a path in the join, the H-space's unit law *)

  Definition cd_op_right_identity (x : pjoin (psusp A) (psusp A))
    : cd_op x pt = x.
  Proof.
    revert x.
    snapply Join_ind_Flr.
    1: exact (fun _ => ap joinl (hspace_right_identity _)).
    1: exact (fun _ => ap joinr (hspace_left_identity _)).
    intros a b.
    lhs napply whiskerR.
    1: exact (Join_rec_beta_jglue _ _ _ a b).
    simpl; symmetry.
    apply join_natsq.
  Defined. (* data: a path in the join, the H-space's unit law *)

  (** A definition, not an instance: it needs [assoc], which instance
      search does not find. *)
  Definition ishspace_cd_join : IsHSpace (pjoin (psusp A) (psusp A))
    := Build_IsHSpace _ cd_op cd_op_left_identity cd_op_right_identity.

  Example ishspace_cd_join_unit
    : point (pjoin (psusp A) (psusp A)) = joinl North
    := idpath.

End ImaginaroidHSpace.
