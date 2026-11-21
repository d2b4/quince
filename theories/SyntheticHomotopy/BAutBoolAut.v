(** [BAut Bool] is equivalent to its own automorphism type, as [Bool]
    is: [Z] goes to the involution [Z ** -]. Every automorphism of
    [BAut Bool] therefore commutes with the central flip, which gives a
    nontrivial 2-central element [negb_center2_baut_baut_bool] of
    [BAut (BAut Bool)].

    Re-proved from Coq-HoTT Spaces.BAut.Bool (lines 369–443) onto the
    Quince tower, with upstream's definitions and proofs, over the
    Hierarchy/BAut, BAutCenter, BAutBool and BAutBoolPairing.
    BAutBoolIncoherent takes the 2-central element as a
    quasi-idempotence witness of the identity to show that not every
    such witness is coherent.

    Contents:
    1. Automorphisms of [BAut Bool]
    2. A nontrivial 2-central element of [BAut (BAut Bool)]

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Spaces.BAut.Bool (lines 369–443); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 64 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From Quince.Hierarchy Require Import BAut BAutCenter.
From Quince.SyntheticHomotopy Require Import BAutBool BAutBoolPairing.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope baut_bool_scope.

Section AssumeUnivalence.
  Context `{Univalence}.

  (** * 1. Automorphisms of [BAut Bool] *)

  (** ** Automorphisms of [BAut Bool] *)

  (** Interestingly, like [Bool] itself, [BAut Bool] is equivalent to its
      own automorphism group. *)

  (** An initial lemma: every automorphism of [BAut Bool] and its inverse
      are "adjoint" with respect to the pairing. *)
  Definition aut_baut_bool_moveR_pairing_V
             (e : BAut Bool <~> BAut Bool) (Z W : BAut Bool)
  : (e^-1 Z ** W) = (Z ** e W).
  Proof.
    apply path_baut; simpl.
    refine ((equiv_equiv_path _ _) oE _ oE (equiv_equiv_path _ _)^-1).
    refine (_ oE (@equiv_moveL_equiv_M _ _ e _ W Z) oE _).
    - apply equiv_inverse, equiv_path_sigma_hprop.
    - apply equiv_path_sigma_hprop.
  Defined. (* data: a path of [BAut Bool], a 1-type *)

  Definition equiv_baut_bool_aut_baut_bool
  : BAut Bool <~> (BAut Bool <~> BAut Bool).
  Proof.
    simple refine (equiv_adjointify _ _ _ _).
    - intros Z.
      refine (equiv_involution (fun W => Z ** W) _).
      intros W.
      refine ((baut_bool_pairing_ZZ_Z Z Z W)^ @ _).
      refine (_ @ baut_bool_pairing_1Z W).
      apply (ap (fun Y => Y ** W)).
      apply baut_bool_pairing_ZZ.
    - intros e.
      exact (e^-1 pt).
    - intros e.
      apply path_equiv, path_arrow; intros Z; simpl.
      refine (aut_baut_bool_moveR_pairing_V e pt Z @ _).
      apply baut_bool_pairing_1Z.
    - intros Z.
      apply baut_bool_pairing_Z1.
  Defined. (* data: an equivalence *)

  (** * 2. A nontrivial 2-central element of [BAut (BAut Bool)] *)

  (** Putting all of this together, we can construct a nontrivial
      2-central element of [BAut (BAut Bool)]. *)

  Definition center_baut_bool_central
             (g : BAut Bool <~> BAut Bool) (W : BAut Bool)
  : ap g (negb_center_baut_bool W) = negb_center_baut_bool (g W).
  Proof.
    revert g; equiv_intro equiv_baut_bool_aut_baut_bool Z.
    simpl.
    baut_reduce.
    refine (_ @ apD negb_center_baut_bool (baut_bool_pairing_1Z pt)^).
    rewrite transport_paths_lr, inv_V.
    apply moveL_pV.
    exact (concat_A1p baut_bool_pairing_1Z (negb_center_baut_bool pt)).
  Qed.

  Definition negb_center2_baut_baut_bool
  : forall B : BAut (BAut Bool), (idpath B) = (idpath B).
  Proof.
    refine (center2_baut (BAut Bool) _).
    exists negb_center_baut_bool.
    exact center_baut_bool_central.
  Defined. (* data: a 2-central element *)

  Definition nontrivial_negb_center_baut_baut_bool
  : negb_center2_baut_baut_bool <> (fun Z => idpath (idpath Z)).
  Proof.
    intros oops.
    exact (nontrivial_negb_center_baut_bool
             (((ap (center2_baut (BAut Bool)))^-1
                (oops @ (id_center2_baut (BAut Bool))^))..1)).
  Qed.

  Example equiv_baut_bool_aut_baut_bool_apply (Z W : BAut Bool)
    : equiv_baut_bool_aut_baut_bool Z W = Z ** W
    := idpath.

End AssumeUnivalence.
