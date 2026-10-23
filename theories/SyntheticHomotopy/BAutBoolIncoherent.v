(** An incoherent quasi-idempotent: the identity of [BAut (BAut Bool)]
    with BAutBoolAut's nontrivial 2-central element as its
    quasi-idempotence witness. Since the identity's splittings form a
    contractible type, not every witness is recovered from its own
    splitting, and not every quasi-idempotence witness of the identity
    comes from a splitting at all.

    Re-proved from Coq-HoTT Spaces.BAut.Bool.IncoherentIdempotent onto
    the Quince tower, with upstream's definitions and proofs, over
    SyntheticHomotopy's idempotents. Differences: upstream makes the
    section [s] an equivalence through Equiv.BiInv, above the kernel
    line; here [isequiv_adjointify] takes its right inverse from the
    hypothesis and its left inverse through the retraction [r].

    Contents:
    1. The witness and its splittings

    Layer: SyntheticHomotopy.
    Dependencies: Retract, PreIdempotent, QuasiIdempotent,
    CoherentIdempotent, BAutBool, BAutBoolAut; Hierarchy/BAut; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import BAut.
From Quince.SyntheticHomotopy Require Import Retract PreIdempotent
  QuasiIdempotent CoherentIdempotent BAutBool BAutBoolAut.

Local Open Scope path_scope.

(** * 1. The witness and its splittings *)

Section IncoherentQuasiIdempotent.
  Context `{Univalence}.

  (** We use the identity map, and the nontrivial 2-central element of
      [BAut (BAut Bool)]. *)
  Definition nontrivial_qidem_baut_baut_bool
  : IsQuasiIdempotent (preidem_idmap (BAut (BAut Bool)))
    := negb_center2_baut_baut_bool.

  Let ret := splitting_preidem_retractof_qidem (preidem_idmap (BAut (BAut Bool))).
  Let s := retract_sect ret.
  Let r := retract_retr ret.
  Let issect := retract_issect ret : r o s == idmap.

  (** Since the space of splittings of the identity pre-idempotent is
      contractible, nontriviality of this 2-central element implies that not
      every quasi-idempotence witness of the identity is recoverable from its
      own splitting. *)
  Definition splitting_preidem_notequiv_qidem_baut_baut_bool
  : ~ (s o r == idmap).
  Proof.
    intros oops.
    assert (p := oops nontrivial_qidem_baut_baut_bool).
    assert (q := oops (isqidem_idmap (BAut (BAut Bool)))); clear oops.
    apply nontrivial_negb_center_baut_baut_bool.
    refine (p^ @ ap s _ @ q).
    pose (contr_splitting_preidem_idmap (BAut (BAut Bool))).
    apply path_contr.
  Qed.

  (** Therefore, not every quasi-idempotence witness is obtainable from
      *any* splitting, i.e. it may not have any coherentification. *)
  Definition not_all_coherent_qidem_baut_baut_bool
  : ~ (forall q : IsQuasiIdempotent (preidem_idmap (BAut (BAut Bool))),
         { S : Splitting_PreIdempotent (preidem_idmap _) & s S = q }).
  Proof.
    intros oops.
    assert (IsEquiv s).
    { refine (isequiv_adjointify s (fun q => (oops q).1)
                (fun q => (oops q).2) _).
      intros S.
      refine ((issect _)^ @ _ @ issect S).
      apply ap, (oops (s S)).2. }
    apply splitting_preidem_notequiv_qidem_baut_baut_bool; intros q.
    refine (ap s (ap r (eisretr s q)^) @ _).
    refine (ap s (issect (s^-1 q)) @ _).
    apply eisretr.
  Qed.

  (** These results show only that not *every* quasi-idempotence witness
      is coherent.  "Clearly" the nontrivial quasi-idempotence witness
      [nontrivial_qidem_baut_baut_bool] should be the one that is not
      coherent.  To show this, we would probably need to show that
      [isqidem_idmap] *is* in the image of [s], and this seems rather annoying
      to do based on our construction of [splitting_preidem_retractof_qidem].
      *)

  Example nontrivial_qidem_baut_baut_bool_center
    : nontrivial_qidem_baut_baut_bool = negb_center2_baut_baut_bool
    := idpath.

End IncoherentQuasiIdempotent.
