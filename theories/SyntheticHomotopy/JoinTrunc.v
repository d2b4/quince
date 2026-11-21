(** Joins and truncation levels: the join with a contractible type is
    contractible, the join of two propositions is a proposition and
    is their disjunction [hor], maps out of a join into a proposition
    are maps out of either factor once the other has a map to it, and
    the join of an [m]-connected and an [n]-connected type is
    [(m +2+ n)]-connected.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.Join.Core (lines 821-900); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's definitions and proofs.

    Contents:
    1. Contractible types and propositions
    2. Connectivity

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Join.Core (lines 821–900:
    section JoinTrunc, contr_join, ishprop_join, equiv_into_hprop,
    equiv_join_hor, isconnected_join); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 72 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Pushout Truncations.Core
  Truncations.Connectedness Homotopy.NullHomotopy.
From Quince.SyntheticHomotopy Require Import JoinCore JoinPaths JoinSym.

Local Open Scope path_scope.

(** * 1. Contractible types and propositions *)

(** Joining with a contractible type produces a contractible type. *)
Global Instance contr_join A B `{Contr A} : Contr (JoinT A B).
Proof.
  apply (Build_Contr _ (joinl (center A))).
  snapply Join_ind.
  - intros a; apply ap, contr.
  - intros b; apply jglue.
  - intros a b; cbn.
    lhs napply transport_paths_r.
    apply triangle_h.
Defined. (* computes: its center is joinl of the center *)

(** Its center is the left point at the center. *)
Example center_join_unit (B : Type)
  : center (JoinT Unit B) = joinl tt
  := idpath.

(** The join of hprops is an hprop. *)
Global Instance ishprop_join `{Funext} A B `{IsHProp A} `{IsHProp B}
  : IsHProp (JoinT A B).
Proof.
  apply hprop_inhabited_contr.
  snapply Join_rec.
  - intros a; apply contr_join.
    exact (contr_inhabited_hprop A a).
  - intros b; refine (contr_equiv (JoinT B A) (equiv_join_sym B A)).
    apply contr_join.
    exact (contr_inhabited_hprop B b).
  (* The two proofs of contractibility are equal because [Contr] is an
     [HProp]. This uses [Funext]. *)
  - intros a b; apply path_ishprop.
Qed.

Lemma equiv_into_hprop `{Funext} {A B P : Type} `{IsHProp P} (f : A -> P)
  : (JoinT A B -> P) <~> (B -> P).
Proof.
  apply equiv_iff_hprop.
  1: exact (fun f => f o joinr).
  intros g.
  snapply Join_rec.
  1,2: assumption.
  intros a b.
  apply path_ishprop.
Defined. (* data: an equivalence *)

(** And coincides with their disjunction. *)
Definition equiv_join_hor `{Funext} A B `{IsHProp A} `{IsHProp B}
  : JoinT A B <~> hor A B.
Proof.
  apply equiv_iff_hprop.
  - exact (Join_rec (fun a => tr (inl a)) (fun b => tr (inr b))
      (fun _ _ => path_ishprop _ _)).
  - apply Trunc_rec, push.
Defined. (* computes: its map is checked below *)

Example equiv_join_hor_joinl `{Funext}
  : equiv_join_hor Unit Empty (joinl tt) = tr (inl tt)
  := idpath.

(** * 2. Connectivity *)

(** Joins add connectivity. *)
Global Instance isconnected_join `{Funext} {m n : trunc_index}
  (A B : Type) `{IsConnected m A} `{IsConnected n B}
  : IsConnected (m +2+ n) (JoinT A B).
Proof.
  apply isconnected_from_elim; intros C ? k.
  transparent assert (f : (A -> {s : Unit -> C &
                                 forall x, s tt = k (joinr x)})).
  { intros a; exists (fun _ => k (joinl a)); intros b.
    exact (ap k (jglue a b)). }
  assert (h : NullHomotopy f).
  { rapply (isconnected_elim m).
    rapply (istrunc_extension_along_conn (n:=n)). }
  unfold NullHomotopy in *; destruct h as [[c g] h].
  exists (c tt).
  snapply Join_ind.
  - intros a; cbn beta. exact (ap10 (h a)..1 tt).
  - intros b; cbn beta. exact (g b)^.
  - intros a b.
    transport_paths Fl.
    apply moveL_pV, moveR_Mp.
    lhs_V napply (apD10 (h a)..2 b); simpl.
    lhs napply transport_forall_constant.
    napply transport_paths_Fl.
Qed.
