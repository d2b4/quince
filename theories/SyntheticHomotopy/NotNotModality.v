(** The double-negation modality: [X ↦ ~~X] is a modality (the HoTT Book,
    first edition, Exercise 7.12), whose modal types are the stable
    propositions, those [P] with [~~P -> P].  It is apparently not
    accessible without propositional resizing.

    Re-proved from Coq-HoTT Modalities.Notnot over the kernel's
    [Modality] library, with upstream's definitions and proofs.

    Contents:
    1. The modality
    2. Its modal types

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Notnot; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 25 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.HProp.
From HoTT Require Import Modalities.Modality.

Local Open Scope path_scope.

(** * 1. The modality *)

Definition NotNot `{Funext} : Modality.
Proof.
  snapply easy_modality.
  - intros X; exact (~~X).
  - exact @not_not_unit.
  - cbn beta; intros A B f z nBz.
    apply z; intros a.
    exact (f a (transport (fun x => ~ (B x))
                          (path_ishprop _ _)
                          nBz)).
  - cbn beta; intros A B f a.
    apply path_ishprop.
  - cbn beta; intros A z z'.
    refine (isequiv_iff_hprop _ _).
    intros; apply path_ishprop.
Defined. (* data: the modality *)

(** The reflection of [X] is [~~X], and its unit [not_not_unit]. *)
Example O_reflector_notnot `{Funext} (X : Type)
  : O_reflector NotNot X = ~~X
  := idpath.

Example to_notnot `{Funext} (X : Type) (x : X)
  : to NotNot X x = not_not_unit x
  := idpath.

(** * 2. Its modal types *)

(** The modal types are those for which [not_not_unit : P -> ~~P] is
    an equivalence: the stable propositions. *)
Definition inO_notnot `{Funext} (P : Type)
  : In NotNot P <~> (Stable P * IsHProp P)
  := equiv_isequiv_not_not_unit_stable_hprop P.
