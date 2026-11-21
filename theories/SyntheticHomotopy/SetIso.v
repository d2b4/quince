(** A map of sets that is an epimorphism and a monomorphism is an
    equivalence ([isequiv_isepi_ismono]): it is surjective by
    SetEpi's [isepi_issurj] and injective, so each fibre has exactly
    one point, merely, and unique choice gives the inverse.

    Re-proved from Coq-HoTT (commit fd312335), module HIT.iso; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Epi and mono is equivalence
    2. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.HIT.iso; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 35 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.Bool Types.Universe HSet.
From Quince.Hierarchy Require Import UniqueChoice.
From Quince.SyntheticHomotopy Require Import SetEpi.

Local Open Scope path_scope.

(** * 1. Epi and mono is equivalence *)

Section iso.
  Context `{Univalence}.
  Variables X Y : HSet.
  Variable f : X -> Y.

  (** The fibres of an injective map have at most one point. *)
  Lemma atmost1P_isinj (injf : IsInjective f)
    : forall y : Y, atmost1P (fun x => f x = y).
  Proof.
    intros y x x' p q.
    apply (injective f).
    exact (p @ q^).
  Defined. (* computes: the example atmost1P_isinj_idmap_true reduces it *)

  Definition isequiv_isepi_ismono (epif : isepi f) (monof : ismono f)
    : IsEquiv f.
  Proof.
    pose proof (@isepi_issurj _ _ _ f epif) as surjf.
    pose proof (isinj_ismono _ monof) as injf.
    pose proof (unique_choice
                  (fun y x => f x = y)
                  _
                  (fun y => (@center _ (surjf y), atmost1P_isinj injf y)))
      as H_unique_choice.
    apply (isequiv_adjointify _ H_unique_choice.1).
    - intro.
      apply H_unique_choice.2.
    - intro.
      apply injf.
      apply H_unique_choice.2.
  Defined. (* data: the inverse, from unique choice *)
End iso.

(** * 2. Examples *)

(** The fibres of the identity of [Bool] have at most one point. *)
Example atmost1P_isinj_idmap `{Univalence} (b : Bool)
  : atmost1P (fun x : Bool => x = b)
  := atmost1P_isinj (Build_HSet Bool) (Build_HSet Bool) idmap
       (fun x y p => p) b.

(** It computes: two points of a fibre are joined by [p @ q^]. *)
Example atmost1P_isinj_idmap_true `{Univalence}
  : atmost1P_isinj_idmap true true true 1 1 = 1
  := 1.

(** The identity of [Bool], an epimorphism and a monomorphism, is an
    equivalence. *)
Example isequiv_isepi_ismono_idmap `{Univalence}
  : IsEquiv (idmap : Bool -> Bool)
  := isequiv_isepi_ismono (Build_HSet Bool) (Build_HSet Bool) idmap
       isepi_idmap_bool (fun Z g h p => p).
