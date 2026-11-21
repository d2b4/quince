(** Paths between short exact sequences of abelian groups. Under
    univalence, a path [E = F] in [AbSES B A] is an isomorphism of the
    middle groups commuting with both maps ([equiv_path_abses_iso]);
    by the short five lemma it is enough that the map be a homomorphism
    ([equiv_path_abses]), path data in Coq-HoTT's word. So [AbSES B A]
    is 1-truncated.

    The proof contracts the type of sequences with path data from [E],
    as an identity system: [AbGroupPath.abgroup_iso_ind] takes the
    isomorphism to the identity, the two commuting homotopies become
    paths of the maps, and [IsAbSES] is a proposition.

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([abses_path_data_iso],
    [equiv_path_abses_iso], [istrunc_abses], [path_abses_iso],
    [abses_path_data], [abses_path_data_to_iso],
    [equiv_path_abses_data], [equiv_path_abses], [path_abses]).
    Coq-HoTT goes through an [issig] equivalence and its
    transport lemmas for group homomorphisms; here the identity
    system is contracted directly.

    Contents:
    1. Paths as isomorphisms
    2. Paths as path data

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core
    (`abses_path_data_iso` to `path_abses`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 753 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Homotopy.IdentitySystems.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbGroupPath AbSES.

(** * 1. Paths as isomorphisms *)

Section PathIso.

  Context {B A : AbGroup}.

  (** An isomorphism of the middles commuting with both maps. *)
  Definition abses_path_data_iso (E F : AbSES B A) : Type
    := {phi : AbGroupIso E F
        & (forall a, phi (abses_inclusion E a) = abses_inclusion F a)
          * (forall e, abses_projection E e = abses_projection F (phi e))}.

  Definition abses_path_data_iso_id (E : AbSES B A) : abses_path_data_iso E E
    := (abgroup_iso_id E; (fun _ => idpath, fun _ => idpath)).

  (** The sequences with such an isomorphism from [E] form a
      contractible type. *)
  Global Instance contr_abses_path_data_iso `{Univalence} (E : AbSES B A)
    : Contr {F : AbSES B A & abses_path_data_iso E F}.
  Proof.
    refine (Build_Contr _ (E; abses_path_data_iso_id E) _).
    intros [[M i p s] [phi [h k]]]; cbn in phi, h, k.
    revert i p s h k.
    refine (abgroup_iso_ind (fun M phi => forall i p s h k, _ = (Build_AbSES M i p; (phi; (h, k))))
      _ phi).
    intros i p s h k; cbn in h, k.
    revert h s k; refine (equiv_ind (@apD10 _ _ (abses_inclusion E) i) _ _); intros [] s k.
    revert k s; refine (equiv_ind (@apD10 _ _ (abses_projection E) p) _ _); intros [] s.
    destruct E as [M' i' p' s']; cbn.
    destruct (path_ishprop s' s).
    reflexivity.
  Defined. (* data: a center and contraction, computed with *)

  (** Paths between sequences are isomorphisms of their middles
      commuting with both maps. *)
  Definition equiv_path_abses_iso `{Univalence} {E F : AbSES B A}
    : abses_path_data_iso E F <~> E = F
    := equiv_path_from_contr E (abses_path_data_iso E) (abses_path_data_iso_id E) _ F.

  Definition path_abses_iso `{Univalence} {E F : AbSES B A} (phi : AbGroupIso E F)
    (h : forall a, phi (abses_inclusion E a) = abses_inclusion F a)
    (k : forall e, abses_projection E e = abses_projection F (phi e))
    : E = F
    := equiv_path_abses_iso (phi; (h, k)).

  Global Instance ishset_abses_path_data_iso `{Funext} (E F : AbSES B A)
    : IsHSet (abses_path_data_iso E F).
  Proof.
    unfold abses_path_data_iso; exact _.
  Qed.

  (** Short exact sequences form a 1-type. *)
  Global Instance istrunc_abses `{Univalence} : IsTrunc 1 (AbSES B A).
  Proof.
    apply istrunc_S; intros E F.
    exact (istrunc_equiv_istrunc _ equiv_path_abses_iso).
  Qed.

End PathIso.

(** * 2. Paths as path data *)

Section PathData.

  Context {B A : AbGroup}.

  (** A homomorphism of the middles commuting with both maps. *)
  Definition abses_path_data (E F : AbSES B A) : Type
    := {phi : E -> F & IsGroupHom (abgroup_op E) (abgroup_op F) phi
        * (forall a, phi (abses_inclusion E a) = abses_inclusion F a)
        * (forall e, abses_projection E e = abses_projection F (phi e))}.

  (** By the short five lemma, path data is an isomorphism. *)
  Definition abses_path_data_to_iso {E F : AbSES B A}
    : abses_path_data E F -> abses_path_data_iso E F
    := fun '(phi; (hom, h, k)) =>
         ((Build_Equiv _ _ phi (short_five_lemma_abses phi h k); hom); (h, k)).

  Definition equiv_path_abses_data `{Funext} (E F : AbSES B A)
    : abses_path_data E F <~> abses_path_data_iso E F.
  Proof.
    snapply equiv_adjointify.
    - exact abses_path_data_to_iso.
    - exact (fun '((phi; hom); (h, k)) => (equiv_fun phi; (hom, h, k))).
    - intros [[phi hom] [h k]].
      apply path_sigma_hprop; cbn.
      apply path_abgroup_iso; reflexivity.
    - intros [phi [[hom h] k]]; reflexivity.
  Defined. (* data: an equivalence, computed with *)

  (** Paths between sequences are path data. *)
  Definition equiv_path_abses `{Univalence} {E F : AbSES B A}
    : abses_path_data E F <~> E = F
    := equiv_path_abses_iso oE equiv_path_abses_data E F.

  Definition path_abses `{Univalence} {E F : AbSES B A} (phi : E -> F)
    `{!IsGroupHom (abgroup_op E) (abgroup_op F) phi}
    (h : forall a, phi (abses_inclusion E a) = abses_inclusion F a)
    (k : forall e, abses_projection E e = abses_projection F (phi e))
    : E = F
    := equiv_path_abses (phi; (_, h, k)).

End PathData.

(** The path read back from the identity is the identity. *)
Example equiv_path_abses_iso_inv_idpath `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : equiv_path_abses_iso^-1 (idpath E) = abses_path_data_iso_id E
  := idpath.
