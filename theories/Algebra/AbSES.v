(** Short exact sequences of abelian groups. A short exact sequence
    [A -> E -> B] is a homomorphism [i : A -> E] that is an embedding
    and a homomorphism [p : E -> B] that is a surjection, exact at [E]
    ([GroupExact.IsGroupExact]: [p] sends [i a] to zero, and what [p]
    sends to zero is merely some [i a]). The type [AbSES B A] of them
    is pointed by the split sequence [A -> A * B -> B]. The short five
    lemma: a homomorphism between the middle groups of two sequences
    that commutes with both maps is an equivalence.

    The class [IsAbSES i p] gathers the five properties of the two maps
    and is a proposition, so [AbSES]'s paths are those of its three
    data fields ([AbSESPath]).

    Re-proved from Coq-HoTT Algebra.AbSES.Core ([AbSES'],
    [ispointed_abses], [iscomplex_abses], [short_five_lemma]) onto the
    record [AbGroup] of [Hierarchy.AlgebraStructures]. Differences:
    the five properties are one class field, where Coq-HoTT has five
    fields; exactness is [IsGroupExact], where Coq-HoTT's is
    [IsExact (Tr (-1))] of pointed maps; and the split sequence is a
    definition, [abses_split], beside its [IsPointed] instance; and the
    short five lemma is [short_five_lemma_abses], as
    [Categories.FiveLemma] names the lemma for abelian categories.

    Contents:
    1. Short exact sequences
    2. The split sequence
    3. The short five lemma

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.Core (`AbSES'` to
    `ispointed_abses`, `short_five_lemma`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 753 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom KernelImage GroupExact Biproduct.

(** * 1. Short exact sequences *)

(** [i] then [p] is short exact. *)
Class IsAbSES {A E B : AbGroup} (i : A -> E) (p : E -> B) := {
  isgrouphom_abses_inclusion :: IsGroupHom (abgroup_op A) (abgroup_op E) i ;
  isgrouphom_abses_projection :: IsGroupHom (abgroup_op E) (abgroup_op B) p ;
  isembedding_abses_inclusion :: IsEmbedding i ;
  issurjection_abses_projection :: IsSurjection p ;
  isexact_abses : IsGroupExact (eC := abgroup_unit B) i p }.

Arguments isexact_abses {A E B} i p {_}.

Global Instance ishprop_isgroupexact `{Funext} {A E B : AbGroup} (i : A -> E) (p : E -> B)
  : IsHProp (IsGroupExact (eC := abgroup_unit B) i p).
Proof.
  refine (istrunc_equiv_istrunc ({_ : IsGroupComplex (eC := abgroup_unit B) i p &
    forall e, kernel (eB := abgroup_unit B) p e -> image i e}) _).
  exact (ltac:(issig) : _ <~> IsGroupExact (eC := abgroup_unit B) i p).
Qed.

Global Instance ishprop_isabses `{Funext} {A E B : AbGroup} (i : A -> E) (p : E -> B)
  : IsHProp (IsAbSES i p).
Proof.
  refine (istrunc_equiv_istrunc ({_ : IsGroupHom (abgroup_op A) (abgroup_op E) i &
    {_ : IsGroupHom (abgroup_op E) (abgroup_op B) p & {_ : IsEmbedding i &
    {_ : IsSurjection p & IsGroupExact (eC := abgroup_unit B) i p}}}}) _).
  exact (ltac:(issig) : _ <~> IsAbSES i p).
Qed.

(** A short exact sequence [A -> E -> B], named for its ends as
    Coq-HoTT names it: [AbSES B A]. *)
Record AbSES (B A : AbGroup) := {
  abses_middle : AbGroup ;
  abses_inclusion : A -> abses_middle ;
  abses_projection : abses_middle -> B ;
  abses_isabses :: IsAbSES abses_inclusion abses_projection }.

Coercion abses_middle : AbSES >-> AbGroup.

Arguments Build_AbSES {B A} abses_middle abses_inclusion abses_projection {abses_isabses}.
Arguments abses_middle {B A} _.
Arguments abses_inclusion {B A} _ _.
Arguments abses_projection {B A} _ _.
Arguments abses_isabses {B A} _.

(** The projection sends the inclusion to zero. *)
Definition iscomplex_abses {B A : AbGroup} (E : AbSES B A) (a : A)
  : abses_projection E (abses_inclusion E a) = abgroup_unit B
  := exact_complex _ _ (isexact_abses _ _) a.

(** * 2. The split sequence *)

Section Split.

  Context (B A : AbGroup).

  Local Notation biprod := (ab_biprod (opA := abgroup_op A) (eA := abgroup_unit A)
    (invA := abgroup_inv A) (opB := abgroup_op B) (eB := abgroup_unit B)
    (invB := abgroup_inv B)).

  Global Instance isabses_split
    : IsAbSES (E := biprod) (biprod_inl (eB := abgroup_unit B)) snd.
  Proof.
    snapply Build_IsAbSES.
    - exact _.
    - exact _.
    - apply isembedding_isinj_hset; intros a a' q. exact (ap fst q).
    - apply BuildIsSurjection; intro b. exact (tr ((abgroup_unit A, b); idpath)).
    - snapply Build_IsGroupExact.
      + intro a; reflexivity.
      + intros [a b] q. exact (tr (a; path_prod' idpath q^)).
  Defined. (* data: the split sequence's class fields, read by abses_split *)

  (** [A -> A * B -> B]. *)
  Definition abses_split : AbSES B A := Build_AbSES biprod biprod_inl snd.

  Global Instance ispointed_abses : IsPointed (AbSES B A) := abses_split.

End Split.

Example abses_split_inclusion (B A : AbGroup) (a : A)
  : abses_inclusion (abses_split B A) a = (a, abgroup_unit B)
  := idpath.

(** * 3. The short five lemma *)

(** A homomorphism between the middles of two sequences, commuting
    with both maps, is an equivalence. *)
Lemma short_five_lemma_abses {B A : AbGroup} {E F : AbSES B A} (phi : E -> F)
  `{!IsGroupHom (abgroup_op E) (abgroup_op F) phi}
  (p0 : forall a, phi (abses_inclusion E a) = abses_inclusion F a)
  (p1 : forall e, abses_projection E e = abses_projection F (phi e))
  : IsEquiv phi.
Proof.
  apply isequiv_surj_emb.
  - apply BuildIsSurjection; intro f.
    (** Lift [f] along [E]'s projection to [e0], merely. *)
    pose proof (center (Tr (-1) (hfiber (abses_projection E) (abses_projection F f))))
      as e0.
    strip_truncations; destruct e0 as [e0 q].
    (** [f - phi e0] goes to zero in [B], so it is merely some [a]. *)
    assert (k : kernel (eB := abgroup_unit B) (abses_projection F)
                  (abgroup_op F f (abgroup_inv F (phi e0)))).
    { unfold kernel.
      refine (grouphom_op _ _ _ @ ap (abgroup_op B _) (grouphom_inv _ _) @ _).
      refine (ap (fun x => abgroup_op B _ (abgroup_inv B x)) ((p1 e0)^ @ q) @ _).
      exact (group_inv_r _). }
    pose proof (exact_kernel_image _ _ (isexact_abses _ _) _ k) as a.
    strip_truncations; destruct a as [a r].
    (** The preimage is [i a + e0]. *)
    refine (tr (abgroup_op E (abses_inclusion E a) e0; _)).
    refine (grouphom_op _ _ _ @ ap (fun x => abgroup_op F x (phi e0)) (p0 a @ r) @ _).
    exact (group_inv_op_cancel_r _ _).
  - apply isembedding_isinj_hset.
    refine (fst (injective_kernel_trivial (opA := abgroup_op E) (eA := abgroup_unit E)
      (invA := abgroup_inv E) (opB := abgroup_op F) (eB := abgroup_unit F)
      (invB := abgroup_inv F) phi) _).
    intros e k.
    (** [e] goes to zero in [B], so it is merely some [i a]. *)
    assert (k' : kernel (eB := abgroup_unit B) (abses_projection E) e).
    { exact (p1 e @ ap (abses_projection F) k @ grouphom_unit _). }
    pose proof (exact_kernel_image _ _ (isexact_abses _ _) _ k') as a.
    strip_truncations; destruct a as [a r].
    (** And [a] is zero, as [F]'s inclusion is an embedding. *)
    assert (s : a = abgroup_unit A).
    { apply (isinj_embedding (abses_inclusion F) _).
      exact ((p0 a)^ @ ap phi r @ k @ (grouphom_unit _)^). }
    exact (r^ @ ap (abses_inclusion E) s @ grouphom_unit _).
Defined. (* data: an equivalence, computed with *)
