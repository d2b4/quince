(** The transpose of a sequence trivialised along an embedding. Let
    [F : AbSES E A] be [A -> F -> E], [i : B -> E] an embedding and a
    homomorphism, and let the pullback of [F] along [i] split, by path
    data [p] to [A -> A × B -> B]. Then [b ↦ (0, b)], carried back by
    [p] and projected to [F], is a homomorphism [B -> F] over [i], and
    an embedding; its cokernel [F / B] is the end of the transpose
    sequence [B -> F -> F / B].

    Re-proved from Coq-HoTT Algebra.AbSES.PullbackFiberSequence
    ([abses_pullback_inclusion_transpose_map] to
    [abses_pullback_inclusion_transpose_beta]). Differences: the map
    [B -> F] is an embedding because its projection to [E] is the
    embedding [i], where Coq-HoTT composes embeddings through the
    pullback, so Coq-HoTT's [abses_pullback_inclusion_lemma] is not
    needed; the cokernel is [AbSESKernel.ab_cokernel], where Coq-HoTT
    uses [ab_cokernel_embedding]. [AbSESPullbackPreimage] takes all
    of it at a sequence's inclusion.

    Contents:
    1. The map [B -> F]
    2. It is an embedding, and its cokernel

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.AbSES.PullbackFiberSequence
    (`abses_pullback_inclusion_transpose_map` to
    `abses_pullback_inclusion_transpose_beta`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 402 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Universes.HSet.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Categories Require Import WildCore.
From Quince.Algebra Require Import GroupHom Biproduct GroupPullback AbGroupPath AbSES AbSESWild
  AbSESKernel AbSESPullback.

Local Open Scope wild_scope.

Section Transpose.

  Context {A B E : AbGroup} (i : B -> E) `{!IsGroupHom (abgroup_op B) (abgroup_op E) i}
    (F : AbSES E A) (p : abses_pullback i F $-> abses_split B A).

  (** * 1. The map [B -> F] *)

  (** [b ↦ pr1 (p⁻¹ (0, b))]. *)
  Definition abses_pullback_inclusion_transpose_map : B -> F
    := grp_pullback_pr1 _ _ o (p^$).1 o biprod_inr (eA := abgroup_unit A).

  Local Notation t := abses_pullback_inclusion_transpose_map.

  Example abses_pullback_inclusion_transpose_map_apply (b : B)
    : t b = grp_pullback_pr1 _ _ ((p^$).1 (abgroup_unit A, b))
    := idpath.

  Global Instance isgrouphom_abses_pullback_inclusion_transpose_map
    : IsGroupHom (abgroup_op B) (abgroup_op F) t.
  Proof. unfold abses_pullback_inclusion_transpose_map; rapply isgrouphom_compose. Defined. (* data: a homomorphism, read by its cokernel *)

  (** Over [i]. *)
  Lemma abses_pullback_inclusion_transpose_beta (b : B)
    : abses_projection F (t b) = i b.
  Proof.
    refine (grp_pullback_commsq _ _ _ @ ap i _).
    exact (snd (p^$).2 _)^.
  Qed.

  (** * 2. It is an embedding, and its cokernel *)

  Global Instance isembedding_abses_pullback_inclusion_transpose_map `{!IsEmbedding i}
    : IsEmbedding t.
  Proof.
    apply isembedding_isinj_hset; intros b b' q.
    apply (isinj_embedding i _).
    exact ((abses_pullback_inclusion_transpose_beta b)^ @ ap _ q
           @ abses_pullback_inclusion_transpose_beta b').
  Qed.

  (** [F / B]. *)
  Definition abses_pullback_inclusion_transpose_endpoint' : AbGroup := ab_cokernel t.

  Example abses_pullback_inclusion_transpose_endpoint'_carrier
    : abses_pullback_inclusion_transpose_endpoint' = ab_cokernel t
    := idpath.

End Transpose.
