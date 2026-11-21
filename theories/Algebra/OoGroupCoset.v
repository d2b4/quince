(** Cosets of a sub-∞-group. A homomorphism of ∞-groups that is an
    embedding on elements presents a subgroup [H] of [G]. Two elements
    of [G] lie in the same coset when [g1 g2⁻¹] comes from [H]; this is
    a proposition, because the homomorphism is an embedding, and an
    equivalence relation, because the homomorphism preserves the unit,
    inverses and products. Every coset is equivalent to [H] itself, and
    the cosets are the quotient by this relation.

    Re-proved from Coq-HoTT Algebra.ooGroup, section [Subgroups]
    ([in_coset], [ishprop_in_coset], [reflexive_coset],
    [symmetric_coset], [transitive_coset], [equiv_coset_subgroup],
    [cosets]; the module names no author), renamed with [oo] apart from
    the cosets of 1-groups in NormalSubgroup and LeftCoset.

    Contents:
    1. The coset relation
    2. Each coset is the subgroup

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.ooGroup (section `Subgroups`);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 296 upstream lines;
    adapted.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Algebra Require Import OoGroup.

Section Cosets.

  Context {G H : ooGroup} (incl : ooGroupHom H G) `{IsEmbedding incl}.

  (** * 1. The coset relation *)

  Definition in_oocoset : G -> G -> Type := fun g1 g2 => hfiber incl (g1 @ g2^).

  Global Instance ishprop_in_oocoset : is_mere_relation G in_oocoset.
  Proof. exact _. Qed.

  Global Instance reflexive_oocoset : Reflexive in_oocoset.
  Proof. intro g. exact (1; grouphom_1 incl @ (concat_pV g)^). Defined. (* data: a witness, whose element is computed with *)

  Global Instance symmetric_oocoset : Symmetric in_oocoset.
  Proof.
    intros g1 g2 [h p]. exists h^.
    exact (grouphom_V incl h @ inverse2 p @ inv_pp _ _ @ whiskerR (inv_V _) _).
  Defined. (* data: a witness, whose element is computed with *)

  Global Instance transitive_oocoset : Transitive in_oocoset.
  Proof.
    intros g1 g2 g3 [h1 p1] [h2 p2]. exists (h1 @ h2).
    exact (grouphom_pp incl h1 h2 @ (p1 @@ p2) @ concat_p_pp _ _ _
             @ whiskerR (concat_pV_p _ _) _).
  Defined. (* data: a witness, whose element is computed with *)

  Example reflexive_oocoset_elt (g : G) : (reflexive_oocoset g).1 = 1 := idpath.

  (** * 2. Each coset is the subgroup *)

  Definition equiv_oocoset_subgroup (g : G) : {g' : G & in_oocoset g g'} <~> H.
  Proof.
    snapply equiv_adjointify.
    - intros [? [h ?]]. exact h.
    - intro h. exists (incl h^ @ g). exists h.
      abstract (rewrite inv_pp, grouphom_V, inv_V, concat_p_Vp; reflexivity).
    - intro h. reflexivity.
    - intros [g' [h p]]. apply path_sigma_hprop; cbn.
      refine ((grouphom_V incl h @@ 1) @ _).
      apply moveR_Vp, moveL_pM. exact p^.
  Defined. (* data: an equivalence, whose map is computed with *)

  Example equiv_oocoset_subgroup_apply (g g' : G) (c : in_oocoset g g')
    : equiv_oocoset_subgroup g (g'; c) = c.1 := idpath.

  Definition oocosets : Type := Quotient in_oocoset.

End Cosets.
