(** Adámek's theorem: for an initial object [0] and an ω-cocontinuous
    endofunctor [F], a colimit [L] of the initial chain
    [0 → F 0 → F² 0 → ⋯] carries an initial [F]-algebra.

    [F L] is a colimit of the chain mapped by [F], which is the initial
    chain from its second object on; the legs of [L] from [F 0] on form
    a cocone under it, and the arrow out of [F L] to that cocone is the
    structure map [α : F L → L], with [F ιₙ · α = ιₙ₊₁]. For an algebra
    [a : F A → A], the maps [aₙ : Fⁿ 0 → A], the one out of [0] and then
    [F aₙ · a], form a cocone, and the arrow [L → A] out of the colimit
    is an algebra morphism: both sides agree on every leg [F ιₙ] of [F L].
    Any algebra morphism [g : L → A] satisfies [ιₙ · g = aₙ] by
    induction on [n], so it is that arrow.

    Upstream obtains [α] as the inverse of an isomorphism between two
    colimits of the mapped chain and proves the algebra law through it;
    here [α] is the colimit arrow itself and neither the law nor
    uniqueness needs its inverse. That [α] is an isomorphism is then
    Lambek's lemma.

    Translated from UniMath CategoryTheory.Chains.Adamek
    ([colimAlgIsInitial]); Anders Mörtberg and Benedikt Ahrens; into the
    Coq-HoTT foundation; Adámek, "Free algebras and automata realizations
    in the language of categories", Comment. Math. Univ. Carolinae 15
    (1974), as cited there.

    Contents:
    1. The structure map
    2. The cocone over an algebra
    3. Adámek's theorem

    Layer: Categories.
    Dependencies: Category, Iso, Functor, Terminal, Diagram, Chain,
    FunctorAlgebra; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Functor Terminal Diagram Chain FunctorAlgebra.

Section Adamek.

  Context {C : PreCategory} {z : C} (hz : IsInitial z) {F : Functor C C}
    (hF : IsOmegaCocontinuous F) {L : C} {K : Cocone (init_chain hz F) L}
    (hK : IsColimCocone K).

  (** * 1. The structure map *)

  Local Notation ι := (cocone_mor K).

  (** The legs of [L] from [F 0] on, under the mapped chain. *)
  Definition shift_cocone : Cocone (map_diagram F (init_chain hz F)) L.
  Proof.
    snapply (Build_Cocone nat_graph C (map_diagram F (init_chain hz F)) L
               (fun n : nat => ι (S n))).
    intros m n e. destruct e. exact (cocone_comm K (idpath (S (S m)))).
  Defined. (* data: its legs are computed with *)

  Example shift_cocone_mor (n : nat) : cocone_mor shift_cocone n = ι (S n) := idpath.

  Definition adamek_map : hom (F L) L := colim_arrow (hF _ L K hK) shift_cocone.

  Lemma adamek_map_comm (n : nat) : cat_comp (fmor F (ι n)) adamek_map = ι (S n).
  Proof. exact (colim_arrow_comm (hF _ L K hK) shift_cocone n). Qed.

  Definition adamek_algebra : FunctorAlg F := Build_FunctorAlg F L adamek_map.

  Example adamek_algebra_carrier : alg_carrier adamek_algebra = L := idpath.

  (** * 2. The cocone over an algebra *)

  Section Cocone.

    Context (Y : FunctorAlg F).

    (** [aₙ : Fⁿ 0 → A]. *)
    Fixpoint alg_cocone_mor (n : nat) : hom (iter_obj (z := z) F n) (alg_carrier Y)
      := match n with
         | O => @center _ (hz (alg_carrier Y))
         | S n => cat_comp (fmor F (alg_cocone_mor n)) (alg_map Y)
         end.

    Example alg_cocone_mor_succ (n : nat)
      : alg_cocone_mor (S n) = cat_comp (fmor F (alg_cocone_mor n)) (alg_map Y)
      := idpath.

    Lemma alg_cocone_comm (n : nat)
      : cat_comp (init_chain_mor hz F n) (alg_cocone_mor (S n)) = alg_cocone_mor n.
    Proof.
      induction n as [|n IH].
      - exact (@path_contr _ (hz _) _ _).
      - cbn. refine (assoc _ _ _ @ _).
        exact (ap (fun w => cat_comp w _) ((fmor_comp F _ _)^ @ ap (fmor F) IH)).
    Qed.

    Definition alg_cocone : Cocone (init_chain hz F) (alg_carrier Y)
      := build_chain_cocone alg_cocone_mor alg_cocone_comm.

    Definition adamek_mor_map : hom L (alg_carrier Y) := colim_arrow hK alg_cocone.

    Lemma adamek_mor_comm (n : nat) : cat_comp (ι n) adamek_mor_map = alg_cocone_mor n.
    Proof. exact (colim_arrow_comm hK alg_cocone n). Qed.

    (** Both sides agree on each leg [F ιₙ] of [F L]. *)
    Lemma isalgebramor_adamek : IsAlgebraMor F adamek_algebra Y adamek_mor_map.
    Proof.
      apply (colim_unique (hF _ L K hK)). intro n. cbn.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (adamek_map_comm n) @ _).
      refine (adamek_mor_comm (S n) @ _ @ assoc' _ _ _).
      exact (ap (fun w => cat_comp w _) (ap (fmor F) (adamek_mor_comm n)^ @ fmor_comp F _ _)).
    Qed.

    Definition adamek_mor : AlgebraMor F adamek_algebra Y
      := (adamek_mor_map; isalgebramor_adamek).

    (** Any algebra morphism agrees with [aₙ] on the leg [ιₙ]. *)
    Lemma algebramor_leg (g : AlgebraMor F adamek_algebra Y) (n : nat)
      : cat_comp (ι n) g.1 = alg_cocone_mor n.
    Proof.
      induction n as [|n IH].
      - exact (@path_contr _ (hz _) _ _).
      - refine (ap (fun w => cat_comp w _) (adamek_map_comm n)^ @ assoc' _ _ _ @ _).
        refine (ap (cat_comp _) g.2 @ assoc _ _ _ @ _).
        exact (ap (fun w => cat_comp w _) ((fmor_comp F _ _)^ @ ap (fmor F) IH)).
    Qed.

  End Cocone.

  (** * 3. Adámek's theorem *)

  Theorem adamek : IsInitial (C := functoralg_precategory F) adamek_algebra.
  Proof.
    intro Y. snapply (Build_Contr _ (adamek_mor Y)).
    intro g. apply path_algebramor. apply (colim_unique hK). intro n.
    exact (adamek_mor_comm Y n @ (algebramor_leg Y g n)^).
  Defined. (* computes: the Example adamek_center reduces through it *)

  Example adamek_center (Y : FunctorAlg F)
    : (@center _ (adamek Y)).1 = colim_arrow hK (alg_cocone Y)
    := idpath.

  (** By Lambek's lemma, [α : F L → L] is an isomorphism. *)
  Corollary adamek_map_isiso : IsIso adamek_map.
  Proof. exact (lambek F adamek). Defined. (* data: the inverse morphism *)

End Adamek.
