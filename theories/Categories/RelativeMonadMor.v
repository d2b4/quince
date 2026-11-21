(** Morphisms of relative monads. A morphism [α : T -> T'] of relative
    monads on [J] is a family [α_c : T c -> T' c] preserving the units,
    [η_c · α_c = η'_c], and the Kleisli extensions,
    [α_c · (k · α_d)*' = k* · α_d]. Morphisms are natural between the
    functors of the relative monads, and with the identities and
    composites they form a precategory.

    Translated from UniMath CategoryTheory.Monads.RelativeMonads
    ([RelMonadMor_axioms], [RelMonadMor], [is_nat_trans_RelMonadMor],
    [RelMonad_identity], [RelMonad_composition],
    [precategory_RelMonad]; Benedikt Ahrens, Ralph Matthes) into the
    Coq-HoTT foundation; morphisms a sigma with the two laws, as in
    [FunctorAlgebra]. The notion is Ahrens, "Modules over relative
    monads for syntax and semantics", arXiv 1107.5252v3, Definition 6
    (pages 7-8) and the category [RMon(F)] of the paragraph after it
    (page 8); its Definition 7 is the category of ordinary monads.

    Contents:
    1. Morphisms of relative monads
    2. Naturality
    3. The precategory of relative monads

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Monads.RelativeMonads
    (RelMonadMor, is_nat_trans_RelMonadMor, RelMonad_identity,
    RelMonad_composition, the precategory); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 1178 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation RelativeMonad.

(** * 1. Morphisms of relative monads *)

Section Mor.

  Context {C D : PreCategory} {J : Functor C D}.

  Definition IsRelMonadMor (T T' : RelMonad J) (α : forall c : C, hom (T c) (T' c)) : Type
    := (forall c : C, cat_comp (r_eta T c) (α c) = r_eta T' c)
       * (forall (c d : C) (k : hom (J c) (T d)),
            cat_comp (α c) (r_bind T' (cat_comp k (α d))) = cat_comp (r_bind T k) (α d)).

  Definition RelMonadMor (T T' : RelMonad J) : Type
    := {α : forall c : C, hom (T c) (T' c) & IsRelMonadMor T T' α}.

  Definition path_relmonadmor `{Funext} {T T' : RelMonad J} (α β : RelMonadMor T T')
    (e : forall c, α.1 c = β.1 c) : α = β
    := path_sigma_hprop α β (path_forall _ _ e).

  Definition relmonadmor_eta {T T' : RelMonad J} (α : RelMonadMor T T') (c : C)
    : cat_comp (r_eta T c) (α.1 c) = r_eta T' c
    := fst α.2 c.

  Definition relmonadmor_bind {T T' : RelMonad J} (α : RelMonadMor T T') {c d : C}
    (k : hom (J c) (T d))
    : cat_comp (α.1 c) (r_bind T' (cat_comp k (α.1 d))) = cat_comp (r_bind T k) (α.1 d)
    := snd α.2 c d k.

  (** * 2. Naturality *)

  Definition relmonadmor_nattrans {T T' : RelMonad J} (α : RelMonadMor T T')
    : NatTrans (relmonad_functor T) (relmonad_functor T').
  Proof.
    srefine (Build_NatTrans C D (relmonad_functor T) (relmonad_functor T') α.1 _).
    intros a b f. change (cat_comp (r_lift T f) (α.1 b) = cat_comp (α.1 a) (r_lift T' f)).
    unfold r_lift. refine ((relmonadmor_bind α _)^ @ _).
    refine (ap (fun w => cat_comp _ (r_bind T' w)) (assoc' _ _ _) @ _).
    exact (ap (fun w => cat_comp _ (r_bind T' (cat_comp _ w))) (relmonadmor_eta α b)).
  Defined. (* data: a natural transformation, its components the morphism's *)

  Example relmonadmor_nattrans_component {T T' : RelMonad J} (α : RelMonadMor T T') (c : C)
    : relmonadmor_nattrans α c = α.1 c := idpath.

  (** * 3. The precategory of relative monads *)

  Definition relmonadmor_id (T : RelMonad J) : RelMonadMor T T.
  Proof.
    refine (fun c => cat_id (T c); (fun c => id_right _, _)).
    intros c d k. exact (id_left _ @ ap (r_bind T) (id_right k) @ (id_right _)^).
  Defined. (* data: the identity morphism of the precategory *)

  Example relmonadmor_id_component (T : RelMonad J) (c : C)
    : (relmonadmor_id T).1 c = cat_id (T c) := idpath.

  Definition relmonadmor_comp {T T' T'' : RelMonad J} (α : RelMonadMor T T')
    (β : RelMonadMor T' T'') : RelMonadMor T T''.
  Proof.
    refine (fun c => cat_comp (α.1 c) (β.1 c); (_, _)).
    - intro c. exact (assoc _ _ _ @ ap (fun w => cat_comp w _) (relmonadmor_eta α c)
                        @ relmonadmor_eta β c).
    - intros c d k.
      refine (assoc' _ _ _ @ ap (cat_comp _) (ap (fun w => cat_comp _ (r_bind T'' w)) (assoc _ _ _)) @ _).
      refine (ap (cat_comp _) (relmonadmor_bind β _) @ assoc _ _ _ @ _).
      exact (ap (fun w => cat_comp w _) (relmonadmor_bind α k) @ assoc' _ _ _).
  Defined. (* data: the composition of the precategory *)

  Example relmonadmor_comp_component {T T' T'' : RelMonad J} (α : RelMonadMor T T')
    (β : RelMonadMor T' T'') (c : C)
    : (relmonadmor_comp α β).1 c = cat_comp (α.1 c) (β.1 c) := idpath.

  Section Precategory.

    Context `{Funext}.

    #[local] Instance hom_relmonad : Hom (RelMonad J) := RelMonadMor.
    #[local] Instance catid_relmonad : CatId (RelMonad J) := relmonadmor_id.
    #[local] Instance catcomp_relmonad : CatComp (RelMonad J) := @relmonadmor_comp.

    #[local] Instance isprecategory_relmonad : IsPreCategory (RelMonad J).
    Proof.
      snapply Build_IsPreCategory.
      - intros T T'. unfold hom, hom_relmonad, RelMonadMor, IsRelMonadMor. exact _.
      - intros T T' α. apply path_relmonadmor. intro c. exact (id_left _).
      - intros T T' α. apply path_relmonadmor. intro c. exact (id_right _).
      - intros T1 T2 T3 T4 α β γ. apply path_relmonadmor. intro c. exact (assoc _ _ _).
    Qed.

    Definition relmonad_precategory : PreCategory := Build_PreCategory (RelMonad J) _ _ _ _.

    Example relmonad_precategory_comp {T T' T'' : RelMonad J} (α : RelMonadMor T T')
      (β : RelMonadMor T' T'') (c : C)
      : (@cat_comp relmonad_precategory _ _ T T' T'' α β).1 c = cat_comp (α.1 c) (β.1 c)
      := idpath.

  End Precategory.

End Mor.
