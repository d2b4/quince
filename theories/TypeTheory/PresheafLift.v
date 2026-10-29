(** Morphisms of elements in the comprehension of the presheaf model.
    A morphism [f : (I, γ) -> (J, γ')] of elements of [Γ] and an
    element [x] of [A (I, γ)] give a morphism
    [(I, (γ, x)) -> (J, (γ', A f x))] of elements of [Γ.A]; the action
    of a presheaf of codes on [Γ.A] along it, moved along a path of its
    ends, is its action along any morphism with the same underlying
    arrow. The weakening [s⁺ : Δ.A[s] -> Γ.A] of a natural
    transformation is [(δ, x) ↦ (s δ, x)], and the instantiation
    [⟨id, a⟩] is [γ ↦ (γ, a γ)], both up to a path from the
    transports in their general definitions.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.1 (page 45): the
    comprehension [Γ.σ] and its projection and variable.

    Contents:
    1. Lifting morphisms of elements
    2. Weakening and instantiation

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, PresheafTypes, PresheafTerms,
    PresheafCwF; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms PresheafCwF.

Section PresheafLift.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation Psh := (Functor (opposite K) hset_precategory).
  Local Notation M := (psh_cwf U El K).

  (** * 1. Lifting morphisms of elements *)

  (** [(I, (γ, x))], an element of [Γ.A]. *)
  Definition psh_ext_el {Γ : Psh} (A : CodePsh U El (elements Γ)) (a : elements Γ)
    (x : El (cpsh_ob A a)) : elements (psh_ext U El K Γ A)
    := (a.1; (a.2; x)).

  Example psh_ext_el_first {Γ : Psh} (A : CodePsh U El (elements Γ)) (a : elements Γ)
    (x : El (cpsh_ob A a)) : (psh_ext_el A a x).2.1 = a.2 := idpath.

  (** [(f, x) : (I, (γ, x)) -> (J, (γ', A f x))]. *)
  Definition psh_lift {Γ : Psh} (A : CodePsh U El (elements Γ)) {a b : elements Γ}
    (f : hom a b) (x : El (cpsh_ob A a))
    : hom (psh_ext_el A a x) (psh_ext_el A b (cpsh_mor A f x))
    := (f.1; path_sigma' _ f.2 (cpsh_mor_along U El K A f.1 a.2 f.2 x)).

  Example psh_lift_arrow {Γ : Psh} (A : CodePsh U El (elements Γ)) {a b : elements Γ}
    (f : hom a b) (x : El (cpsh_ob A a)) : (psh_lift A f x).1 = f.1 := idpath.

  (** The action of [B] along morphisms with the same arrow, moved along paths of the
      second components of both ends. *)
  Lemma cpsh_mor_ext_transport {Γ : Psh} {A : CodePsh U El (elements Γ)}
    (B : CodePsh U El (elements (psh_ext U El K Γ A))) {a b : elements Γ}
    {x z : El (cpsh_ob A a)} {x' z' : El (cpsh_ob A b)}
    (m : hom (psh_ext_el A a x) (psh_ext_el A b x'))
    (m' : hom (psh_ext_el A a z) (psh_ext_el A b z')) (e : m.1 = m'.1)
    (p : x = z) (p' : x' = z') (y : El (cpsh_ob B (psh_ext_el A a x)))
    : transport (fun w => El (cpsh_ob B (psh_ext_el A b w))) p' (cpsh_mor B m y)
      = cpsh_mor B m' (transport (fun w => El (cpsh_ob B (psh_ext_el A a w))) p y).
  Proof.
    destruct p, p'. apply (ap (fun g => cpsh_mor B g y)). apply path_elem_mor. exact e.
  Qed.

  (** * 2. Weakening and instantiation *)

  (** [s⁺], computing. *)
  Definition psh_wk {Γ Δ : Psh} (s : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    : NatTrans (psh_ext U El K Δ (psh_ty_mor U El K s A)) (psh_ext U El K Γ A).
  Proof.
    snapply (Build_NatTrans _ _ (psh_ext U El K Δ (psh_ty_mor U El K s A)) (psh_ext U El K Γ A)
               (fun I (z : psh_ext_ob U El K Δ (psh_ty_mor U El K s A) I) =>
                  ((s I z.1; z.2) : psh_ext_ob U El K Γ A I))).
    intros I J u. apply path_forall; intros [δ x]. symmetry.
    snapply path_sigma; [exact (ap10 (nt_natural s u) δ)^ |].
    refine (cpsh_mor_along U El K A u (s I δ) _ x @ _).
    apply (ap (fun g => cpsh_mor A g x)). apply path_elem_mor. reflexivity.
  Defined. (* data: the weakening substitutes by it *)

  Example psh_wk_component {Γ Δ : Psh} (s : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (I : K) (δ : Δ I) (x : El (cpsh_ob A (I; s I δ)))
    : psh_wk s A I (δ; x) = (s I δ; x) := idpath.

  Lemma psh_weaken_eq {Γ Δ : PSh} (s : hom Δ Γ) (A : cwf_ty M Γ)
    : cwf_weaken M s A = psh_wk s A.
  Proof.
    apply path_nattrans. intro I. apply path_forall; intros [δ x]. cbn.
    match goal with
    | |- (_; (transport _ ?p ?N).1 ?b) = _ =>
        exact (ap (fun v => (s I δ; v)) (pshtm_transport_value U El K idmap p N b idpath))
    end.
  Qed.

  (** The value of [⟨id, a⟩] at [γ], the second component of [(γ, a γ)]. *)
  Definition psh_inst_val {Γ : PSh} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A)) (e : elements Γ)
    : El (cpsh_ob A e)
    := (cwf_inst M a e.1 e.2).2.

  Lemma psh_inst_val_eq {Γ : PSh} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A)) (e : elements Γ)
    : psh_inst_val a e = a.1 e.
  Proof.
    unfold psh_inst_val, cwf_inst. cbn.
    match goal with
    | |- (transport _ ?p ?N).1 ?b = _ => exact (pshtm_transport_value U El K idmap p N b idpath)
    end.
  Qed.

  Example psh_inst_first {Γ : PSh} {A : cwf_ty M Γ} (a : cwf_tm M (Γ; A)) (e : elements Γ)
    : (cwf_inst M a e.1 e.2).1 = e.2 := idpath.

End PresheafLift.
