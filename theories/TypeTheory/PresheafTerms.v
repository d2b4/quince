(** Terms of the presheaf model of dependent type theory. A term of a
    type [A] in a presheaf [Γ] on [K] is a section of [A]: an element
    [M (I, ρ)] of [El (A (I, ρ))] for each element [(I, ρ)] of [Γ], such
    that the action of [A] along each morphism of elements sends
    [M (I, ρ)] to the value at its target. Terms form a set, and a
    natural transformation [σ : Δ -> Γ] substitutes by precomposing
    with its functor of elements, which makes the terms a functor on the
    category of elements of the presheaf of types.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.1 (page 45): an
    element of [Tm(Γ, σ)] assigns [M_I(γ) ∈ σ_I(γ)] compatibly with the
    action of [K], and [M{f}] is given by composition.

    Contents:
    1. Sections
    2. The functor of terms

    Layer: TypeTheory.
    Dependencies: PresheafTypes; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import PresheafTypes.

Section Terms.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation Ty := (psh_ty U El K).

  (** * 1. Sections *)

  Definition PshTm (Γ : Functor (opposite K) hset_precategory) (A : CodePsh U El (elements Γ))
    : Type
    := {M : forall a : elements Γ, El (cpsh_ob A a)
        & forall (a b : elements Γ) (f : hom a b), cpsh_mor A f (M a) = M b}.

  Definition psh_tm_ob (a : elements Ty) : HSet := Build_HSet (PshTm a.1 a.2).

  (** [M{σ}], a section of [A{σ}]. *)
  Definition pshtm_pre {Γ Δ : Functor (opposite K) hset_precategory} (σ : NatTrans Δ Γ)
    {A : CodePsh U El (elements Γ)} (M : PshTm Γ A) : PshTm Δ (psh_ty_mor U El K σ A)
    := (fun a => M.1 (elements_on_nattrans σ a);
        fun a b f => M.2 _ _ (fmor (elements_on_nattrans σ) f)).

  Example pshtm_pre_value {Γ Δ : Functor (opposite K) hset_precategory} (σ : NatTrans Δ Γ)
    {A : CodePsh U El (elements Γ)} (M : PshTm Γ A) (I : K) (ρ : Δ I)
    : (pshtm_pre σ M).1 (I; ρ) = M.1 (I; σ I ρ) := idpath.

  (** Transporting a section along a path of types keeps its values, up to the codes. *)
  Lemma pshtm_transport_value {Δ : Functor (opposite K) hset_precategory} {X : Type}
    (F : X -> CodePsh U El (elements Δ)) {x y : X} (e : x = y) (N : PshTm Δ (F x))
    (a : elements Δ) (l : cpsh_ob (F x) a = cpsh_ob (F y) a)
    : (transport (fun x' => PshTm Δ (F x')) e N).1 a = transport El l (N.1 a).
  Proof. destruct e. destruct (path_ishprop idpath l). reflexivity. Qed.

  Lemma path_pshtm {Δ : Functor (opposite K) hset_precategory} {B : CodePsh U El (elements Δ)}
    (N N' : PshTm Δ B) (e : forall a, N.1 a = N'.1 a)
    : N = N'.
  Proof. apply path_sigma_hprop. exact (path_forall _ _ e). Qed.

  (** * 2. The functor of terms *)

  Definition psh_tm_mor {a b : elements Ty} (f : hom a b) : psh_tm_ob a -> psh_tm_ob b
    := fun M => transport (PshTm b.1) f.2 (pshtm_pre f.1 M).

  Definition psh_tm : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory psh_tm_ob (@psh_tm_mor) _ _).
    - intros [Γ A]. apply path_forall; intro M. apply path_pshtm; intro a.
      unfold psh_tm_mor; cbn.
      match goal with
      | |- (transport _ ?p ?N).1 a = _ => exact (pshtm_transport_value idmap p N a idpath)
      end.
    - intros [Γ A] [Δ B] [Θ C] [σ e] [τ e']. cbn in σ, τ, e, e'. destruct e, e'.
      apply path_forall; intro M. apply path_pshtm; intro a.
      unfold psh_tm_mor; cbn.
      match goal with
      | |- (transport _ ?p ?N).1 a = _ => exact (pshtm_transport_value idmap p N a idpath)
      end.
  Defined. (* data: terms are substituted by precomposition *)

  Example psh_tm_subst_value {Γ Δ : PSh} (σ : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (M : PshTm Γ A) (I : K) (ρ : Δ I)
    : (@fmor _ _ psh_tm (Γ; A) (Δ; psh_ty_mor U El K σ A) (σ; idpath) M).1 (I; ρ)
      = M.1 (I; σ I ρ)
    := idpath.

End Terms.
