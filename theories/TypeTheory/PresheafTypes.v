(** Types of the presheaf model of dependent type theory. Over a
    universe [(U, El)] of sets, a presheaf of codes on a precategory [D]
    assigns a code [A a] in [U] to each object and a function
    [El (A a) -> El (A b)] to each morphism [a -> b], preserving
    identities and composition. Such presheaves form a set, and they are
    equal when their codes agree and their actions agree along that
    agreement. Precomposing with a functor [D' -> D] gives one on [D'].
    For a precategory [K], the types in a presheaf [Γ] on [K] are the
    presheaves of codes on the category of elements of [Γ]; a natural
    transformation [σ : Δ -> Γ] substitutes by precomposing with its
    functor of elements, which makes the types a presheaf on the
    presheaves on [K].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.1 (page 45): [Ty Γ]
    the presheaves over the category of elements of [Γ], and [σ{f}] the
    composite with the functor of elements of [f]. Relative here to a
    universe of sets, so that the types in a context form a set, as in
    [CwFFamilies].

    Contents:
    1. Presheaves of codes
    2. Paths between presheaves of codes
    3. The presheaf of types

    Layer: TypeTheory.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    FunctorCategory, Presheaf, Elements; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Presheaf Elements.

Section CodePresheaves.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  (** * 1. Presheaves of codes *)

  Record CodePsh (D : PreCategory) := {
    cpsh_ob : D -> U ;
    cpsh_mor : forall (a b : D), hom a b -> El (cpsh_ob a) -> El (cpsh_ob b) ;
    cpsh_id : forall (a : D) (x : El (cpsh_ob a)), cpsh_mor a a (cat_id a) x = x ;
    cpsh_comp : forall (a b c : D) (f : hom a b) (g : hom b c) (x : El (cpsh_ob a)),
      cpsh_mor a c (cat_comp f g) x = cpsh_mor b c g (cpsh_mor a b f x) }.

  Arguments cpsh_ob {D} A a : rename.
  Arguments cpsh_mor {D} A {a b} f x : rename.
  Arguments cpsh_id {D} A a x : rename.
  Arguments cpsh_comp {D} A {a b c} f g x : rename.

  Definition issig_codepsh (D : PreCategory) : _ <~> CodePsh D := ltac:(issig).

  #[export] Instance ishset_codepsh (D : PreCategory) : IsHSet (CodePsh D).
  Proof. exact (istrunc_equiv_istrunc _ (issig_codepsh D)). Qed.

  (** The constant presheaf of a code. *)
  Definition codepsh_const (D : PreCategory) (u : U) : CodePsh D
    := Build_CodePsh D (fun _ => u) (fun _ _ _ => idmap) (fun _ _ => idpath)
         (fun _ _ _ _ _ _ => idpath).

  Example codepsh_const_mor (D : PreCategory) (u : U) {a b : D} (f : hom a b) (x : El u)
    : cpsh_mor (codepsh_const D u) f x = x := idpath.

  (** [A ∘ F]. *)
  Definition codepsh_pre {D' D : PreCategory} (F : Functor D' D) (A : CodePsh D) : CodePsh D'.
  Proof.
    snapply (Build_CodePsh D' (fun a => cpsh_ob A (F a)) (fun a b f => cpsh_mor A (fmor F f))).
    - intros a x. exact (ap (fun g => cpsh_mor A g x) (fmor_id F a) @ cpsh_id A _ x).
    - intros a b c f g x.
      exact (ap (fun h => cpsh_mor A h x) (fmor_comp F f g) @ cpsh_comp A _ _ x).
  Defined. (* data: substitution in the presheaf model computes by it *)

  Example codepsh_pre_ob {D' D : PreCategory} (F : Functor D' D) (A : CodePsh D) (a : D')
    : cpsh_ob (codepsh_pre F A) a = cpsh_ob A (F a) := idpath.

  (** * 2. Paths between presheaves of codes *)

  Lemma path_codepsh {D : PreCategory} (A B : CodePsh D) (e : cpsh_ob A = cpsh_ob B)
    (m : forall (a b : D) (f : hom a b) (x : El (cpsh_ob A a)),
        transport (fun (h : D -> U) => El (h b)) e (cpsh_mor A f x)
        = cpsh_mor B f (transport (fun (h : D -> U) => El (h a)) e x))
    : A = B.
  Proof.
    destruct A as [h mA iA cA], B as [h' mB iB cB]. cbn in e, m. destruct e. cbn in m.
    assert (p : mA = mB).
    { apply path_forall; intro a. apply path_forall; intro b.
      apply path_forall; intro f. apply path_forall; intro x. exact (m a b f x). }
    destruct p. exact (ap011 (Build_CodePsh D h mA) (path_ishprop _ _) (path_ishprop _ _)).
  Qed.

  (** * 3. The presheaf of types *)

  Context (K : PreCategory).

  Local Notation PSh := (presheaf_precategory K).

  Definition psh_ty_ob (Γ : Functor (opposite K) hset_precategory) : HSet
    := Build_HSet (CodePsh (elements Γ)).

  (** [A{σ}], along a natural transformation [σ : Δ -> Γ]. *)
  Definition psh_ty_mor {Γ Δ : Functor (opposite K) hset_precategory} (σ : NatTrans Δ Γ)
    (A : psh_ty_ob Γ) : psh_ty_ob Δ
    := codepsh_pre (elements_on_nattrans σ) A.

  Definition psh_ty : Functor (opposite PSh) hset_precategory.
  Proof.
    srefine (Build_Functor (opposite PSh) hset_precategory psh_ty_ob
               (fun Γ Δ σ => psh_ty_mor σ) _ _).
    - intro Γ. apply path_forall; intro A.
      unshelve refine (path_codepsh _ _ _ _); [exact idpath|]. intros a b f x.
      apply (ap (fun g => cpsh_mor A g x)). apply path_elem_mor. reflexivity.
    - intros Γ Δ Θ σ τ. apply path_forall; intro A.
      unshelve refine (path_codepsh _ _ _ _); [exact idpath|]. intros a b f x.
      apply (ap (fun g => cpsh_mor A g x)). apply path_elem_mor. reflexivity.
  Defined. (* data: types are substituted by precomposition *)

  Example psh_ty_subst_ob {Γ Δ : PSh} (σ : NatTrans Δ Γ) (A : psh_ty_ob Γ) (I : K) (ρ : Δ I)
    : cpsh_ob (@fmor _ _ psh_ty Γ Δ σ A) (I; ρ) = cpsh_ob A (I; σ I ρ) := idpath.

End CodePresheaves.

Arguments cpsh_ob {U El D} A a : rename.
Arguments cpsh_mor {U El D} A {a b} f x : rename.
Arguments cpsh_id {U El D} A a x : rename.
Arguments cpsh_comp {U El D} A {a b c} f g x : rename.
