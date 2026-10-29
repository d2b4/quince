(** The presheaf of small fibrant types over the Cartesian cubes. At
    [[n]] it holds the small types over the representable [y [n]] with
    a Kan structure, [U(I) = FTy₀(y I)]; along [f] it substitutes both
    along [y f], the type by the Hofmann–Streicher lifting [hs_mor] and
    the Kan structure by [kan_subst]. Its functor laws are those of
    [KanCwF]'s functor of Kan structures, at the morphisms of elements
    [(y f; 1)]: [y id] is the identity and [y (f ∘ g)] the composite of
    natural transformations, by the laws of the cube category. Forgetting
    the Kan structure maps it to the lifted presheaf, and the generic
    small family [hs_el] read along that map is the generic small
    family over it, [(c; (A; K)) ↦ A] at the identity of [c]. Given
    codes [uf c] in [U] for these sets, the presheaf is a type of the
    presheaf model, the universe type, whose terms are the maps into
    it.

    Original over PresheafUniverse, KanSubst and KanCwF, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory", TYPES
    2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, Definition 18, page 21
    ([U(I) = FTy₀(y I)], restriction along [f : J → I] substitution
    along [y f]; decoding [(El T)ρ = (Tρ) id_I]). The universe type with
    codes in [U] follows PresheafUniverseStr's [hs_codes].

    Contents:
    1. The presheaf of small fibrant types
    2. The generic small family
    3. The universe type

    Layer: TypeTheory.
    Dependencies: KanCwF, KanSubst, KanStructure, PresheafUniverse,
    PresheafTerms, PresheafTypes, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube PresheafTypes PresheafTerms PresheafUniverse
  KanStructure KanSubst KanCwF.

Section FibUniverse.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Ty := (psh_ty U0 El0 cart_cube).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation hs_ob := (hs_ob U0 El0 cart_cube).
  Local Notation hs_mor := (hs_mor U0 El0 cart_cube).

  (** * 1. The presheaf of small fibrant types *)

  (** [U(I) = FTy₀(y I)]. *)
  Definition fib_ob (c : cart_cube) : HSet
    := Build_HSet {A : hs_ob c & KanStr (Γ := y c) A}.

  (** Substitution along [y f], of the type and of its Kan structure. *)
  Definition fib_mor {c d : cart_cube} (f : hom d c) (X : fib_ob c) : fib_ob d
    := (hs_mor f X.1; kan_subst (yoneda_mor cart_cube f) X.1 X.2).

  Example fib_mor_type {c d : cart_cube} (f : hom d c) (X : fib_ob c)
    : (fib_mor f X).1 = hs_mor f X.1 := idpath.

  (** [(y f; 1)], a morphism of elements of the presheaf of types. *)
  Definition fib_elem_mor {c d : cart_cube} (f : hom d c) (A : hs_ob c)
    : hom ((y c; A) : elements Ty) ((y d; hs_mor f A) : elements Ty)
    := (yoneda_mor cart_cube f; idpath).

  Example fib_mor_kan {c d : cart_cube} (f : hom d c) (X : fib_ob c)
    : (fib_mor f X).2 = kan_psh_mor U0 El0 (fib_elem_mor f X.1) X.2 := idpath.

  (** [y id] is the identity, so the identity law is [kan_psh_id]. *)
  Lemma fib_mor_id (c : cart_cube) : (fun X : fib_ob c => fib_mor (cat_id c) X) = idmap.
  Proof.
    apply path_forall; intros [A K].
    unshelve refine (path_sigma' _ (ap10 (hs_mor_id U0 El0 cart_cube c) A) _).
    change (kan_psh_mor U0 El0
              ((yoneda_mor cart_cube (cat_id c); ap10 (hs_mor_id U0 El0 cart_cube c) A)
                : hom ((y c; A) : elements Ty) ((y c; A) : elements Ty)) K = K).
    refine (_ @ kan_psh_id U0 El0 (y c; A) K).
    apply (ap (fun s : hom ((y c; A) : elements Ty) ((y c; A) : elements Ty)
               => kan_psh_mor U0 El0 s K)).
    apply path_elem_mor. apply path_nattrans; intro d. apply path_forall; intro g.
    exact (id_right g).
  Qed.

  Lemma fib_mor_comp (a b c : opposite cart_cube) (f : hom a b) (g : hom b c)
    : (fun X : fib_ob a => fib_mor (@cat_comp (opposite cart_cube) _ _ a b c f g) X)
      = (fun X => fib_mor g (fib_mor f X)).
  Proof.
    apply path_forall; intros [A K].
    unshelve refine (path_sigma' _ (ap10 (hs_mor_comp U0 El0 cart_cube a b c f g) A) _).
    change (kan_psh_mor U0 El0
              ((yoneda_mor cart_cube (@cat_comp (opposite cart_cube) _ _ a b c f g);
                ap10 (hs_mor_comp U0 El0 cart_cube a b c f g) A)
                : hom ((y a; A) : elements Ty) ((y c; hs_mor g (hs_mor f A)) : elements Ty)) K
            = kan_psh_mor U0 El0 (fib_elem_mor g (hs_mor f A))
                (kan_psh_mor U0 El0 (fib_elem_mor f A) K)).
    refine (_ @ kan_psh_comp U0 El0 (fib_elem_mor f A) (fib_elem_mor g (hs_mor f A)) K).
    apply (ap (fun s : hom ((y a; A) : elements Ty) ((y c; hs_mor g (hs_mor f A)) : elements Ty)
               => kan_psh_mor U0 El0 s K)).
    apply path_elem_mor. apply path_nattrans; intro d. apply path_forall; intro h.
    exact (assoc _ _ _).
  Qed.

  Definition fib_presheaf : Psh
    := Build_Functor (opposite cart_cube) hset_precategory fib_ob (fun a b f => fib_mor f)
         fib_mor_id fib_mor_comp.

  Example fib_presheaf_fmor {c d : cart_cube} (f : hom d c) (X : fib_ob c)
    : fmor fib_presheaf f X = (hs_mor f X.1; kan_subst (yoneda_mor cart_cube f) X.1 X.2)
    := idpath.

  (** * 2. The generic small family *)

  (** Forgetting the Kan structure. *)
  Definition fib_fst : NatTrans fib_presheaf (hs_presheaf U0 El0 cart_cube)
    := Build_NatTrans _ _ fib_presheaf (hs_presheaf U0 El0 cart_cube) (fun c X => X.1)
         (fun c d u => idpath).

  (** [(El T)ρ = (Tρ) id_I]: the generic family of the lifted presheaf
      along [fib_fst]. *)
  Definition fib_el : CodePsh U0 El0 (elements fib_presheaf)
    := psh_ty_mor U0 El0 cart_cube fib_fst (hs_el U0 El0 cart_cube).

  Example fib_el_ob (c : cart_cube) (X : fib_ob c)
    : cpsh_ob fib_el (c; X) = cpsh_ob X.1 (c; cat_id c) := idpath.

  (** * 3. The universe type *)

  Context (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob c).

  (** The presheaf of small fibrant types, carried to the codes [uf]. *)
  Definition fib_code_mor {c d : opposite cart_cube} (f : hom c d) (x : El (uf c)) : El (uf d)
    := (e_uf d)^-1 (fib_mor f (e_uf c x)).

  Example fib_code_mor_value {c d : opposite cart_cube} (f : hom c d) (x : El (uf c))
    : e_uf d (fib_code_mor f x) = fib_mor f (e_uf c x) := eisretr _ _.

  Definition fib_codes : CodePsh U El (opposite cart_cube).
  Proof.
    snapply (Build_CodePsh U El (opposite cart_cube) uf (fun c d f => fib_code_mor f)).
    - intros c x. unfold fib_code_mor.
      exact (ap (e_uf c)^-1 (ap10 (fib_mor_id c) (e_uf c x)) @ eissect _ x).
    - intros a b c f g x. unfold fib_code_mor.
      refine (ap (e_uf c)^-1 (ap10 (fib_mor_comp a b c f g) (e_uf a x)) @ _).
      exact (ap (fun z => (e_uf c)^-1 (fib_mor g z)) (eisretr (e_uf b) _)^).
  Defined. (* data: the universe type computes by it *)

  (** The universe type in [Γ]: [uf c] at every [(c; ρ)]. *)
  Definition fib_univ_ty (Γ : Psh) : CodePsh U El (elements Γ)
    := codepsh_pre U El (elements_forget Γ) fib_codes.

  Example fib_univ_ty_ob (Γ : Psh) (c : cart_cube) (ρ : Γ c)
    : cpsh_ob (fib_univ_ty Γ) (c; ρ) = uf c := idpath.

  Lemma fib_univ_ty_subst {Γ Δ : Psh} (s : NatTrans Δ Γ)
    : psh_ty_mor U El cart_cube s (fib_univ_ty Γ) = fib_univ_ty Δ.
  Proof.
    unshelve refine (path_codepsh U El (psh_ty_mor U El cart_cube s (fib_univ_ty Γ))
      (fib_univ_ty Δ) idpath _). intros a b f x. reflexivity.
  Qed.

  (** Terms of the universe type are the maps into the presheaf of
      small fibrant types. *)
  Definition fib_tm_nat {Γ : Psh} (M : PshTm U El cart_cube Γ (fib_univ_ty Γ))
    : NatTrans Γ fib_presheaf.
  Proof.
    snapply (Build_NatTrans _ _ Γ fib_presheaf (fun c ρ => e_uf c (M.1 (c; ρ)))).
    intros c d u. apply path_forall; intro ρ.
    exact (ap (e_uf d) (M.2 (c; ρ) (d; fmor Γ u ρ) (u; idpath))^ @ eisretr _ _).
  Defined. (* data: the decoding computes by it *)

  Example fib_tm_nat_value {Γ : Psh} (M : PshTm U El cart_cube Γ (fib_univ_ty Γ))
    (c : cart_cube) (ρ : Γ c) : fib_tm_nat M c ρ = e_uf c (M.1 (c; ρ)) := idpath.

  Definition fib_nat_tm {Γ : Psh} (τ : NatTrans Γ fib_presheaf)
    : PshTm U El cart_cube Γ (fib_univ_ty Γ).
  Proof.
    exists (fun a => (e_uf a.1)^-1 (τ a.1 a.2)).
    intros a b f. cbn. unfold fib_code_mor. apply ap.
    refine (ap (fib_mor f.1) (eisretr _ _) @ _).
    exact ((ap10 (nt_natural τ f.1) a.2)^ @ ap (τ b.1) f.2).
  Defined. (* data: the inverse of fib_tm_nat *)

  Example fib_nat_tm_value {Γ : Psh} (τ : NatTrans Γ fib_presheaf) (a : elements Γ)
    : (fib_nat_tm τ).1 a = (e_uf a.1)^-1 (τ a.1 a.2) := idpath.

  Theorem fib_tm_equiv (Γ : Psh)
    : PshTm U El cart_cube Γ (fib_univ_ty Γ) <~> NatTrans Γ fib_presheaf.
  Proof.
    refine (equiv_adjointify fib_tm_nat fib_nat_tm _ _).
    - intro τ. apply path_nattrans; intro c. apply path_forall; intro ρ. exact (eisretr _ _).
    - intro M. apply path_pshtm; intro a. exact (eissect _ _).
  Defined. (* data: an equivalence, applied as fib_tm_nat *)

End FibUniverse.
