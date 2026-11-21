(** Definition 15's simply typed category with families [L(C)] of a
    cartesian category with structure. For a precategory [C] whose
    objects form a set, with a terminal object [1] and chosen binary
    products, the contexts are the lists of objects with the tuples of
    [ListContexts] as substitutions; the types in every context are
    the objects of [C], unchanged by substitution; a term of [A] in
    [Γ] is a morphism [ΠΓ -> A], substituted by precomposition with
    the pairing [⟨γ⟩] of the tuple; [Γ · A = A :: Γ], with
    [p = (var(1), ..., var(n))] the tuple of the projections of [ΠΓ]
    and [q = var(n + 1)] the last projection. It is simply typed, and
    it has finite product types: the [N₁]-structure is the terminal
    object and the ×-structure the chosen product.

    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Definition 15 (page 22), with the
    structures of Definitions 11 and 12 (page 20) as [CwFProductTypes]
    states them. The paper's [L(C)] is an scwf with a set [Ty = C₀];
    here it is a category with families of [CwF] whose presheaf of
    types is constant at the set of objects. [Π[B₁] = 1 × B₁] and
    lists are extended at the head, as [ListContexts] says.

    Contents:
    1. Types and terms
    2. The category with families
    3. Finite product types

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category Functor Terminal BinProduct Elements Presheaf.
From Quince.TypeTheory Require Import CwF SimplyTyped CwFProductTypes ListContexts.

Section CwFList.

  Context `{Funext} {C : PreCategory} `{hC : IsHSet (cat_ob C)} (one : C) (hone : IsTerminal one)
    (prod : forall a b : C, BinProduct a b).

  Local Notation L := (listctx_precategory one hone prod).
  Local Notation Π := (lprod one prod).
  Local Notation pair := (lctx_pair hone prod).

  (** * 1. Types and terms *)

  (** [Ty = C₀] in every context. *)
  Local Notation Ty := (constant_presheaf L (Build_HSet (cat_ob C))).

  Definition lcwf_tm_fmor {a b : elements Ty} (f : hom a b)
    : @hom C _ (Π a.1) a.2 -> @hom C _ (Π b.1) b.2
    := fun x => transport (fun B => @hom C _ (Π b.1) B) f.2 (cat_comp (pair f.1) x).

  (** [Tm(Γ, A) = C(ΠΓ, A)], with [a[γ] = a ∘ ⟨γ⟩]. *)
  Definition lcwf_tm : Functor (elements Ty) hset_precategory.
  Proof.
    srefine (Build_Functor (elements Ty) hset_precategory
               (fun a => Build_HSet (@hom C _ (Π a.1) a.2)) (@lcwf_tm_fmor) _ _).
    - intros [Γ A]. apply path_forall. intro x. cbn.
      exact (ap (fun g => cat_comp g x) (lctx_pair_id one hone prod Γ) @ id_left x).
    - intros [Γ A] [Δ B] [Θ K] [s e] [u e']. cbn in s, u, e, e'.
      destruct e, e'. apply path_forall. intro x. cbn.
      exact (ap (fun g => cat_comp g x) (lctx_pair_comp one hone prod u s) @ assoc' _ _ x).
  Defined. (* data: terms are substituted by precomposition with the pairing *)

  Example lcwf_tm_subst {Γ Δ : L} (s : hom Δ Γ) (A : C) (x : @hom C _ (Π Γ) A)
    : tm_subst Ty lcwf_tm s (A := A) x = cat_comp (pair s) x := idpath.

  (** * 2. The category with families *)

  (** [p = (var(1), ..., var(n)) : A :: Γ -> Γ]. *)
  Definition lcwf_p (Γ : L) (A : C) : hom (cons A Γ : L) Γ
    := lctx_unpair (one := one) prod (Δ := cons A Γ) (Γ := Γ) (bp_pr1 (prod (Π Γ) A)).

  Lemma lctx_pair_p {Δ Γ : L} {A : C} (s : hom Δ Γ) (a : @hom C _ (Π Δ) A)
    : cat_comp (A := L) (b := cons A Γ) ((s, a) : ltup one prod Δ (cons A Γ)) (lcwf_p Γ A) = s.
  Proof.
    apply (lctx_pair_inj one hone prod).
    refine (lctx_pair_comp one hone prod _ _ @ _).
    refine (ap (cat_comp _) (lctx_pair_lctx_unpair one hone prod _) @ _).
    exact (bp_pair_pr1 _ _ _).
  Qed.

  Lemma isequiv_lcwf_ext_map (Γ : L) (A : C) (Δ : L)
    : IsEquiv (cwf_ext_map Ty lcwf_tm (E := cons A Γ) (A := A) (lcwf_p Γ A) (bp_pr2 (prod (Π Γ) A)) Δ).
  Proof.
    snapply (isequiv_adjointify _ (fun sa => (sa.1, sa.2) : ltup one prod Δ (cons A Γ))).
    - intros [s a]. snapply path_sigma; cbn.
      + exact (lctx_pair_p s a).
      + refine (transport_const _ _ @ _). exact (bp_pair_pr2 _ _ _).
    - intros [σ x]. exact (path_prod' (lctx_pair_p σ x) (bp_pair_pr2 _ _ _)).
  Defined. (* computes: substitution extension is its inverse, the tuple *)

  Definition lcwf : CwF L
    := Build_CwF _ L Ty lcwf_tm nil (isterminal_listctx_nil one hone prod) (fun Γ A => cons A Γ) lcwf_p
         (fun Γ A => bp_pr2 (prod (Π Γ) A)) isequiv_lcwf_ext_map.

  (** [Γ · A = A :: Γ], and substitution extension [⟨γ, a⟩] is the tuple [(γ, a)]. *)
  Example lcwf_ext (Γ : L) (A : C) : cwf_ext lcwf Γ A = cons A Γ := idpath.

  Example lcwf_pair {Γ Δ : L} (A : C) (s : hom Δ Γ) (a : @hom C _ (Π Δ) A)
    : cwf_pair lcwf (A := A) s a = ((s, a) : ltup one prod Δ (cons A Γ)) := idpath.

  (** Its types are the objects of [C] in every context. *)
  Example lcwf_closed_ty (Γ : L) (A : C) : closed_ty lcwf Γ A = A := idpath.

  Lemma issimplytyped_lcwf : IsSimplyTyped lcwf.
  Proof. intro Γ. exact (isequiv_idmap (cat_ob C)). Qed.

  (** Substitution in a closed term is precomposition with the pairing. *)
  Lemma lcwf_closed_tm_subst {Γ Δ : L} (s : hom Δ Γ) {A : C} (a : @hom C _ (Π Γ) A)
    : closed_tm_subst lcwf s (A := A) a = cat_comp (pair s) a.
  Proof.
    unfold closed_tm_subst.
    exact (ap (fun e => transport (fun B => cwf_tm lcwf (Δ; B)) e _) (path_ishprop _ idpath)).
  Qed.

  (** * 3. Finite product types *)

  (** [N₁] is the terminal object, [0₁ : ΠΓ -> 1] the unique morphism. *)
  Definition lcwf_n1 : N1Str lcwf
    := {| n1_ty := one : cwf_ty lcwf (cwf_empty lcwf) ;
          n1_tm := fun Γ => @center _ (hone (Π Γ)) ;
          n1_unique := fun Γ c => (@contr _ (hone (Π Γ)) c)^ |}.

  Example lcwf_n1_ty : n1_ty lcwf_n1 = one := idpath.

  (** [A × B] is the chosen product, [fst] and [snd] composites with its
      projections and [⟨a, b⟩] its pairing. *)
  Definition lcwf_prod : ProdStr lcwf.
  Proof.
    refine (@Build_ProdStr _ _ lcwf
               (fun A B => bp_ob (prod A B) : cwf_ty lcwf (cwf_empty lcwf))
               (fun (Γ : L) (A B : C) (c : @hom C _ (Π Γ) (bp_ob (prod A B)))
                => @cat_comp C _ _ _ _ _ c (bp_pr1 (prod A B)))
               (fun (Γ : L) (A B : C) (c : @hom C _ (Π Γ) (bp_ob (prod A B)))
                => @cat_comp C _ _ _ _ _ c (bp_pr2 (prod A B)))
               (fun (Γ : L) (A B : C) (a : @hom C _ (Π Γ) A) (b : @hom C _ (Π Γ) B)
                => bp_pair (prod A B) a b) _ _ _ _).
    - intros Γ A B a b. exact (bp_pair_pr1 _ _ _).
    - intros Γ A B a b. exact (bp_pair_pr2 _ _ _).
    - intros Γ A B c. apply bp_unique.
      + exact (bp_pair_pr1 _ _ _).
      + exact (bp_pair_pr2 _ _ _).
    - intros Γ Δ s A B a b. cbn.
      refine (lcwf_closed_tm_subst s _ @ _).
      refine (bp_pair_precomp _ _ _ _ @ _).
      exact (ap011 (bp_pair _) (lcwf_closed_tm_subst s a)^ (lcwf_closed_tm_subst s b)^).
  Defined. (* data: the projections and pairing compute *)

  Example lcwf_prod_pair {Γ : L} {A B : C} (a : @hom C _ (Π Γ) A) (b : @hom C _ (Π Γ) B)
    : prod_pair lcwf_prod (Γ := Γ) a b = bp_pair (prod A B) a b := idpath.

End CwFList.

Arguments lcwf_p {C} one hone prod Γ A.
Arguments lcwf {_ C hC} one hone prod.
Arguments lcwf_n1 {_ C hC} one hone prod.
Arguments lcwf_prod {_ C hC} one hone prod.
