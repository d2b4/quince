(** The category of contexts of Definition 15's [L(C)]. For a
    precategory [C] with a terminal object [1] and chosen binary
    products, a context is a list of objects of [C], the product of
    a context is [Π[] = 1] and [Π(A :: Γ) = ΠΓ × A], and a morphism
    from [Δ] to [Γ = [A₁, ..., Aₙ]] is a tuple [(a₁, ..., aₙ)] of
    morphisms [aᵢ : ΠΔ -> Aᵢ] of [C]. Tuples compose componentwise,
    [(a₁, ..., aₙ) ∘ γ = (a₁ ∘ ⟨γ⟩, ..., aₙ ∘ ⟨γ⟩)], where [⟨γ⟩] pairs
    the components of [γ]; pairing is an equivalence from the tuples
    [Δ -> Γ] onto the morphisms [ΠΔ -> ΠΓ] of [C], and a functor from
    the contexts to [C].

    Original, following Castellan, Clairambault and Dybjer,
    "Categories with families: unityped, simply typed, dependently
    typed", arXiv 1904.00827v2, Definition 15 (page 22). The paper
    nests the product from the left with [Π[B₁] = B₁]; here
    [Π[B₁] = 1 × B₁], and lists are extended at the head, so the
    context [[A₁, ..., Aₙ]] of the paper is the list
    [Aₙ :: ... :: A₁ :: nil], as in [FreeSCwF].

    Contents:
    1. Products of contexts and tuples
    2. Pairing an equivalence
    3. The precategory of contexts

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Categories Require Import Category Functor Terminal BinProduct.

Section ListContexts.

  Context {C : PreCategory} (one : C) (hone : IsTerminal one)
    (prod : forall a b : C, BinProduct a b).

  (** * 1. Products of contexts and tuples *)

  (** [ΠΓ]: [Π[] = 1], [Π(A :: Γ) = ΠΓ × A]. *)
  Fixpoint lprod (Γ : list C) : C
    := match Γ with
       | nil => one
       | cons A Γ => bp_ob (prod (lprod Γ) A)
       end.

  (** The tuples [Δ -> Γ]: a morphism [ΠΔ -> A] for each [A] in [Γ]. *)
  Fixpoint ltup (Δ Γ : list C) : Type
    := match Γ with
       | nil => Unit
       | cons A Γ => ltup Δ Γ * hom (lprod Δ) A
       end.

  Global Instance ishset_ltup (Δ Γ : list C) : IsHSet (ltup Δ Γ).
  Proof. induction Γ as [|A Γ IH]; cbn; exact _. Qed.

  (** [⟨γ⟩ : ΠΔ -> ΠΓ], pairing the components. *)
  Fixpoint lctx_pair {Δ Γ : list C} : ltup Δ Γ -> hom (lprod Δ) (lprod Γ)
    := match Γ with
       | nil => fun _ => @center _ (hone (lprod Δ))
       | cons A Γ => fun t => bp_pair (prod (lprod Γ) A) (lctx_pair (fst t)) (snd t)
       end.

  (** The components of [f : ΠΔ -> ΠΓ], its composites with the projections. *)
  Fixpoint lctx_unpair {Δ Γ : list C} : hom (lprod Δ) (lprod Γ) -> ltup Δ Γ
    := match Γ with
       | nil => fun _ => tt
       | cons A Γ => fun f => (lctx_unpair (cat_comp f (bp_pr1 (prod (lprod Γ) A))),
                               cat_comp f (bp_pr2 (prod (lprod Γ) A)))
       end.

  (** [a[γ]]: each component precomposed with [h]. *)
  Fixpoint ltup_precomp {Θ Δ Γ : list C} (h : hom (lprod Θ) (lprod Δ)) : ltup Δ Γ -> ltup Θ Γ
    := match Γ with
       | nil => fun _ => tt
       | cons A Γ => fun t => (ltup_precomp h (fst t), cat_comp h (snd t))
       end.

  (** * 2. Pairing an equivalence *)

  Lemma lctx_unpair_lctx_pair {Δ Γ : list C} (t : ltup Δ Γ) : lctx_unpair (lctx_pair t) = t.
  Proof.
    induction Γ as [|A Γ IH]; destruct t; cbn.
    - reflexivity.
    - exact (path_prod' (ap lctx_unpair (bp_pair_pr1 _ _ _) @ IH _) (bp_pair_pr2 _ _ _)).
  Qed.

  Lemma lctx_pair_lctx_unpair {Δ Γ : list C} (f : hom (lprod Δ) (lprod Γ)) : lctx_pair (lctx_unpair f) = f.
  Proof.
    induction Γ as [|A Γ IH]; cbn.
    - exact (@path_contr _ (hone (lprod Δ)) _ _).
    - apply bp_unique.
      + exact (bp_pair_pr1 _ _ _ @ IH _).
      + exact (bp_pair_pr2 _ _ _).
  Qed.

  Global Instance isequiv_lctx_pair (Δ Γ : list C) : IsEquiv (@lctx_pair Δ Γ)
    := isequiv_adjointify _ lctx_unpair lctx_pair_lctx_unpair lctx_unpair_lctx_pair.

  (** The tuples [Δ -> Γ] are the morphisms [ΠΔ -> ΠΓ]. *)
  Definition equiv_ltup (Δ Γ : list C) : ltup Δ Γ <~> hom (lprod Δ) (lprod Γ)
    := Build_Equiv _ _ lctx_pair _.

  (** [⟨a[h]⟩ = h · ⟨a⟩]. *)
  Lemma lctx_pair_precomp {Θ Δ Γ : list C} (h : hom (lprod Θ) (lprod Δ)) (t : ltup Δ Γ)
    : lctx_pair (ltup_precomp h t) = cat_comp h (lctx_pair t).
  Proof.
    induction Γ as [|A Γ IH]; destruct t; cbn.
    - exact (@path_contr _ (hone (lprod Θ)) _ _).
    - exact (ap (fun g => bp_pair _ g _) (IH _) @ (bp_pair_precomp _ _ _ _)^).
  Qed.

  (** * 3. The precategory of contexts *)

  #[local] Instance hom_lctx : Hom (list C) := ltup.
  (** [id = (var(1), ..., var(n))], the projections of [ΠΓ]. *)
  #[local] Instance catid_lctx : CatId (list C) := fun Γ => lctx_unpair (cat_id (lprod Γ)).
  #[local] Instance catcomp_lctx : CatComp (list C)
    := fun Θ Δ Γ u s => ltup_precomp (lctx_pair u) s.

  Lemma lctx_pair_comp {Θ Δ Γ : list C} (u : ltup Θ Δ) (s : ltup Δ Γ)
    : lctx_pair (cat_comp (A := list C) u s) = cat_comp (lctx_pair u) (lctx_pair s).
  Proof. exact (lctx_pair_precomp _ _). Qed.

  Lemma lctx_pair_id (Γ : list C) : lctx_pair (cat_id (A := list C) Γ) = cat_id (lprod Γ).
  Proof. exact (lctx_pair_lctx_unpair _). Qed.

  Lemma lctx_pair_inj {Δ Γ : list C} (s t : ltup Δ Γ) : lctx_pair s = lctx_pair t -> s = t.
  Proof. intro e. exact ((lctx_unpair_lctx_pair s)^ @ ap lctx_unpair e @ lctx_unpair_lctx_pair t). Qed.

  #[local] Instance isprecategory_lctx : IsPreCategory (list C).
  Proof.
    snapply Build_IsPreCategory.
    - intros Δ Γ. exact (ishset_ltup Δ Γ).
    - intros Δ Γ s. apply lctx_pair_inj.
      exact (lctx_pair_comp _ _ @ ap (fun g => cat_comp g _) (lctx_pair_id _) @ id_left _).
    - intros Δ Γ s. apply lctx_pair_inj.
      exact (lctx_pair_comp _ _ @ ap (cat_comp _) (lctx_pair_id _) @ id_right _).
    - intros Ξ Θ Δ Γ u s t. apply lctx_pair_inj.
      refine (lctx_pair_comp _ _ @ ap (cat_comp _) (lctx_pair_comp _ _) @ _).
      refine (_ @ (lctx_pair_comp _ _ @ ap (fun g => cat_comp g _) (lctx_pair_comp _ _))^).
      apply assoc.
  Qed.

  Definition listctx_precategory : PreCategory := Build_PreCategory (list C) _ _ _ _.

  (** Composition is componentwise: [(a₁, ..., aₙ) ∘ γ = (a₁ ∘ ⟨γ⟩, ..., aₙ ∘ ⟨γ⟩)]. *)
  Example lctx_comp_cons {Θ Δ Γ : list C} (A : C) (u : ltup Θ Δ) (s : ltup Δ Γ)
    (a : hom (lprod Δ) A)
    : cat_comp (A := listctx_precategory) (b := Δ) (c := cons A Γ) u ((s, a) : ltup Δ (cons A Γ))
      = (cat_comp (A := listctx_precategory) u s, cat_comp (lctx_pair u) a)
    := idpath.

  (** Pairing is a functor from the contexts to [C]. *)
  Definition lprod_functor : Functor listctx_precategory C
    := Build_Functor listctx_precategory C lprod (fun Δ Γ => @lctx_pair Δ Γ) lctx_pair_id
         (fun Θ Δ Γ u s => lctx_pair_comp u s).

  Example lprod_functor_cons (A : C) (Γ : list C)
    : lprod_functor (cons A Γ) = bp_ob (prod (lprod Γ) A) := idpath.

  Lemma isterminal_listctx_nil : IsTerminal (C := listctx_precategory) nil.
  Proof. intro Δ. exact contr_unit. Qed.

End ListContexts.

Arguments lprod {C} one prod Γ.
Arguments ltup {C} one prod Δ Γ.
Arguments lctx_pair {C one} hone prod {Δ Γ} t.
Arguments lctx_unpair {C one} prod {Δ Γ} f.
Arguments ltup_precomp {C one} prod {Θ Δ Γ} h t.

(** In sets with the cartesian product, the product of the context
    [[nat, Bool]] is [(1 × Bool) × nat]. *)
Example lprod_hset_two `{Funext}
  : lprod (C := hset_precategory) unit_hset binproduct_hset
      (cons (Build_HSet nat) (cons (Build_HSet Bool) nil))
    = prod_hset (prod_hset unit_hset (Build_HSet Bool)) (Build_HSet nat)
  := idpath.
