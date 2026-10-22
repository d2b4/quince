(** The simplex category and simplicial sets. Δ has the natural numbers
    as objects, [n] standing for the chain [[n]] of [n + 1] objects,
    and the functors [[m] → [n]], the monotone maps, as morphisms. The
    semisimplex category is its wide subcategory of monomorphisms, the
    injective monotone maps. A simplicial object in [C] is a functor
    [Δᵒᵖ → C], and a semisimplicial one a functor from the semisimplex
    category's opposite; simplicial sets are the presheaves on Δ.

    Re-proved from Coq-HoTT Categories.SimplicialSets
    ([simplex_category], [simplicial_category], [simplicial_set],
    [simplicial_prop]) and Categories.SemiSimplicialSets
    ([semisimplex_category], [semisimplicial_inclusion_functor],
    [semisimplicial_category], [semisimplicial_set],
    [semisimplicial_prop]); Jason Gross, the semisimplex category after
    David Spivak. Δ is [Category.induced_precategory] of
    [CatPrecategory.strict_cat] along [n ↦ [n]], where Coq-HoTT builds
    the precategory again; simplicial sets are
    [Presheaf.presheaf_precategory] of Δ, so they have its terminal
    object and products; the propositions are [hprop_precategory], the
    sets that are propositions, added here. [chain_map], the functor of
    a monotone map, monic when it is injective ([ismonic_chain_map]),
    the vertices of [[n]], a face map [[1] → [2]] and the standard
    simplices are added here. Coq-HoTT's notation [Δ] is not kept.

    Contents:
    1. The simplex category
    2. Simplicial objects
    3. The semisimplex category and semisimplicial objects

    Layer: Categories.
    Dependencies: Category, Functor, FunctorCategory, MonicEpi,
    FunctorPath, SigmaCategory, CatPrecategory, Presheaf, Yoneda, ChainCategory; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor FunctorCategory MonicEpi
  FunctorPath SigmaCategory CatPrecategory Presheaf Yoneda ChainCategory.

Local Open Scope nat_scope.

(** * 1. The simplex category *)

Section Simplex.

  Context `{Funext}.

  (** Δ: the objects are the natural numbers, [n] standing for [[n]],
      and the morphisms [m → n] the functors [[m] → [n]]. *)
  Definition simplex_category : PreCategory
    := induced_precategory strict_cat (fun n : nat => (chain n; isstrict_chain n)).

  Example simplex_category_hom (m n : simplex_category)
    : hom m n = Functor (chain m) (chain n) := idpath.

End Simplex.

(** A map of objects [[m] → [n]] that keeps [≤] is a functor, so a
    morphism of Δ. *)
Definition chain_map {m n : nat} (f : chain m -> chain n)
  (mono : forall a b : chain m, a.1 <= b.1 -> (f a).1 <= (f b).1)
  : Functor (chain m) (chain n).
Proof.
  snapply (Build_Functor (chain m) (chain n) f (fun a b p => mono a b p)).
  - intro a. exact (path_ishprop _ _).
  - intros a b c p q. exact (path_ishprop _ _).
Defined. (* data: its value is computed with *)

(** The vertex [k] of [[n]], a map [[0] → [n]]. *)
Definition chain_vertex {n : nat} (k : nat) (hk : k <= n) : Functor (chain 0) (chain n)
  := chain_map (fun _ => (k; hk)) (fun _ _ _ => leq_refl k).

Example chain_vertex_fobj {n : nat} (k : nat) (hk : k <= n) (a : chain 0)
  : (chain_vertex k hk a).1 = k := idpath.

(** The face map [[1] → [2]] that skips the vertex [1]. *)
Definition face_skip_one : Functor (chain 1) (chain 2).
Proof.
  snapply chain_map.
  - intro a. exact (2 * a.1; nat_mul_l_monotone 2 a.2).
  - intros a b p. exact (nat_mul_l_monotone 2 p).
Defined. (* data: its value is computed with *)

Example face_skip_one_fobj : (face_skip_one (1; leq_refl 1)).1 = 2 := idpath.

Lemma face_skip_one_inj (a b : chain 1)
  : (face_skip_one a).1 = (face_skip_one b).1 -> a.1 = b.1.
Proof.
  destruct a as [a ha], b as [b hb]; intro e; cbn in e |- *.
  destruct a as [|[|a]], b as [|[|b]]; try reflexivity;
    first [ contradiction (neq_nat_zero_succ _ e) | contradiction (neq_nat_zero_succ _ e^)
          | contradiction (not_lt_zero_r _ (leq_pred' hb))
          | contradiction (not_lt_zero_r _ (leq_pred' ha)) ].
Qed.

(** An injective monotone map is a monomorphism of Δ. *)
Lemma ismonic_chain_map `{Funext} {m n : nat} (f : chain m -> chain n)
  (mono : forall a b : chain m, a.1 <= b.1 -> (f a).1 <= (f b).1)
  (inj : forall a b : chain m, (f a).1 = (f b).1 -> a.1 = b.1)
  : IsMonic (C := simplex_category) (chain_map f mono).
Proof.
  intros z g h e.
  snapply path_functor.
  - intro a. apply path_sigma_hprop. exact (inj (g a) (h a) (ap (fun F : Functor (chain z) (chain n) => (F a).1) e)).
  - intros a b p. exact (path_ishprop _ _).
Qed.

(** * 2. Simplicial objects *)

Section Simplicial.

  Context `{Funext}.

  (** The simplicial objects in [C], functors [Δᵒᵖ → C]. *)
  Definition simplicial_category (C : PreCategory) : PreCategory
    := functor_precategory (opposite simplex_category) C.

  (** Simplicial sets: the presheaves on Δ. *)
  Definition simplicial_set : PreCategory := presheaf_precategory simplex_category.

  Example simplicial_set_eq : simplicial_set = simplicial_category hset_precategory
    := idpath.

  (** The standard [n]-simplex [Δ[n]], the presheaf represented by
      [n]; its [m]-simplices are the maps [[m] → [n]]. *)
  Definition standard_simplex (n : nat) : simplicial_set := yoneda_obj simplex_category n.

  Example standard_simplex_simplices (m n : nat)
    : standard_simplex n m = hom_set simplex_category m n := idpath.

  (** The precategory of propositions: the sets that are propositions. *)
  Definition hprop_precategory : PreCategory
    := induced_precategory hset_precategory (fun P : HProp => Build_HSet P).

  Example hprop_precategory_hom (P Q : HProp) : @hom hprop_precategory _ P Q = (P -> Q)
    := idpath.

  Definition simplicial_prop : PreCategory := simplicial_category hprop_precategory.

  Example simplicial_prop_ob
    : cat_ob simplicial_prop = Functor (opposite simplex_category) hprop_precategory
    := idpath.

End Simplicial.

(** * 3. The semisimplex category and semisimplicial objects *)

Section Semisimplicial.

  Context `{Funext}.

  (** The wide subcategory of Δ on the monomorphisms, the injective
      monotone maps. *)
  Definition semisimplex_category : PreCategory
    := wide_subcategory simplex_category (fun a b f => IsMonic f)
         (fun a => ismonic_id a) (fun a b c f g hf hg => ismonic_comp f g hf hg).

  Example semisimplex_category_hom (m n : semisimplex_category)
    : hom m n = {f : Functor (chain m) (chain n) & IsMonic (C := simplex_category) f}
    := idpath.

  Definition semisimplicial_inclusion_functor
    : Functor semisimplex_category simplex_category
    := wide_subcategory_pr1 _ _ _ _.

  Example semisimplicial_inclusion_functor_fmor (m n : semisimplex_category) (f : hom m n)
    : fmor semisimplicial_inclusion_functor f = f.1 := idpath.

  Definition semisimplicial_category (C : PreCategory) : PreCategory
    := functor_precategory (opposite semisimplex_category) C.

  Definition semisimplicial_set : PreCategory := presheaf_precategory semisimplex_category.

  Example semisimplicial_set_eq : semisimplicial_set = semisimplicial_category hset_precategory
    := idpath.

  Definition semisimplicial_prop : PreCategory
    := semisimplicial_category hprop_precategory.

  Example semisimplicial_prop_ob
    : cat_ob semisimplicial_prop = Functor (opposite semisimplex_category) hprop_precategory
    := idpath.

  (** A simplicial object restricts to a semisimplicial one: forget
      the degeneracies. *)
  Definition simplicial_to_semisimplicial {C : PreCategory}
    (X : simplicial_category C) : semisimplicial_category C
    := functor_compose (functor_opp semisimplicial_inclusion_functor) X.

  (** The face map [[1] → [2]] skipping [1], a morphism of the
      semisimplex category. *)
  Definition semisimplex_face_skip_one : @hom semisimplex_category _ 1 2
    := (face_skip_one; ismonic_chain_map _ _ face_skip_one_inj).

  Example semisimplex_face_skip_one_fmor
    : fmor semisimplicial_inclusion_functor semisimplex_face_skip_one = face_skip_one
    := idpath.


  Example simplicial_to_semisimplicial_fobj {C : PreCategory}
    (X : simplicial_category C) (n : nat)
    : simplicial_to_semisimplicial X n = X n := idpath.

End Semisimplicial.
