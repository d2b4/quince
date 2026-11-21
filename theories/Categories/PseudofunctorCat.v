(** Pseudofunctors into a precategory of precategories. Over a
    precategory [Cat] of precategories whose functors form sets, the
    identity is a pseudofunctor, and so is every functor [F] into
    [Cat], its coherence isomorphisms being the morphisms of the paths
    [fmor_comp F] and [fmor_id F]. The coherence laws hold because
    whiskering a morphism of a path is the morphism of a path, the
    unitors and associator of functor composition are the morphisms of
    the paths [functor_compose_id_left], [functor_compose_id_right] and
    [functor_compose_assoc], and any two paths between functors of a set
    agree.

    Re-proved from Coq-HoTT Categories.Pseudofunctor.Identity
    ([identity]) and Categories.Pseudofunctor.FromFunctor
    ([pseudofunctor_of_functor]); Jason Gross. Coq-HoTT moves
    isomorphisms across each law with its tactic [pseudofunctor_t];
    here both sides of each law are rewritten to the morphism of one
    path, and the two paths agree because the functors form a set.

    Contents:
    1. Whiskering and composing morphisms of paths
    2. The identity pseudofunctor
    3. A functor into [Cat] as a pseudofunctor

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Pseudofunctor.Identity,
    Pseudofunctor.FromFunctor; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 245 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  FunctorPath Iso CatPrecategory FunctorUnitors Pseudofunctor.

(** * 1. Whiskering and composing morphisms of paths *)

Section Paths.

  Context `{Funext}.

  Local Notation FC A B := (functor_precategory A B).

  Lemma nattrans_comp_idtomor {C D : PreCategory} {F G K : Functor C D} (p : F = G) (q : G = K)
    : nattrans_comp (idtomor (A := FC C D) p) (idtomor (A := FC C D) q)
      = idtomor (A := FC C D) (p @ q).
  Proof. exact (idtomor_pp (C := FC C D) p q)^. Qed.

  Lemma pre_whisker_idtomor {B C D : PreCategory} (F : Functor B C) {G K : Functor C D}
    (r : G = K)
    : pre_whisker F (idtomor (A := FC C D) r)
      = idtomor (A := FC B D) (ap (functor_compose F) r).
  Proof. destruct r. apply path_nattrans. intro a. reflexivity. Qed.

  Lemma post_whisker_idtomor {B C D : PreCategory} {F G : Functor B C} (r : F = G)
    (K : Functor C D)
    : post_whisker (idtomor (A := FC B C) r) K
      = idtomor (A := FC B D) (ap (fun L => functor_compose L K) r).
  Proof. destruct r. apply path_nattrans. intro a. exact (fmor_id K _). Qed.

  (** When the functors form a set, the components of the morphism of
      any path between two functors are those of [path_functor]. *)
  Lemma idtomor_component_set {C D : PreCategory} `{IsHSet (Functor C D)} {F G : Functor C D}
    (r : F = G) (p : forall a, F a = G a)
    (q : forall a b (f : hom a b),
        cat_comp (fmor F f) (idtomor (p b)) = cat_comp (idtomor (p a)) (fmor G f))
    (a : C)
    : nt_component (idtomor (A := FC C D) r) a = idtomor (p a).
  Proof.
    refine (ap (fun r' => nt_component (idtomor (A := FC C D) r') a)
              (path_ishprop r (path_functor F G p q)) @ _).
    exact (idtomor_path_functor F G p q a).
  Qed.

  Lemma nattrans_assoc_idtomor {B C D E : PreCategory} `{IsHSet (Functor B E)}
    (F : Functor B C) (G : Functor C D) (K : Functor D E)
    : nattrans_assoc F G K = idtomor (A := FC B E) (functor_compose_assoc F G K).
  Proof.
    apply path_nattrans. intro a. symmetry.
    refine (idtomor_component_set (functor_compose_assoc F G K) (fun _ => idpath) _ a).
    intros. exact (id_right _ @ (id_left _)^).
  Qed.

  Lemma nattrans_id_left_inv_idtomor {C D : PreCategory} `{IsHSet (Functor C D)}
    (F : Functor C D)
    : nattrans_id_left_inv F = idtomor (A := FC C D) (functor_compose_id_left F)^.
  Proof.
    apply path_nattrans. intro a. symmetry.
    refine (idtomor_component_set (functor_compose_id_left F)^ (fun _ => idpath) _ a).
    intros. exact (id_right _ @ (id_left _)^).
  Qed.

  Lemma nattrans_id_right_inv_idtomor {C D : PreCategory} `{IsHSet (Functor C D)}
    (F : Functor C D)
    : nattrans_id_right_inv F = idtomor (A := FC C D) (functor_compose_id_right F)^.
  Proof.
    apply path_nattrans. intro a. symmetry.
    refine (idtomor_component_set (functor_compose_id_right F)^ (fun _ => idpath) _ a).
    intros. exact (id_right _ @ (id_left _)^).
  Qed.

End Paths.

Section Cat.

  Context `{Funext} (P : PreCategory -> Type)
    (HF : forall C D : PreCategory, P C -> P D -> IsHSet (Functor C D)).

  Local Notation Cat := (cat_precategory P HF).

  Local Instance ishset_functor_cat (C D : Cat) : IsHSet (Functor C.1 D.1)
    := HF _ _ C.2 D.2.

  (** Each law: both sides are the morphism of a path between functors
      of a set. *)
  Local Ltac pseudofunctor_cat_t :=
    intros;
    rewrite ?idtoiso_mor, ?pre_whisker_idtomor, ?post_whisker_idtomor,
      ?nattrans_assoc_idtomor, ?nattrans_id_left_inv_idtomor, ?nattrans_id_right_inv_idtomor,
      ?nattrans_comp_idtomor;
    apply ap; apply path_ishprop.

  (** * 2. The identity pseudofunctor *)

  Definition pseudofunctor_identity : Pseudofunctor Cat.
  Proof.
    snrefine (@Build_Pseudofunctor _ Cat (fun C => C.1) (fun _ _ F => F)
                (fun s _ e F G => idtoiso (C := functor_precategory s.1 e.1)
                                    (idpath (functor_compose F G)))
                (fun C => idtoiso (C := functor_precategory C.1 C.1)
                            (idpath (functor_identity C.1))) _ _ _);
      pseudofunctor_cat_t.
  Defined. (* data: its value is computed with *)

  Example pseudofunctor_identity_mor (C D : Cat) (F : hom C D)
    : pf_mor pseudofunctor_identity F = F := idpath.

  Example pseudofunctor_identity_comp (C D E : Cat) (F : hom C D) (G : hom D E) (a : C.1)
    : nt_component (iso_mor (pf_comp pseudofunctor_identity F G)) a = cat_id (G (F a))
    := idpath.

  (** * 3. A functor into [Cat] as a pseudofunctor *)

  Definition pseudofunctor_of_functor {C : PreCategory} (F : Functor C Cat) : Pseudofunctor C.
  Proof.
    snrefine (@Build_Pseudofunctor _ C (fun x => (F x).1) (fun _ _ f => fmor F f)
                (fun s _ e f g => idtoiso (C := functor_precategory (F s).1 (F e).1)
                                    (fmor_comp F f g))
                (fun x => idtoiso (C := functor_precategory (F x).1 (F x).1) (fmor_id F x))
                _ _ _);
      pseudofunctor_cat_t.
  Defined. (* data: its value is computed with *)

  Example pseudofunctor_of_functor_mor {C : PreCategory} (F : Functor C Cat) {x y : C}
    (f : hom x y)
    : pf_mor (pseudofunctor_of_functor F) f = fmor F f := idpath.

End Cat.
