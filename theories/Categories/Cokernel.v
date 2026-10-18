(** Cokernels, dually to kernels. In a precategory with a zero object,
    a cokernel of [f : a -> b] is an arrow [c : b -> q] with
    [f · c = 0] through which every [h : b -> w] with [f · h = 0]
    factors uniquely. The cokernel arrow is epi; the factorisation
    [coker_out h] satisfies [c · coker_out h = h] and is the only such
    map, and factoring [c] itself gives the identity. Two cokernels of
    the same morphism have isomorphic objects. The zero object, with the
    arrow from [a], is a cokernel of the identity of [a].

    Translated from UniMath CategoryTheory.Limits.Cokernels
    ([isCokernel], [Cokernel], [CokernelArrow], [CokernelCompZero],
    [CokernelOut], [CokernelCommutes], [CokernelOutsEq],
    [CokernelArrowisEpi], [CokernelOutComp],
    [iso_from_Cokernel_to_Cokernel]; the module names no author) into
    the Coq-HoTT foundation; the universal property as [Contr] of the
    factorisations.

    Contents:
    1. Cokernels and their factorisations
    2. Uniqueness up to isomorphism
    3. The cokernel of the identity

    Layer: Categories.
    Dependencies: Category, Iso, Terminal, ZeroObject, MonicEpi;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Iso Terminal ZeroObject MonicEpi.

(** * 1. Cokernels and their factorisations *)

Section Cokernel.

  Context {C : PreCategory} (Z : ZeroObject C) {a b : C} (f : hom a b).

  Definition IsCokernel {q : C} (c : hom b q) : Type
    := (cat_comp f c = zero_arrow Z a q)
       * (forall (w : C) (h : hom b w), cat_comp f h = zero_arrow Z a w
            -> Contr {h' : hom q w & cat_comp c h' = h}).

  Record Cokernel := {
    coker_ob : C ;
    coker_arrow : hom b coker_ob ;
    coker_is : IsCokernel coker_arrow }.

  Context (K : Cokernel).

  Definition coker_comp : cat_comp f (coker_arrow K) = zero_arrow Z a (coker_ob K)
    := fst (coker_is K).

  Definition coker_out {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : hom (coker_ob K) w
    := (@center _ (snd (coker_is K) w h p)).1.

  Example coker_out_unfold {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : coker_out h p = (@center _ (snd (coker_is K) w h p)).1 := idpath.

  Lemma coker_beta {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    : cat_comp (coker_arrow K) (coker_out h p) = h.
  Proof. exact (@center _ (snd (coker_is K) w h p)).2. Qed.

  Lemma coker_unique {w : C} (h : hom b w) (p : cat_comp f h = zero_arrow Z a w)
    (h' : hom (coker_ob K) w) : cat_comp (coker_arrow K) h' = h -> h' = coker_out h p.
  Proof. intro q. exact (ap pr1 (@path_contr _ (snd (coker_is K) w h p) (h'; q) _)). Qed.

  Lemma coker_vanish {w : C} (g : hom (coker_ob K) w)
    : cat_comp f (cat_comp (coker_arrow K) g) = zero_arrow Z a w.
  Proof.
    exact (assoc _ _ _ @ ap (fun v => cat_comp v g) coker_comp @ zero_arrow_comp_l Z g).
  Qed.

  Theorem isepi_coker_arrow : IsEpi (coker_arrow K).
  Proof.
    intros w g h p.
    refine (coker_unique _ (coker_vanish g) g idpath @ _).
    exact (coker_unique _ (coker_vanish g) h p^)^.
  Qed.

  Lemma coker_out_arrow : coker_out (coker_arrow K) coker_comp = cat_id (coker_ob K).
  Proof. symmetry. apply coker_unique. exact (id_right _). Qed.

End Cokernel.

Arguments coker_ob {C Z a b f} _.
Arguments coker_arrow {C Z a b f} _.
Arguments coker_is {C Z a b f} _.
Arguments coker_comp {C Z a b f} K.
Arguments coker_out {C Z a b f} K {w} h p.
Arguments coker_beta {C Z a b f} K {w} h p.
Arguments coker_unique {C Z a b f} K {w} h p h' _.
Arguments coker_vanish {C Z a b f} K {w} g.
Arguments coker_out_arrow {C Z a b f} K.

(** * 2. Uniqueness up to isomorphism *)

Lemma coker_out_comp {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f)
  : cat_comp (coker_out K (coker_arrow K') (coker_comp K')) (coker_out K' (coker_arrow K) (coker_comp K))
    = cat_id (coker_ob K).
Proof.
  refine (_ @ coker_out_arrow K). apply coker_unique.
  exact (assoc _ _ _ @ ap (fun v => cat_comp v _) (coker_beta K _ _) @ coker_beta K' _ _).
Qed.

Definition iso_cokernel {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f) : Iso (coker_ob K) (coker_ob K')
  := Build_Iso C _ _ (coker_out K (coker_arrow K') (coker_comp K'))
       (Build_IsIso C _ _ _ (coker_out K' (coker_arrow K) (coker_comp K))
          (coker_out_comp K K') (coker_out_comp K' K)).

Example iso_cokernel_mor {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Cokernel Z f) : iso_mor (iso_cokernel K K') = coker_out K (coker_arrow K') (coker_comp K')
  := idpath.

(** * 3. The cokernel of the identity *)

Definition cokernel_id {C : PreCategory} (Z : ZeroObject C) (a : C) : Cokernel Z (cat_id a).
Proof.
  refine {| coker_ob := zero_ob Z ; coker_arrow := zero_to Z a ; coker_is := (_, _) |}.
  - exact (id_left _ @ (id_right _)^ @ zero_arrow_eq Z _ _).
  - intros w h p. apply (Build_Contr _ (zero_from Z w; (zero_arrow_eq Z _ _ @ p^ @ id_left h))).
    intros [h' q]. apply path_sigma_hprop. exact (zero_from_unique Z _ _).
Defined.

Example cokernel_id_ob {C : PreCategory} (Z : ZeroObject C) (a : C)
  : coker_ob (cokernel_id Z a) = zero_ob Z := idpath.
