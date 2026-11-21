(** Kernels. In a precategory with a zero object, a kernel of
    [f : a -> b] is an arrow [ι : k -> a] with [ι · f = 0] through which
    every [h : w -> a] with [h · f = 0] factors uniquely. The kernel
    arrow is monic; the factorisation [ker_in h] satisfies
    [ker_in h · ι = h] and is the only such map, and factoring [ι]
    itself gives the identity. Two kernels of the same morphism have
    isomorphic objects. The zero object, with its arrow into [a], is a
    kernel of the identity of [a].

    Translated from UniMath CategoryTheory.Limits.Kernels ([isKernel],
    [Kernel], [KernelArrow], [KernelCompZero], [KernelIn],
    [KernelCommutes], [KernelInsEq], [KernelArrowisMonic],
    [KernelEndo_is_identity], [are_inverses_from_Kernel_to_Kernel],
    [iso_from_Kernel_to_Kernel], [KernelOfIdentity]; the module names no
    author) into the Coq-HoTT foundation; the universal property as
    [Contr] of the factorisations. [KernelEndo_is_identity] is stated
    for the factorisation of [ι] itself, as [ker_in_arrow].
    [KernelInComp], factoring a composite, is not ported.

    Contents:
    1. Kernels and their factorisations
    2. Uniqueness up to isomorphism
    3. The kernel of the identity

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.Limits.Kernels; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 579 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Iso ZeroObject MonicEpi.

(** * 1. Kernels and their factorisations *)

Section Kernel.

  Context {C : PreCategory} (Z : ZeroObject C) {a b : C} (f : hom a b).

  Definition IsKernel {k : C} (i : hom k a) : Type
    := (cat_comp i f = zero_arrow Z k b)
       * (forall (w : C) (h : hom w a), cat_comp h f = zero_arrow Z w b
            -> Contr {h' : hom w k & cat_comp h' i = h}).

  Record Kernel := {
    ker_ob : C ;
    ker_arrow : hom ker_ob a ;
    ker_is : IsKernel ker_arrow }.

  Context (K : Kernel).

  Definition ker_comp : cat_comp (ker_arrow K) f = zero_arrow Z (ker_ob K) b := fst (ker_is K).

  Definition ker_in {w : C} (h : hom w a) (p : cat_comp h f = zero_arrow Z w b) : hom w (ker_ob K)
    := (@center _ (snd (ker_is K) w h p)).1.

  Example ker_in_unfold {w : C} (h : hom w a) (p : cat_comp h f = zero_arrow Z w b)
    : ker_in h p = (@center _ (snd (ker_is K) w h p)).1 := idpath.

  Lemma ker_beta {w : C} (h : hom w a) (p : cat_comp h f = zero_arrow Z w b)
    : cat_comp (ker_in h p) (ker_arrow K) = h.
  Proof. exact (@center _ (snd (ker_is K) w h p)).2. Qed.

  Lemma ker_unique {w : C} (h : hom w a) (p : cat_comp h f = zero_arrow Z w b)
    (h' : hom w (ker_ob K)) : cat_comp h' (ker_arrow K) = h -> h' = ker_in h p.
  Proof. intro q. exact (ap pr1 (@path_contr _ (snd (ker_is K) w h p) (h'; q) _)). Qed.

  Lemma ker_vanish {w : C} (g : hom w (ker_ob K))
    : cat_comp (cat_comp g (ker_arrow K)) f = zero_arrow Z w b.
  Proof. exact (assoc' _ _ _ @ ap (cat_comp g) ker_comp @ zero_arrow_comp_r Z g). Qed.

  Theorem ismonic_ker_arrow : IsMonic (ker_arrow K).
  Proof.
    intros w g h p.
    refine (ker_unique _ (ker_vanish g) g idpath @ _).
    exact (ker_unique _ (ker_vanish g) h p^)^.
  Qed.

  Lemma ker_in_arrow : ker_in (ker_arrow K) ker_comp = cat_id (ker_ob K).
  Proof. symmetry. apply ker_unique. exact (id_left _). Qed.

End Kernel.

Arguments ker_ob {C Z a b f} _.
Arguments ker_arrow {C Z a b f} _.
Arguments ker_is {C Z a b f} _.
Arguments ker_comp {C Z a b f} K.
Arguments ker_in {C Z a b f} K {w} h p.
Arguments ker_beta {C Z a b f} K {w} h p.
Arguments ker_unique {C Z a b f} K {w} h p h' _.
Arguments ker_vanish {C Z a b f} K {w} g.
Arguments ker_in_arrow {C Z a b f} K.

(** * 2. Uniqueness up to isomorphism *)

Lemma ker_in_comp {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b} (K K' : Kernel Z f)
  : cat_comp (ker_in K' (ker_arrow K) (ker_comp K)) (ker_in K (ker_arrow K') (ker_comp K'))
    = cat_id (ker_ob K).
Proof.
  refine (_ @ ker_in_arrow K). apply ker_unique.
  refine (assoc' _ _ _ @ ap (cat_comp _) (ker_beta K _ _) @ ker_beta K' _ _).
Qed.

Definition iso_kernel {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Kernel Z f) : Iso (ker_ob K) (ker_ob K')
  := Build_Iso C _ _ (ker_in K' (ker_arrow K) (ker_comp K))
       (Build_IsIso C _ _ _ (ker_in K (ker_arrow K') (ker_comp K')) (ker_in_comp K K') (ker_in_comp K' K)).

Example iso_kernel_mor {C : PreCategory} {Z : ZeroObject C} {a b : C} {f : hom a b}
  (K K' : Kernel Z f) : iso_mor (iso_kernel K K') = ker_in K' (ker_arrow K) (ker_comp K) := idpath.

(** * 3. The kernel of the identity *)

Definition kernel_id {C : PreCategory} (Z : ZeroObject C) (a : C) : Kernel Z (cat_id a).
Proof.
  refine {| ker_ob := zero_ob Z ; ker_arrow := zero_from Z a ; ker_is := (_, _) |}.
  - exact (id_right _ @ (id_left _)^ @ zero_arrow_eq Z _ _).
  - intros w h p. apply (Build_Contr _ (zero_to Z w; (zero_arrow_eq Z _ _ @ p^ @ id_right h))).
    intros [h' q]. apply path_sigma_hprop. exact (zero_to_unique Z _ _).
Defined. (* data: its value is computed with *)

Example kernel_id_ob {C : PreCategory} (Z : ZeroObject C) (a : C)
  : ker_ob (kernel_id Z a) = zero_ob Z := idpath.
