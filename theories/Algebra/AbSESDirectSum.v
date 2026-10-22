(** The direct sum of short exact sequences of abelian groups. The
    biproduct of two exact pairs of homomorphisms is exact, so two short
    exact sequences [A -> E -> B] and [A' -> F -> B'] give the sequence
    [A × A' -> E × F -> B × B']. Morphisms of sequences give a morphism
    of their direct sums; every sequence maps to its direct sum with
    itself by the diagonals, and back by the codiagonals; and the swap
    and the twist of biproducts are morphisms of direct sums.

    Re-proved from Coq-HoTT Algebra.AbSES.DirectSum ([ab_biprod_exact],
    [abses_direct_sum], [functor_abses_directsum], [abses_diagonal],
    [abses_codiagonal], [abses_swap_morphism],
    [abses_twist_directsum]). Exactness is [GroupExact.IsGroupExact],
    and needs no Funext.

    Contents:
    1. Biproducts of exact pairs
    2. The direct sum
    3. Morphisms of direct sums

    Layer: Algebra.
    Dependencies: GroupHom, KernelImage, GroupExact, Biproduct,
    BiprodFunctor, AbSES, AbSESMorphism; Hierarchy Operations,
    Notations, Monoid, Group, AlgebraStructures; HoTT Basics, Types,
    Truncations.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom KernelImage GroupExact Biproduct BiprodFunctor
  AbSES AbSESMorphism.

(** * 1. Biproducts of exact pairs *)

Lemma isgroupexact_functor_prod {A E B X F Y : AbGroup}
  (i : A -> E) (p : E -> B) (j : X -> F) (q : F -> Y)
  `{!IsGroupHom (abgroup_op A) (abgroup_op E) i} `{!IsGroupHom (abgroup_op E) (abgroup_op B) p}
  `{!IsGroupHom (abgroup_op X) (abgroup_op F) j} `{!IsGroupHom (abgroup_op F) (abgroup_op Y) q}
  (ex0 : IsGroupExact (eC := abgroup_unit B) i p)
  (ex1 : IsGroupExact (eC := abgroup_unit Y) j q)
  : IsGroupExact (eC := abgroup_unit (abgroup_biprod B Y)) (functor_prod i j) (functor_prod p q).
Proof.
  snapply Build_IsGroupExact.
  - intros [a x]. exact (path_prod' (exact_complex _ _ ex0 a) (exact_complex _ _ ex1 x)).
  - intros [e f] k.
    pose proof (exact_kernel_image _ _ ex0 e (ap fst k)) as a.
    pose proof (exact_kernel_image _ _ ex1 f (ap snd k)) as x.
    strip_truncations.
    exact (tr ((a.1, x.1); path_prod' a.2 x.2)).
Defined. (* data: an exactness proof, read by abses_direct_sum *)

(** * 2. The direct sum *)

Global Instance isabses_functor_prod {A E B X F Y : AbGroup}
  (i : A -> E) (p : E -> B) (j : X -> F) (q : F -> Y)
  `{!IsAbSES i p} `{!IsAbSES j q}
  : IsAbSES (A := abgroup_biprod A X) (E := abgroup_biprod E F) (B := abgroup_biprod B Y)
      (functor_prod i j) (functor_prod p q).
Proof.
  snapply Build_IsAbSES.
  1-4: exact _.
  exact (isgroupexact_functor_prod i p j q (isexact_abses i p) (isexact_abses j q)).
Defined. (* data: the class fields, read by abses_direct_sum *)

(** The pointwise direct sum [A × A' -> E × F -> B × B']. *)
Definition abses_direct_sum {B A B' A' : AbGroup} (E : AbSES B A) (F : AbSES B' A')
  : AbSES (abgroup_biprod B B') (abgroup_biprod A A')
  := Build_AbSES (B := abgroup_biprod B B') (A := abgroup_biprod A A') (abgroup_biprod E F)
       (functor_prod (abses_inclusion E) (abses_inclusion F))
       (functor_prod (abses_projection E) (abses_projection F)).

Example abses_direct_sum_inclusion {B A B' A' : AbGroup} (E : AbSES B A) (F : AbSES B' A')
  (a : A) (a' : A')
  : abses_inclusion (abses_direct_sum E F) (a, a') = (abses_inclusion E a, abses_inclusion F a')
  := idpath.

(** * 3. Morphisms of direct sums *)

(** Morphisms [E -> E'] and [F -> F'] give a morphism of the direct
    sums. *)
Definition functor_abses_directsum {A A' B B' C C' D D' : AbGroup}
  {E : AbSES B A} {E' : AbSES B' A'} {F : AbSES D C} {F' : AbSES D' C'}
  (f : AbSESMorphism E E') (g : AbSESMorphism F F')
  : AbSESMorphism (abses_direct_sum E F) (abses_direct_sum E' F')
  := Build_AbSESMorphism (E := abses_direct_sum E F) (F := abses_direct_sum E' F')
       (functor_prod (component1 f) (component1 g))
       (functor_prod (component2 f) (component2 g))
       (functor_prod (component3 f) (component3 g))
       (fun x => path_prod' (left_square f (fst x)) (left_square g (snd x)))
       (fun x => path_prod' (right_square f (fst x)) (right_square g (snd x))).

Example functor_abses_directsum_component2 {A A' B B' C C' D D' : AbGroup}
  {E : AbSES B A} {E' : AbSES B' A'} {F : AbSES D C} {F' : AbSES D' C'}
  (f : AbSESMorphism E E') (g : AbSESMorphism F F') (e : E) (x : F)
  : component2 (functor_abses_directsum f g) (e, x) = (component2 f e, component2 g x)
  := idpath.

(** Each component the diagonal. *)
Definition abses_diagonal {A B : AbGroup} (E : AbSES B A)
  : AbSESMorphism E (abses_direct_sum E E)
  := Build_AbSESMorphism (F := abses_direct_sum E E) ab_diagonal ab_diagonal ab_diagonal (fun _ => idpath) (fun _ => idpath).

Example abses_diagonal_component2 {A B : AbGroup} (E : AbSES B A) (e : E)
  : component2 (abses_diagonal E) e = (e, e)
  := idpath.

(** Each component the codiagonal. *)
Definition abses_codiagonal {A B : AbGroup} (E : AbSES B A)
  : AbSESMorphism (abses_direct_sum E E) E
  := Build_AbSESMorphism (E := abses_direct_sum E E) ab_codiagonal ab_codiagonal ab_codiagonal
       (fun x => grouphom_op (abses_inclusion E) (fst x) (snd x))
       (fun x => grouphom_op (abses_projection E) (fst x) (snd x)).

Example abses_codiagonal_component2 {A B : AbGroup} (E : AbSES B A) (e e' : E)
  : component2 (abses_codiagonal E) (e, e') = abgroup_op E e e'
  := idpath.

Definition abses_swap_morphism {A A' B B' : AbGroup} (E : AbSES B A) (F : AbSES B' A')
  : AbSESMorphism (abses_direct_sum E F) (abses_direct_sum F E)
  := Build_AbSESMorphism (E := abses_direct_sum E F) (F := abses_direct_sum F E) biprod_swap biprod_swap biprod_swap (fun _ => idpath) (fun _ => idpath).

Example abses_swap_morphism_component1 {A A' B B' : AbGroup} (E : AbSES B A)
  (F : AbSES B' A') (a : A) (a' : A')
  : component1 (abses_swap_morphism E F) (a, a') = (a', a)
  := idpath.

(** [(E ⊕ F) ⊕ G -> (G ⊕ F) ⊕ E]. *)
Definition abses_twist_directsum {A B : AbGroup} (E F G : AbSES B A)
  : AbSESMorphism (abses_direct_sum (abses_direct_sum E F) G)
      (abses_direct_sum (abses_direct_sum G F) E)
  := Build_AbSESMorphism (E := abses_direct_sum (abses_direct_sum E F) G)
       (F := abses_direct_sum (abses_direct_sum G F) E) biprod_twist biprod_twist biprod_twist (fun _ => idpath) (fun _ => idpath).

Example abses_twist_directsum_component3 {A B : AbGroup} (E F G : AbSES B A) (b b' b'' : B)
  : component3 (abses_twist_directsum E F G) ((b, b'), b'') = ((b'', b'), b)
  := idpath.
