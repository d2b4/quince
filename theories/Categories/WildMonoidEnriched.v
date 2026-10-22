(** The monoid of maps into a monoid object of a cartesian wild
    1-category, and the preservation of monoid objects by lax monoidal
    functors. Given binary products, a terminal object [I] and a monoid
    object [y], the maps [x $-> y] form a monoid under [f * g =
    (f, g) ; m] with unit [! ; u], and a commutative one when [y] is
    commutative; the laws hold up to 2-cells, which [path_mor] turns
    into paths when [A] has morphism extensionality and set-valued
    homs. The first use of the cartesian monoidal structure of
    Section 7's wild categories (e2b); Section 7's (e3).

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT Algebra.Categorical.MonoidObject
    ([sgop_hom], here [mo_hom_mult]; [monunit_hom], here [mo_hom_unit];
    [associative_hom], [leftidentity_hom], [rightidentity_hom], here
    [mo_hom_mult_assoc], [mo_hom_mult_unit_l], [mo_hom_mult_unit_r];
    [ismonoid_hom]; [commutative_hom], here [mo_hom_mult_comm];
    [iscommutativemonoid_hom]; [mo_preserved]; the module names no
    author). Coq-HoTT's monoid structure is local, in its
    operational-class hierarchy; here it is a global instance of
    [Hierarchy.Monoid]'s [IsMonoid].

    Contents:
    1. The monoid of maps into a monoid object
    2. The commutative case
    3. Lax monoidal functors preserve monoid objects
    4. Examples

    Layer: Categories.
    Dependencies: Hierarchy Monoid; Categories Category, WildCore,
    WildStrong, WildInitialTerminal, WildOpposite, WildEquiv,
    WildEquivInstances, WildBifunctor, WildBifunctorCompose,
    WildNatTrans, WildNatEquiv, WildMonoidal, WildMonoidalCoherence,
    WildProducts, WildBinProducts, WildBinProductsFunctor,
    WildBinProductsSym, WildBinProductsAssoc, WildBinProductsMonoidal,
    WildMonoidObject, WildUniverse; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Monoid.
From Quince.Categories Require Import Category WildCore WildInitialTerminal WildStrong
  WildOpposite WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans
  WildNatEquiv WildMonoidal WildMonoidalCoherence WildProducts WildBinProducts
  WildBinProductsFunctor WildBinProductsSym WildBinProductsAssoc WildBinProductsMonoidal
  WildMonoidObject WildUniverse.

Local Open Scope wild_scope.

(** * 1. The monoid of maps into a monoid object *)

Section MonoidEnriched.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}
    (I : A) `{!IsWildTerminal I} {x y : A}
    `{!HasMorExt A} `{forall a b : A, IsHSet (a $-> b)}.

  Local Notation F := (fun a b : A => cat_binprod a b).

  Context `{!IsMonoidObject F I y}.

  Definition mo_hom_mult (f g : x $-> y) : x $-> y
    := cat_comp (cat_binprod_corec f g) (mo_mult F).

  Definition mo_hom_unit : x $-> y := cat_comp (mor_terminal x I) (mo_unit F).

  Definition mo_hom_mult_assoc (f g h : x $-> y)
    : mo_hom_mult f (mo_hom_mult g h) $== mo_hom_mult (mo_hom_mult f g) h.
  Proof.
    unfold mo_hom_mult.
    refine (((cat_binprod_fmap01_corec _ _ _)^$ $@R _) $@ cat_assoc_opp _ _ _
            $@ (_ $@L (mo_assoc F)^$) $@ _).
    exact (cat_assoc _ _ _ $@ (cat_binprod_associator_corec _ _ _ $@R _) $@ cat_assoc _ _ _
           $@ (cat_binprod_fmap10_corec _ _ _ $@R _)).
  Defined. (* data: a 2-cell, computed with *)

  Definition mo_hom_mult_unit_l (f : x $-> y) : mo_hom_mult mo_hom_unit f $== f.
  Proof.
    unfold mo_hom_mult, mo_hom_unit.
    refine (((cat_binprod_fmap10_corec _ _ _)^$ $@R _) $@ cat_assoc_opp _ _ _
            $@ (_ $@L mo_left_unit F) $@ _).
    refine ((_ $@L (cate_buildequiv_fun _ $@ (_ $@L cate_buildequiv_fun _))) $@ _).
    exact (cat_assoc _ _ _ $@ (cat_binprod_swap_corec _ _ $@R _) $@ cat_binprod_beta_pr1 _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition mo_hom_mult_unit_r (f : x $-> y) : mo_hom_mult f mo_hom_unit $== f.
  Proof.
    unfold mo_hom_mult, mo_hom_unit.
    refine (((cat_binprod_fmap01_corec _ _ _)^$ $@R _) $@ cat_assoc_opp _ _ _
            $@ (_ $@L mo_right_unit F) $@ _).
    exact ((_ $@L cate_buildequiv_fun _) $@ cat_binprod_beta_pr1 _ _).
  Defined. (* data: a 2-cell, computed with *)

  Global Instance ismonoid_hom : IsMonoid mo_hom_mult mo_hom_unit.
  Proof.
    snapply Build_IsMonoid.
    - snapply Build_IsSemiGroup.
      + exact _.
      + intros f g h; exact (path_mor (mo_hom_mult_assoc f g h)).
    - intro f; exact (path_mor (mo_hom_mult_unit_l f)).
    - intro f; exact (path_mor (mo_hom_mult_unit_r f)).
  Defined. (* data: a monoid structure, computed with *)

End MonoidEnriched.

(** * 2. The commutative case *)

Section CommutativeMonoidEnriched.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}
    (I : A) `{!IsWildTerminal I} {x y : A}
    `{!HasMorExt A} `{forall a b : A, IsHSet (a $-> b)}.

  Local Notation F := (fun a b : A => cat_binprod a b).

  Context `{!IsCommutativeMonoidObject F I y}.

  Definition mo_hom_mult_comm (f g : x $-> y) : mo_hom_mult I f g $== mo_hom_mult I g f.
  Proof.
    unfold mo_hom_mult.
    exact ((_ $@L (cmo_comm F)^$) $@ cat_assoc _ _ _ $@ (cat_binprod_swap_corec f g $@R _)).
  Defined. (* data: a 2-cell, computed with *)

  Global Instance iscommutativemonoid_hom
    : IsCommutativeMonoid (mo_hom_mult I (x := x)) (mo_hom_unit I).
  Proof.
    snapply Build_IsCommutativeMonoid.
    - exact _.
    - intros f g; exact (path_mor (mo_hom_mult_comm f g)).
  Defined. (* data: a commutative monoid structure, computed with *)

End CommutativeMonoidEnriched.

(** * 3. Lax monoidal functors preserve monoid objects *)

(** A 2-cell from a composite to its right-bracketed form. *)
Local Ltac rassoc t :=
  lazymatch t with
  | cat_comp (cat_comp ?f ?g) ?h =>
      let cell__ := rassoc (cat_comp f (cat_comp g h)) in
      uconstr:(cat_assoc_opp f g h $@ cell__)
  | cat_comp ?f ?g => let cell__ := rassoc g in uconstr:(f $@L cell__)
  | _ => uconstr:(cat_id t)
  end.

Local Ltac rassoc_goal :=
  lazymatch goal with
  | |- hom ?L ?R => let l__ := rassoc L in let r__ := rassoc R in refine (l__ $@ _ $@ r__^$)
  end.

(** The image of a monoid object multiplies by [phi ; G m] and has unit
    [epsilon ; G u]; each law is the image of the monoid's, moved past
    the functor's structure maps by their naturality and coherence. *)
Definition mo_preserved {A B : Type} {tensorA : A -> A -> A} {tensorB : B -> B -> B}
  {IA : A} {IB : B} (G : A -> B) `{IsMonoidalFunctor A B tensorA tensorB IA IB G} (x : A)
  : IsMonoidObject tensorA IA x -> IsMonoidObject tensorB IB (G x).
Proof.
  intros M.
  snapply Build_IsMonoidObject.
  - exact (cat_comp (fmap_tensor G (x, x)) (fmap G (mo_mult tensorA))).
  - exact (cat_comp fmap_unit (fmap G (mo_unit tensorA))).
  - refine ((_ $@L ((fmap10_comp tensorB _ _ _) $@R _)) $@ _
            $@ ((fmap01_comp tensorB _ _ _)^$ $@R _)).
    rassoc_goal.
    refine ((_ $@L (_ $@L (cat_assoc _ _ _ $@ (fmap_tensor_nat_l G (mo_mult tensorA) x $@R _))))
            $@ _
            $@ (_ $@L (cat_assoc _ _ _ $@ (fmap_tensor_nat_r G x (mo_mult tensorA) $@R _)))^$).
    rassoc_goal; cbn [fst snd].
    pose (t := fmap_tensor_assoc (F := G) x x x).
    refine ((_ $@L cat_assoc _ _ _) $@ cat_assoc _ _ _ $@ (t^$ $@R _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L (cat_assoc_opp _ _ _ $@ (_ $@L _)))).
    exact ((_ $@L (fmap_comp G _ _)^$) $@ (fmap_comp G _ _)^$ $@ fmap2 G (mo_assoc tensorA)
           $@ fmap_comp G _ _).
  - refine (((fmap10_comp tensorB _ _ _) $@R _) $@ _
            $@ (fmap_tensor_left_unitor (F := G) x)^$).
    rassoc_goal.
    refine ((_ $@L (cat_assoc _ _ _ $@ (fmap_tensor_nat_l G (mo_unit tensorA) x $@R _))) $@ _).
    rassoc_goal; cbn [fst snd].
    exact (_ $@L (_ $@L ((fmap_comp G _ _)^$ $@ fmap2 G (mo_left_unit tensorA)))).
  - refine (((fmap01_comp tensorB _ _ _) $@R _) $@ _
            $@ (fmap_tensor_right_unitor (F := G) x)^$).
    rassoc_goal.
    refine ((_ $@L (cat_assoc _ _ _ $@ (fmap_tensor_nat_r G x (mo_unit tensorA) $@R _))) $@ _).
    rassoc_goal; cbn [fst snd].
    exact (_ $@L (_ $@L ((fmap_comp G _ _)^$ $@ fmap2 G (mo_right_unit tensorA)))).
Defined. (* data: a monoid object structure, computed with *)

(** * 4. Examples *)

(** Booleans under conjunction are a monoid object of [Type], and the
    multiplication of maps into them is pointwise conjunction. *)
Local Instance ismonoidobject_bool_andb
  : IsMonoidObject (A := Type) (fun a b : Type => cat_binprod a b) Unit Bool.
Proof.
  snapply Build_IsMonoidObject.
  - exact (fun p : Bool * Bool => andb (fst p) (snd p)).
  - exact (fun _ => true).
  - intros [a [b c]]; destruct a, b, c; reflexivity.
  - intros [[] b]; reflexivity.
  - intros [b []]; destruct b; reflexivity.
Defined. (* data: a monoid object, computed with *)

Example mo_hom_mult_bool (X : Type) (f g : X -> Bool) (t : X)
  : mo_hom_mult (A := Type) Unit (x := X) f g t = andb (f t) (g t).
Proof. reflexivity. Qed.

Example mo_preserved_mult {A B : Type} {tensorA : A -> A -> A} {tensorB : B -> B -> B}
  {IA : A} {IB : B} (G : A -> B) `{IsMonoidalFunctor A B tensorA tensorB IA IB G} (x : A)
  (M : IsMonoidObject tensorA IA x)
  : mo_mult tensorB (IsMonoidObject := mo_preserved G x M)
    = cat_comp (fmap_tensor G (x, x)) (fmap G (mo_mult tensorA))
  := idpath.
