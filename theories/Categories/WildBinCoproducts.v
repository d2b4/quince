(** Binary coproducts in a wild 1-category, as binary products in the
    opposite: the injections, the copairing with its beta and eta laws,
    a builder, the binary coproduct as a 1-bifunctor, binary
    coproducts in [A] as binary products in [wild_op A] and back, the
    swap and its equivalence, the codiagonal, copairing against the
    bifunctor's actions, the binary coproducts of [Type], and the map
    from a binary coproduct to a binary product in a pointed wild
    category.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [cat_bincoprod_rec f g $o cat_inl] is
    [cat_comp cat_inl (cat_bincoprod_rec f g)] here.

    Re-proved from Coq-HoTT WildCat.Coproducts ([BinaryCoproduct],
    [cat_bincoprod'], [cat_inl], [cat_inr], [HasBinaryCoproducts],
    [hasbinarycoproducts_hascoproductsbool], [Build_BinaryCoproduct],
    [cat_bincoprod_rec], [cat_bincoprod_beta_inl],
    [cat_bincoprod_beta_inr], [cat_bincoprod_eta],
    [cat_bincoprod_eta_in], [cat_bincoprod_rec_eta], [cat_bincoprod],
    the functors in each variable, [is0bifunctor_cat_bincoprod],
    [is1bifunctor_cat_bincoprod], [hasbinarycoproducts_op_hasbinaryproducts]
    and its three companions, [cat_bincoprod_swap],
    [cate_bincoprod_swap], [cat_bincoprod_codiag],
    [cat_bincoprod_fmap01_rec], [cat_bincoprod_fmap10_rec],
    [cat_bincoprod_fmap11_rec], [cat_bincoprod_swap_rec],
    [hasbinarycoproducts_type], [cat_bincoprod_binprod]; the module
    names no author). The associator and the cocartesian monoidal
    structure wait on section 7's wild categories (e2b).

    Contents:
    1. Binary coproducts
    2. The binary coproduct bifunctor and duality
    3. Swap, codiagonal and copairing against the actions
    4. Binary coproducts in Type, and coproducts to products

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildOpposite,
    WildConstructions, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildUniverse, WildPointed, WildProducts,
    WildBinProducts, WildBinProductsFunctor, WildBinProductsSym,
    WildCoproducts; HoTT Basics,
    Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildOpposite WildConstructions
  WildEquiv WildEquivInstances WildBifunctor WildBifunctorCompose WildUniverse
  WildPointed WildProducts WildBinProducts WildBinProductsFunctor WildBinProductsSym
  WildCoproducts.

Local Open Scope wild_scope.

(** * 1. Binary coproducts *)

Class BinaryCoproduct {A : Type} `{Is1Cat A} (x y : A)
  := prod_co_bincoprod : BinaryProduct (A := wild_op A) x y.
Existing Instance prod_co_bincoprod.

Definition cat_bincoprod' {A : Type} `{Is1Cat A} (x y : A) `{!BinaryCoproduct x y} : A
  := cat_binprod' (A := wild_op A) x y.

Definition cat_inl {A : Type} `{Is1Cat A} {x y : A} `{!BinaryCoproduct x y}
  : hom x (cat_bincoprod' x y)
  := cat_pr1 (A := wild_op A) (x := x) (y := y).

Definition cat_inr {A : Type} `{Is1Cat A} {x y : A} `{!BinaryCoproduct x y}
  : hom y (cat_bincoprod' x y)
  := cat_pr2 (A := wild_op A) (x := x) (y := y).

Class HasBinaryCoproducts (A : Type) `{Is1Cat A}
  := binary_coproducts : forall x y : A, BinaryCoproduct x y.
Existing Instance binary_coproducts.

Global Instance hasbinarycoproducts_hascoproductsbool {A : Type} `{HasCoproducts Bool A}
  : HasBinaryCoproducts A
  := fun x y => has_coproducts (Bool_rec A x y).

Definition Build_BinaryCoproduct {A : Type} `{Is1Cat A} {x y : A}
  (cat_coprod : A) (cat_inl : hom x cat_coprod) (cat_inr : hom y cat_coprod)
  (cat_coprod_rec : forall z : A, hom x z -> hom y z -> hom cat_coprod z)
  (cat_coprod_beta_inl : forall (z : A) (f : hom x z) (g : hom y z),
    cat_comp cat_inl (cat_coprod_rec z f g) $== f)
  (cat_coprod_beta_inr : forall (z : A) (f : hom x z) (g : hom y z),
    cat_comp cat_inr (cat_coprod_rec z f g) $== g)
  (cat_coprod_in_eta : forall (z : A) (f g : hom cat_coprod z),
    cat_comp cat_inl f $== cat_comp cat_inl g ->
    cat_comp cat_inr f $== cat_comp cat_inr g -> f $== g)
  : BinaryCoproduct x y
  := Build_BinaryProduct (A := wild_op A) (cat_coprod : wild_op A) cat_inl cat_inr
       cat_coprod_rec cat_coprod_beta_inl cat_coprod_beta_inr cat_coprod_in_eta.

Section Lemmata.

  Context {A : Type} `{Is1Cat A} {x y z : A} `{!BinaryCoproduct x y}.

  Definition cat_bincoprod_rec (f : hom x z) (g : hom y z) : hom (cat_bincoprod' x y) z
    := cat_binprod_corec (A := wild_op A) (x := x) (y := y) (z := z) f g.

  Definition cat_bincoprod_beta_inl (f : hom x z) (g : hom y z)
    : cat_comp cat_inl (cat_bincoprod_rec f g) $== f
    := cat_binprod_beta_pr1 (A := wild_op A) (x := x) (y := y) (z := z) f g.

  Definition cat_bincoprod_beta_inr (f : hom x z) (g : hom y z)
    : cat_comp cat_inr (cat_bincoprod_rec f g) $== g
    := cat_binprod_beta_pr2 (A := wild_op A) (x := x) (y := y) (z := z) f g.

  Definition cat_bincoprod_eta (f : hom (cat_bincoprod' x y) z)
    : cat_bincoprod_rec (cat_comp cat_inl f) (cat_comp cat_inr f) $== f
    := cat_binprod_eta (A := wild_op A) (x := x) (y := y) (z := z) f.

  Definition cat_bincoprod_eta_in {f g : hom (cat_bincoprod' x y) z}
    (p : cat_comp cat_inl f $== cat_comp cat_inl g)
    (q : cat_comp cat_inr f $== cat_comp cat_inr g)
    : f $== g
    := cat_binprod_eta_pr (A := wild_op A) (x := x) (y := y) (z := z) f g p q.

  Definition cat_bincoprod_rec_eta {f f' : hom x z} {g g' : hom y z}
    (p : f $== f') (q : g $== g')
    : cat_bincoprod_rec f g $== cat_bincoprod_rec f' g'
    := cat_binprod_corec_eta (A := wild_op A) (x := x) (y := y) (z := z) f f' g g' p q.

End Lemmata.

Definition cat_bincoprod {A : Type} `{HasBinaryCoproducts A} (x y : A) : A
  := cat_bincoprod' x y.

(** * 2. The binary coproduct bifunctor and duality *)

Definition hasbinaryproducts_op_hasbinarycoproducts {A : Type}
  `{hbc : HasBinaryCoproducts A}
  : HasBinaryProducts (wild_op A)
  := hbc.

Definition hasbinarycoproducts_op_hasbinaryproducts {A : Type}
  `{hbp : HasBinaryProducts A}
  : HasBinaryCoproducts (wild_op A)
  := hbp.

Definition hasbinarycoproducts_hasbinaryproducts_op {A : Type}
  `{Is1Cat A} {hbp : HasBinaryProducts (wild_op A)}
  : HasBinaryCoproducts A
  := hbp.

Definition hasbinaryproducts_hasbinarycoproducts_op {A : Type}
  `{Is1Cat A} {hbc : HasBinaryCoproducts (wild_op A)}
  : HasBinaryProducts A
  := hbc.

Global Instance is0bifunctor_cat_bincoprod {A : Type} `{HasBinaryCoproducts A}
  : Is0Bifunctor (fun x y : A => cat_bincoprod x y)
  := is0bifunctor_op' (A := A) (B := A) (C := A)
       (fun x y : wild_op A => cat_binprod x y)
       (Is0Bifunctor0 := @is0bifunctor_cat_binprod (wild_op A) _ _ _ _ _
          hasbinaryproducts_op_hasbinarycoproducts).

Global Instance is1bifunctor_cat_bincoprod {A : Type} `{HasBinaryCoproducts A}
  : Is1Bifunctor (fun x y : A => cat_bincoprod x y)
  := is1bifunctor_op' (A := A) (B := A) (C := A)
       (fun x y : wild_op A => cat_binprod x y)
       (Is0Bifunctor0 := @is0bifunctor_cat_binprod (wild_op A) _ _ _ _ _
          hasbinaryproducts_op_hasbinarycoproducts)
       (Is1Bifunctor0 := @is1bifunctor_cat_binprod (wild_op A) _ _ _ _ _
          hasbinaryproducts_op_hasbinarycoproducts).

Global Instance is0functor_cat_bincoprod_l {A : Type} `{HasBinaryCoproducts A} (y : A)
  : Is0Functor (fun x => cat_bincoprod x y)
  := is0functor10_bifunctor (fun x y => cat_bincoprod x y) y.

Global Instance is1functor_cat_bincoprod_l {A : Type} `{HasBinaryCoproducts A} (y : A)
  : Is1Functor (fun x => cat_bincoprod x y)
  := is1functor10_bifunctor (fun x y => cat_bincoprod x y) y.

Global Instance is0functor_cat_bincoprod_r {A : Type} `{HasBinaryCoproducts A} (x : A)
  : Is0Functor (fun y => cat_bincoprod x y)
  := is0functor01_bifunctor (fun x y => cat_bincoprod x y) x.

Global Instance is1functor_cat_bincoprod_r {A : Type} `{HasBinaryCoproducts A} (x : A)
  : Is1Functor (fun y => cat_bincoprod x y)
  := is1functor01_bifunctor (fun x y => cat_bincoprod x y) x.

(** * 3. Swap, codiagonal and copairing against the actions *)

Definition cat_bincoprod_swap {A : Type} `{HasBinaryCoproducts A} (x y : A)
  : hom (cat_bincoprod x y) (cat_bincoprod y x)
  := cat_bincoprod_rec cat_inr cat_inl.

Definition cate_bincoprod_swap {A : Type} `{HasEquivs A} `{!HasBinaryCoproducts A}
  (x y : A)
  : cat_bincoprod x y $<~> cat_bincoprod y x
  := @cate_binprod_swap (wild_op A) _ _ _ _ _ _
       hasbinaryproducts_op_hasbinarycoproducts y x.

Definition cat_bincoprod_codiag {A : Type} `{Is1Cat A} (x : A) `{!BinaryCoproduct x x}
  : hom (cat_bincoprod' x x) x
  := cat_binprod_diag (A := wild_op A) x.

Section Actions.

  Context {A : Type} `{HasBinaryCoproducts A}.

  Definition cat_bincoprod_fmap01_rec {w x y z : A}
    (f : hom z w) (g : hom y x) (h : hom x w)
    : cat_comp (fmap01 (fun x y => cat_bincoprod x y) z g) (cat_bincoprod_rec f h)
      $== cat_bincoprod_rec f (cat_comp g h)
    := @cat_binprod_fmap01_corec (wild_op A) _ _ _ _ _
         hasbinaryproducts_op_hasbinarycoproducts w x y z f g h.

  Definition cat_bincoprod_fmap10_rec {w x y z : A}
    (f : hom y x) (g : hom x w) (h : hom z w)
    : cat_comp (fmap10 (fun x y => cat_bincoprod x y) f z) (cat_bincoprod_rec g h)
      $== cat_bincoprod_rec (cat_comp f g) h
    := @cat_binprod_fmap10_corec (wild_op A) _ _ _ _ _
         hasbinaryproducts_op_hasbinarycoproducts w x y z f g h.

  Definition cat_bincoprod_fmap11_rec {v w x y z : A}
    (f : hom y w) (g : hom z x) (h : hom w v) (i : hom x v)
    : cat_comp (fmap11 (fun x y => cat_bincoprod x y) f g) (cat_bincoprod_rec h i)
      $== cat_bincoprod_rec (cat_comp f h) (cat_comp g i)
    := @cat_binprod_fmap11_corec (wild_op A) _ _ _ _ _
         hasbinaryproducts_op_hasbinarycoproducts v w x y z f g h i.

  Definition cat_bincoprod_swap_rec {a b c : A} (f : hom a c) (g : hom b c)
    : cat_comp (cat_bincoprod_swap b a) (cat_bincoprod_rec f g) $== cat_bincoprod_rec g f
    := cat_bincoprod_eta_in
         (cat_assoc _ _ _ $@ (cat_bincoprod_beta_inl _ _ $@R _)
            $@ cat_bincoprod_beta_inr _ _ $@ (cat_bincoprod_beta_inl _ _)^$)
         (cat_assoc _ _ _ $@ (cat_bincoprod_beta_inr _ _ $@R _)
            $@ cat_bincoprod_beta_inl _ _ $@ (cat_bincoprod_beta_inr _ _)^$).

End Actions.

(** * 4. Binary coproducts in Type, and coproducts to products *)

Global Instance hasbinarycoproducts_type : HasBinaryCoproducts Type
  := hasbinarycoproducts_hascoproductsbool.

Example cat_inl_type (X Y : Type) (x : X)
  : (cat_inl (A := Type) (x := X) (y := Y) : X -> cat_bincoprod X Y) x = (true; x)
  := idpath.

Definition cat_bincoprod_binprod {A : Type} `{Is1Cat A} `{!IsPointedCat A}
  (x y : A) `{!BinaryCoproduct x y, !BinaryProduct x y}
  : hom (cat_bincoprod' x y) (cat_binprod' x y)
  := cat_coprod_prod (Bool_rec A x y).
