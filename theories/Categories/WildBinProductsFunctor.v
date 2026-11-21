(** The binary product of a wild 1-category with binary products as a
    1-bifunctor, the product functor after [Bool_rec], with its
    functors in each variable; the pairing as a 0-functor in each
    argument; and the bifunctor's actions against the projections and
    against the pairing.

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Products
    ([is0bifunctor_cat_binprod], [is1bifunctor_cat_binprod],
    [is0functor_cat_binprod_l] and [_r], [is1functor_cat_binprod_l]
    and [_r], [is0functor_cat_binprod_corec_l] and [_r],
    [cat_pr1_fmap01_binprod] to [cat_pr2_fmap11_binprod],
    [cat_binprod_fmap01_corec], [cat_binprod_fmap10_corec],
    [cat_binprod_fmap11_corec]; the module names no author).

    Contents:
    1. The binary product bifunctor
    2. Pairing against the bifunctor's actions

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Products (the binary product
    bifunctor, its actions against projections and pairing); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1069 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildProd WildPiSigma WildBifunctor
  WildBifunctorCompose WildProducts WildBinProducts.

Local Open Scope wild_scope.

(** * 1. The binary product bifunctor *)

(** [Bool_rec A : A -> A -> (Bool -> A)] is a bifunctor; the binary
    product is the product functor after it. *)
Local Instance is0functor_boolrec {A : Type} `{Is1Cat A}
  : Is0Functor (uncurry (Bool_rec A)).
Proof.
  intros [a b] [a' b'] [f g] [|]; [exact f | exact g].
Defined. (* data: a 0-functor, computed with *)

Local Instance is1functor_boolrec {A : Type} `{Is1Cat A}
  : Is1Functor (uncurry (Bool_rec A)).
Proof.
  snapply Build_Is1Functor.
  - intros [a b] [a' b'] [f g] [f' g'] [p q] [|]; [exact p | exact q].
  - intros [a b] [|]; reflexivity.
  - intros [a b] [a' b'] [a'' b''] [f f'] [g g'] [|]; reflexivity.
Defined. (* data: a 1-functor's cells, computed with *)

Local Instance is0bifunctor_boolrec {A : Type} `{Is1Cat A} : Is0Bifunctor (Bool_rec A)
  := Build_Is0Bifunctor' _.

Local Instance is1bifunctor_boolrec {A : Type} `{Is1Cat A} : Is1Bifunctor (Bool_rec A)
  := Build_Is1Bifunctor' _.

Global Instance is0bifunctor_cat_binprod {A : Type} `{HasBinaryProducts A}
  : Is0Bifunctor (fun x y : A => cat_binprod x y).
Proof.
  pose (p := @hasproductsbool_hasbinaryproducts A _ _ _ _ _ _).
  exact (is0bifunctor_postcompose (C := Bool -> A) (Bool_rec A)
           (fun x => @cat_prod Bool A _ _ _ _ _ x (p x))
           (Is0Functor0 := is0functor_cat_prod Bool A)).
Defined. (* data: a 0-bifunctor, computed with *)

Global Instance is1bifunctor_cat_binprod {A : Type} `{HasBinaryProducts A}
  : Is1Bifunctor (fun x y : A => cat_binprod x y).
Proof.
  pose (p := @hasproductsbool_hasbinaryproducts A _ _ _ _ _ _).
  exact (is1bifunctor_postcompose (C := Bool -> A) (Bool_rec A)
           (fun x => @cat_prod Bool A _ _ _ _ _ x (p x))
           (Is0Functor0 := is0functor_cat_prod Bool A)
           (Is1Functor0 := is1functor_cat_prod Bool A)).
Defined. (* data: a 1-bifunctor's cells, computed with *)

Global Instance is0functor_cat_binprod_l {A : Type} `{HasBinaryProducts A} (y : A)
  : Is0Functor (fun x => cat_binprod x y)
  := is0functor10_bifunctor (fun x y => cat_binprod x y) y.

Global Instance is1functor_cat_binprod_l {A : Type} `{HasBinaryProducts A} (y : A)
  : Is1Functor (fun x => cat_binprod x y)
  := is1functor10_bifunctor (fun x y => cat_binprod x y) y.

Global Instance is0functor_cat_binprod_r {A : Type} `{HasBinaryProducts A} (x : A)
  : Is0Functor (fun y => cat_binprod x y)
  := is0functor01_bifunctor (fun x y => cat_binprod x y) x.

Global Instance is1functor_cat_binprod_r {A : Type} `{HasBinaryProducts A} (x : A)
  : Is1Functor (fun y => cat_binprod x y)
  := is1functor01_bifunctor (fun x y => cat_binprod x y) x.

(** Pairing is a 0-functor in each of its arguments. *)
Global Instance is0functor_cat_binprod_corec_l {A : Type} `{HasBinaryProducts A}
  {x y z : A} (g : hom z y)
  : Is0Functor (fun f : hom z x => cat_binprod_corec f g)
  := fun f f' p => cat_binprod_corec_eta f f' g g p (cat_id g).

Global Instance is0functor_cat_binprod_corec_r {A : Type} `{HasBinaryProducts A}
  {x y z : A} (f : hom z x)
  : Is0Functor (fun g : hom z y => cat_binprod_corec f g)
  := fun g g' q => cat_binprod_corec_eta f f g g' (cat_id f) q.

(** * 2. Pairing against the bifunctor's actions *)

Section Actions.

  Context {A : Type} `{HasBinaryProducts A}.

  Definition cat_pr1_fmap01_binprod (a : A) {x y : A} (g : hom x y)
    : cat_comp (fmap01 (fun x y => cat_binprod x y) a g) cat_pr1 $== cat_pr1
    := cat_binprod_beta_pr1 _ _ $@ cat_idr _.

  Definition cat_pr1_fmap10_binprod {x y : A} (f : hom x y) (a : A)
    : cat_comp (fmap10 (fun x y => cat_binprod x y) f a) cat_pr1 $== cat_comp cat_pr1 f
    := cat_binprod_beta_pr1 _ _.

  Definition cat_pr1_fmap11_binprod {w x y z : A} (f : hom w y) (g : hom x z)
    : cat_comp (fmap11 (fun x y => cat_binprod x y) f g) cat_pr1 $== cat_comp cat_pr1 f
    := cat_binprod_beta_pr1 _ _.

  Definition cat_pr2_fmap01_binprod (a : A) {x y : A} (g : hom x y)
    : cat_comp (fmap01 (fun x y => cat_binprod x y) a g) cat_pr2 $== cat_comp cat_pr2 g
    := cat_binprod_beta_pr2 _ _.

  Definition cat_pr2_fmap10_binprod {x y : A} (f : hom x y) (a : A)
    : cat_comp (fmap10 (fun x y => cat_binprod x y) f a) cat_pr2 $== cat_pr2
    := cat_binprod_beta_pr2 _ _ $@ cat_idr _.

  Definition cat_pr2_fmap11_binprod {w x y z : A} (f : hom w y) (g : hom x z)
    : cat_comp (fmap11 (fun x y => cat_binprod x y) f g) cat_pr2 $== cat_comp cat_pr2 g
    := cat_binprod_beta_pr2 _ _.

  Definition cat_binprod_fmap01_corec {w x y z : A}
    (f : hom w z) (g : hom x y) (h : hom w x)
    : cat_comp (cat_binprod_corec f h) (fmap01 (fun x y => cat_binprod x y) z g)
      $== cat_binprod_corec f (cat_comp h g).
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr1_fmap01_binprod _ _) $@ _).
      exact (cat_binprod_beta_pr1 _ _ $@ (cat_binprod_beta_pr1 _ _)^$).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr2_fmap01_binprod _ _) $@ _).
      refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ _).
      exact (cat_binprod_beta_pr2 _ _)^$.
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_fmap10_corec {w x y z : A}
    (f : hom x y) (g : hom w x) (h : hom w z)
    : cat_comp (cat_binprod_corec g h) (fmap10 (fun x y => cat_binprod x y) f z)
      $== cat_binprod_corec (cat_comp g f) h.
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr1_fmap10_binprod _ _) $@ _).
      refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr1 _ _ $@R _) $@ _).
      exact (cat_binprod_beta_pr1 _ _)^$.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr2_fmap10_binprod _ _) $@ _).
      exact (cat_binprod_beta_pr2 _ _ $@ (cat_binprod_beta_pr2 _ _)^$).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_fmap11_corec {v w x y z : A}
    (f : hom w y) (g : hom x z) (h : hom v w) (i : hom v x)
    : cat_comp (cat_binprod_corec h i) (fmap11 (fun x y => cat_binprod x y) f g)
      $== cat_binprod_corec (cat_comp h f) (cat_comp i g).
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr1_fmap11_binprod _ _) $@ _).
      refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr1 _ _ $@R _) $@ _).
      exact (cat_binprod_beta_pr1 _ _)^$.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_pr2_fmap11_binprod _ _) $@ _).
      refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ _).
      exact (cat_binprod_beta_pr2 _ _)^$.
  Defined. (* data: a 2-cell, computed with *)

End Actions.
