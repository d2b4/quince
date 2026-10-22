(** Indexed coproducts in a wild 1-category, as products in the
    opposite: a coproduct of [x : I -> A] is a product of [x] in
    [wild_op A]. The injections, the recursor with its beta and eta
    laws, the natural equivalence of representables, the codiagonal,
    uniqueness up to equivalence, the coproduct as a 1-functor on
    families, the empty coproduct initial, the coproducts of [Type],
    and the canonical map from a coproduct to a product in a pointed
    wild category with decidable index paths.

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [cat_coprod_rec f $o cat_in i] is [cat_comp (cat_in i)
    (cat_coprod_rec f)] here. A term over [wild_op A] names the family
    [(x := x)], without which instance search for the opposite's
    structure does not start.

    Re-proved from Coq-HoTT WildCat.Coproducts ([cat_coprod_rec_inv],
    [Coproduct], [cat_coprod], [cat_in], [Build_Coproduct],
    [cate_cat_coprod_rec_inv], [cat_coprod_rec], [cat_coprod_beta],
    [cat_coprod_eta], [natequiv_cat_coprod_rec_inv],
    [cat_coprod_rec_eta], [cat_coprod_in_eta], [cat_coprod_codiag],
    [cate_cat_coprod], [HasCoproducts], [HasAllCoproducts],
    [is0functor_cat_coprod], [is1functor_cat_coprod],
    [isinitial_coprodempty], [hasallcoproducts_type],
    [cat_coprod_prod], [coproduct_op]; the module names no author).
    Binary coproducts are in [WildBinCoproducts].

    Contents:
    1. Coproducts
    2. The recursor and its laws
    3. Uniqueness, the coproduct functor and the empty coproduct
    4. Coproducts in Type, and coproducts to products

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildInitialTerminal, WildOpposite, WildProd, WildPiSigma, WildEquiv,
    WildEquivInstances, WildNatEquiv, WildUniverse, WildPointed,
    WildZeroGpd, WildZeroGpdLimits, WildYonedaZeroGpd, WildProducts;
    HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildInitialTerminal
  WildOpposite WildProd WildPiSigma WildEquiv WildEquivInstances WildNatEquiv WildUniverse
  WildPointed WildZeroGpd WildZeroGpdLimits WildYonedaZeroGpd WildProducts.

Local Open Scope wild_scope.

(** * 1. Coproducts *)

Definition cat_coprod_rec_inv {I A : Type} `{Is1Cat A}
  (coprod : A) (x : I -> A) (z : A) (inj : forall i, hom (x i) coprod)
  : hom (yon_0gpd z coprod) (prod_0gpd I (fun i => yon_0gpd z (x i)))
  := cat_prod_corec_inv (A := wild_op A) coprod x z inj.

Class Coproduct (I : Type) {A : Type} `{Is1Cat A} (x : I -> A)
  := prod_co_coprod : Product (A := wild_op A) I x.
Existing Instance prod_co_coprod.

Definition cat_coprod (I : Type) {A : Type} `{Is1Cat A} (x : I -> A) `{!Coproduct I x}
  : A
  := cat_prod (A := wild_op A) I x.

Definition cat_in {I : Type} {A : Type} `{Is1Cat A} {x : I -> A} `{!Coproduct I x}
  : forall i : I, hom (x i) (cat_coprod I x)
  := cat_pr (A := wild_op A) (x := x).

(** A coproduct from a recursor with its beta law and the uniqueness of
    maps agreeing on every injection. *)
Definition Build_Coproduct (I : Type) {A : Type} `{Is1Cat A} {x : I -> A}
  (cat_coprod : A) (cat_in : forall i : I, hom (x i) cat_coprod)
  (cat_coprod_rec : forall z : A, (forall i : I, hom (x i) z) -> hom cat_coprod z)
  (cat_coprod_beta_in : forall (z : A) (f : forall i, hom (x i) z) (i : I),
    cat_comp (cat_in i) (cat_coprod_rec z f) $== f i)
  (cat_coprod_eta_in : forall (z : A) (f g : hom cat_coprod z),
    (forall i : I, cat_comp (cat_in i) f $== cat_comp (cat_in i) g) -> f $== g)
  : Coproduct I x
  := Build_Product I (A := wild_op A) (cat_coprod : wild_op A) cat_in cat_coprod_rec
       cat_coprod_beta_in cat_coprod_eta_in.

(** * 2. The recursor and its laws *)

Section Lemmata.

  Context (I : Type) {A : Type} `{Is1Cat A} {x : I -> A} `{!Coproduct I x}.

  Definition cate_cat_coprod_rec_inv {z : A}
    : yon_0gpd z (cat_coprod I x) $<~> prod_0gpd I (fun i => yon_0gpd z (x i))
    := cate_cat_prod_corec_inv (A := wild_op A) (x := x) I (z := z).

  Definition cat_coprod_rec {z : A} (f : forall i, hom (x i) z) : hom (cat_coprod I x) z
    := cat_prod_corec (A := wild_op A) (x := x) I (z := z) f.

  Definition cat_coprod_beta {z : A} (f : forall i, hom (x i) z)
    : forall i, cat_comp (cat_in i) (cat_coprod_rec f) $== f i
    := cat_prod_beta (A := wild_op A) (x := x) I (z := z) f.

  Definition cat_coprod_eta {z : A} (f : hom (cat_coprod I x) z)
    : cat_coprod_rec (fun i => cat_comp (cat_in i) f) $== f
    := cat_prod_eta (A := wild_op A) (x := x) I (z := z) f.

  (** Over [wild_op (wild_op A)], whose structure is [A]'s; the
      statement is left to inference, which finds the opposite's
      instances from the term but not from the type. *)
  Definition natequiv_cat_coprod_rec_inv
    := natequiv_cat_prod_corec_inv (A := wild_op A) I x.

  Definition cat_coprod_rec_eta {z : A} {f g : forall i, hom (x i) z}
    (p : forall i, f i $== g i)
    : cat_coprod_rec f $== cat_coprod_rec g
    := cat_prod_corec_eta (A := wild_op A) (x := x) I (z := z) p.

  Definition cat_coprod_in_eta {z : A} {f g : hom (cat_coprod I x) z}
    (p : forall i, cat_comp (cat_in i) f $== cat_comp (cat_in i) g)
    : f $== g
    := cat_prod_pr_eta (A := wild_op A) (x := x) I (z := z) p.

End Lemmata.

(** The codiagonal, or fold map. *)
Definition cat_coprod_codiag {I : Type} {A : Type} `{Is1Cat A} (x : A)
  `{!Coproduct I (fun _ => x)}
  : hom (cat_coprod I (fun _ => x)) x
  := cat_prod_diag (A := wild_op A) (I := I) x.

(** * 3. Uniqueness, the coproduct functor and the empty coproduct *)

Definition cate_cat_coprod {I J : Type} (ie : I <~> J) {A : Type} `{HasEquivs A}
  (x : I -> A) `{!Coproduct I x} (y : J -> A) `{!Coproduct J y}
  (e : forall i : I, y (ie i) $<~> x i)
  : cat_coprod J y $<~> cat_coprod I x
  := cate_cat_prod (A := wild_op A) ie x y e.

Class HasCoproducts (I A : Type) `{Is1Cat A}
  := has_coproducts : forall x : I -> A, Coproduct I x.
Existing Instance has_coproducts.

Class HasAllCoproducts (A : Type) `{Is1Cat A}
  := has_all_coproducts : forall I : Type, HasCoproducts I A.
Existing Instance has_all_coproducts.

(** The coproduct functor, with its laws proved from the recursor's
    rather than through [is1functor_op'], whose opposite of a function
    category does not match the function category of the opposites up
    to instance terms. *)
Global Instance is0functor_cat_coprod (I A : Type) `{HasCoproducts I A}
  : Is0Functor (fun x : I -> A => cat_coprod I x)
  := fun x y f => cat_coprod_rec I (fun i => cat_comp (f i) (cat_in i)).

Global Instance is1functor_cat_coprod (I A : Type) `{HasCoproducts I A}
  : Is1Functor (fun x : I -> A => cat_coprod I x).
Proof.
  snapply Build_Is1Functor.
  - intros x y f g p.
    exact (cat_coprod_rec_eta I (fun i => p i $@R cat_in i)).
  - intro x.
    refine (_ $@ cat_coprod_eta I (cat_id _)).
    exact (cat_coprod_rec_eta I (fun i => cat_idl _ $@ (cat_idr _)^$)).
  - intros x y z f g.
    snapply cat_coprod_in_eta; intro i.
    refine (cat_coprod_beta _ _ _ $@ _).
    refine (_ $@ cat_assoc_opp _ _ _).
    refine (_ $@ (cat_coprod_beta I _ i $@R _)^$).
    refine (_ $@ cat_assoc _ _ _).
    refine (_ $@ (_ $@L cat_coprod_beta I _ i)^$).
    exact (cat_assoc_opp _ _ _).
Defined. (* data: a 1-functor's cells, computed with *)

Definition isinitial_coprodempty {A : Type} `{Is1Cat A} {z : A}
  `{!Coproduct Empty (fun _ => z)}
  : IsWildInitial (cat_coprod Empty (fun _ => z)).
Proof.
  intro a.
  snrefine (cat_coprod_rec _ _; fun f => cat_coprod_in_eta _ _); intros [].
Defined. (* data: the map from an initial object, computed with *)

(** * 4. Coproducts in Type, and coproducts to products *)

Global Instance hasallcoproducts_type : HasAllCoproducts Type.
Proof.
  intros I x.
  snapply Build_Coproduct.
  - exact {i : I & x i}.
  - exact (exist x).
  - intros Z f [i xi]; exact (f i xi).
  - intros Z f i xi; reflexivity.
  - intros Z f g p [i xi]; exact (p i xi).
Defined. (* data: coproducts of types, computed with *)

Example cat_coprod_rec_type (I Z : Type) (x : I -> Type) (f : forall i, x i -> Z)
  (i : I) (xi : x i)
  : (cat_coprod_rec I (A := Type) f : {i : I & x i} -> Z) (i; xi) = f i xi
  := idpath.

(** In a pointed wild category, with decidable paths in the index type:
    the identity on the diagonal and zero off it. *)
Definition cat_coprod_prod {I : Type} `{DecidablePaths I} {A : Type}
  `{Is1Cat A, !IsPointedCat A}
  (x : I -> A) `{!Coproduct I x, !Product I x}
  : hom (cat_coprod I x) (cat_prod I x).
Proof.
  apply cat_coprod_rec; intro i.
  apply cat_prod_corec; intro a.
  destruct (dec_paths i a) as [p|].
  - destruct p; exact (cat_id _).
  - exact (zero_morphism _ _).
Defined. (* data: a morphism, computed with *)

Definition coproduct_op {I A : Type} (x : I -> A) `{Is1Cat A} {H' : Product I x}
  : Coproduct I (A := wild_op A) x
  := H'.
