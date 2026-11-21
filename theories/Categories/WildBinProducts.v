(** Binary products in a wild 1-category: products indexed by [Bool],
    with two projections, the pairing corecursor and its beta and eta
    laws, a builder from those, the laws for maps into iterated
    products, products of [Bool]-indexed families from binary ones,
    the product of a family indexed by a sum, the diagonal, and the
    binary products of [Type] (with no function extensionality) and of
    [ZeroGpd].

    Composition is diagrammatic, as in [WildCore]: Coq-HoTT's
    [cat_pr1 $o f] is [cat_comp f cat_pr1] here, and its
    [cat_pr1 $o cat_pr2 $o f] is [cat_comp f (cat_comp cat_pr2 cat_pr1)].

    Re-proved from Coq-HoTT WildCat.Products ([BinaryProduct],
    [HasBinaryProducts], [hasbinaryproducts_hasproductsbool],
    [cat_binprod'], [cat_pr1], [cat_pr2], [cat_binprod_corec],
    [cat_binprod_beta_pr1], [cat_binprod_beta_pr2], [cat_binprod_eta],
    [cat_binprod_eta_pr], [cat_binprod_corec_eta],
    [Build_BinaryProduct], [cat_binprod], [cat_binprod_eta_pr_x_xx],
    [cat_binprod_eta_pr_xx_x], [cat_binprod_eta_pr_x_xx_id],
    [hasproductsbool_hasbinaryproducts], [cat_prod_index_sum],
    [cat_binprod_diag], [hasbinaryproducts_type],
    [hasbinaryproducts_0gpd]; the module names no author). The binary
    product bifunctor is in [WildBinProductsFunctor], symmetry and the
    twist in [WildBinProductsSym].

    Contents:
    1. Binary products
    2. Maps into iterated products, and indexed products from binary ones
    3. Binary products in Type and in ZeroGpd

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Products (binary products,
    iterated products, the diagonal, binary products in `Type` and `ZeroGpd`);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 1069 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildProd
  WildFunctorCat WildUniverse WildZeroGpd WildZeroGpdLimits WildProducts.

Local Open Scope wild_scope.

(** * 1. Binary products *)

Class BinaryProduct {A : Type} `{Is1Cat A} (x y : A)
  := binary_product : Product Bool (Bool_rec A x y).
Existing Instance binary_product.

Class HasBinaryProducts (A : Type) `{Is1Cat A}
  := has_binary_products : forall x y : A, BinaryProduct x y.
Existing Instance has_binary_products.

Global Instance hasbinaryproducts_hasproductsbool {A : Type} `{HasProducts Bool A}
  : HasBinaryProducts A
  := fun x y => has_products (Bool_rec A x y).

Section BinaryProducts.

  Context {A : Type} `{Is1Cat A} {x y : A} `{!BinaryProduct x y}.

  Definition cat_binprod' : A := cat_prod Bool (Bool_rec A x y).

  Definition cat_pr1 : hom cat_binprod' x := cat_pr true.

  Definition cat_pr2 : hom cat_binprod' y := cat_pr false.

  Definition cat_binprod_corec {z : A} (f : hom z x) (g : hom z y)
    : hom z cat_binprod'
    := cat_prod_corec Bool
         (fun b => match b return hom z (Bool_rec A x y b) with true => f | false => g end).

  Definition cat_binprod_beta_pr1 {z : A} (f : hom z x) (g : hom z y)
    : cat_comp (cat_binprod_corec f g) cat_pr1 $== f
    := cat_prod_beta _ _ true.

  Definition cat_binprod_beta_pr2 {z : A} (f : hom z x) (g : hom z y)
    : cat_comp (cat_binprod_corec f g) cat_pr2 $== g
    := cat_prod_beta _ _ false.

  Definition cat_binprod_eta_pr {z : A} (f g : hom z cat_binprod')
    (p : cat_comp f cat_pr1 $== cat_comp g cat_pr1)
    (q : cat_comp f cat_pr2 $== cat_comp g cat_pr2)
    : f $== g.
  Proof.
    snapply (cat_prod_pr_eta Bool); intros [|]; [exact p | exact q].
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_eta {z : A} (f : hom z cat_binprod')
    : cat_binprod_corec (cat_comp f cat_pr1) (cat_comp f cat_pr2) $== f
    := cat_binprod_eta_pr _ _ (cat_binprod_beta_pr1 _ _) (cat_binprod_beta_pr2 _ _).

  Definition cat_binprod_corec_eta {z : A} (f f' : hom z x) (g g' : hom z y)
    (p : f $== f') (q : g $== g')
    : cat_binprod_corec f g $== cat_binprod_corec f' g'.
  Proof.
    snapply (cat_prod_corec_eta Bool); intros [|]; [exact p | exact q].
  Defined. (* data: a 2-cell, computed with *)

End BinaryProducts.

Arguments cat_binprod' {A _ _ _ _ _} x y {_}.

(** A binary product from a pairing with its beta laws and the
    uniqueness of maps agreeing on both projections. *)
Definition Build_BinaryProduct {A : Type} `{Is1Cat A} {x y : A}
  (cat_binprod' : A) (cat_pr1 : hom cat_binprod' x) (cat_pr2 : hom cat_binprod' y)
  (cat_binprod_corec : forall z : A, hom z x -> hom z y -> hom z cat_binprod')
  (cat_binprod_beta_pr1 : forall (z : A) (f : hom z x) (g : hom z y),
    cat_comp (cat_binprod_corec z f g) cat_pr1 $== f)
  (cat_binprod_beta_pr2 : forall (z : A) (f : hom z x) (g : hom z y),
    cat_comp (cat_binprod_corec z f g) cat_pr2 $== g)
  (cat_binprod_eta_pr : forall (z : A) (f g : hom z cat_binprod'),
    cat_comp f cat_pr1 $== cat_comp g cat_pr1 ->
    cat_comp f cat_pr2 $== cat_comp g cat_pr2 -> f $== g)
  : BinaryProduct x y.
Proof.
  snapply (Build_Product _ cat_binprod').
  - intros [|]; [exact cat_pr1 | exact cat_pr2].
  - intros z f; exact (cat_binprod_corec z (f true) (f false)).
  - intros z f [|]; [napply cat_binprod_beta_pr1 | napply cat_binprod_beta_pr2].
  - intros z f g p; exact (cat_binprod_eta_pr z f g (p true) (p false)).
Defined. (* data: a binary product, computed with *)

Definition cat_binprod {A : Type} `{HasBinaryProducts A} (x y : A) : A
  := cat_binprod' x y.

(** * 2. Maps into iterated products, and indexed products from binary ones *)

Definition cat_binprod_eta_pr_x_xx {A : Type} `{HasBinaryProducts A} {w x y z : A}
  (f g : hom w (cat_binprod x (cat_binprod y z)))
  (p : cat_comp f cat_pr1 $== cat_comp g cat_pr1)
  (q : cat_comp f (cat_comp cat_pr2 cat_pr1) $== cat_comp g (cat_comp cat_pr2 cat_pr1))
  (r : cat_comp f (cat_comp cat_pr2 cat_pr2) $== cat_comp g (cat_comp cat_pr2 cat_pr2))
  : f $== g
  := cat_binprod_eta_pr f g p
       (cat_binprod_eta_pr _ _ (cat_assoc_opp _ _ _ $@ q $@ cat_assoc _ _ _)
          (cat_assoc_opp _ _ _ $@ r $@ cat_assoc _ _ _)).

Definition cat_binprod_eta_pr_xx_x {A : Type} `{HasBinaryProducts A} {w x y z : A}
  (f g : hom w (cat_binprod (cat_binprod x y) z))
  (p : cat_comp f (cat_comp cat_pr1 cat_pr1) $== cat_comp g (cat_comp cat_pr1 cat_pr1))
  (q : cat_comp f (cat_comp cat_pr1 cat_pr2) $== cat_comp g (cat_comp cat_pr1 cat_pr2))
  (r : cat_comp f cat_pr2 $== cat_comp g cat_pr2)
  : f $== g
  := cat_binprod_eta_pr f g
       (cat_binprod_eta_pr _ _ (cat_assoc_opp _ _ _ $@ p $@ cat_assoc _ _ _)
          (cat_assoc_opp _ _ _ $@ q $@ cat_assoc _ _ _)) r.

Definition cat_binprod_eta_pr_x_xx_id {A : Type} `{HasBinaryProducts A} {x y z : A}
  (f : hom (cat_binprod x (cat_binprod y z)) (cat_binprod x (cat_binprod y z)))
  (p : cat_comp f cat_pr1 $== cat_pr1)
  (q : cat_comp f (cat_comp cat_pr2 cat_pr1) $== cat_comp cat_pr2 cat_pr1)
  (r : cat_comp f (cat_comp cat_pr2 cat_pr2) $== cat_comp cat_pr2 cat_pr2)
  : f $== cat_id _
  := cat_binprod_eta_pr_x_xx f (cat_id _) (p $@ (cat_idl _)^$) (q $@ (cat_idl _)^$)
       (r $@ (cat_idl _)^$).

(** Not an instance, which would loop with
    [hasbinaryproducts_hasproductsbool]. *)
Definition hasproductsbool_hasbinaryproducts {A : Type} `{HasBinaryProducts A}
  : HasProducts Bool A.
Proof.
  intro x.
  snapply Build_Product.
  - exact (cat_binprod (x true) (x false)).
  - intros [|]; [exact cat_pr1 | exact cat_pr2].
  - intros z f; exact (cat_binprod_corec (f true) (f false)).
  - intros z f [|].
    + exact (cat_binprod_beta_pr1 (f true) (f false)).
    + exact (cat_binprod_beta_pr2 (f true) (f false)).
  - intros z f g p; exact (cat_binprod_eta_pr f g (p true) (p false)).
Defined. (* data: products, computed with *)

(** The product over [I + J] is the binary product of the products over
    [I] and over [J]. *)
Definition cat_prod_index_sum {I J : Type} {A : Type} `{HasBinaryProducts A}
  (x : I -> A) (y : J -> A)
  : Product I x -> Product J y -> Product (I + J) (sum_ind _ x y).
Proof.
  intros p q.
  snapply Build_Product.
  - exact (cat_binprod (cat_prod I x) (cat_prod J y)).
  - intros [i | j]; [exact (cat_comp cat_pr1 (cat_pr i)) | exact (cat_comp cat_pr2 (cat_pr j))].
  - intros z f.
    exact (cat_binprod_corec (cat_prod_corec I (f o inl)) (cat_prod_corec J (f o inr))).
  - intros z f [i | j].
    + refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr1 _ _ $@R _) $@ _).
      exact (cat_prod_beta I _ i).
    + refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ _).
      exact (cat_prod_beta J _ j).
  - intros z f g r.
    snapply cat_binprod_eta_pr.
    + exact (cat_prod_pr_eta I (fun i => cat_assoc_opp _ _ _ $@ r (inl i) $@ cat_assoc _ _ _)).
    + exact (cat_prod_pr_eta J (fun j => cat_assoc_opp _ _ _ $@ r (inr j) $@ cat_assoc _ _ _)).
Defined. (* data: a product, computed with *)

(** The diagonal. [Bool_rec A x x] is not [fun _ => x], so this is not
    [cat_prod_diag]. *)
Definition cat_binprod_diag {A : Type} `{Is1Cat A} (x : A) `{!BinaryProduct x x}
  : hom x (cat_binprod' x x)
  := cat_binprod_corec (cat_id x) (cat_id x).

(** * 3. Binary products in Type and in ZeroGpd *)

(** Proved apart from [hasallproducts_type] to avoid function
    extensionality. *)
Global Instance hasbinaryproducts_type : HasBinaryProducts Type.
Proof.
  intros X Y.
  snapply Build_BinaryProduct.
  - exact (X * Y).
  - exact fst.
  - exact snd.
  - intros Z f g z; exact (f z, g z).
  - intros Z f g z; reflexivity.
  - intros Z f g z; reflexivity.
  - intros Z f g p q z.
    exact (path_prod' (p z) (q z)).
Defined. (* data: binary products of types, computed with *)

Example cat_binprod_corec_type (X Y Z : Type) (f : Z -> X) (g : Z -> Y) (z : Z)
  : cat_binprod_corec (A := Type) f g z = (f z, g z)
  := idpath.

Global Instance hasbinaryproducts_0gpd : HasBinaryProducts ZeroGpd.
Proof.
  intros G H.
  snapply Build_BinaryProduct.
  - exact (binprod_0gpd G H).
  - exact (binprod_0gpd_pr1 G H).
  - exact (binprod_0gpd_pr2 G H).
  - intros K f g; exact (equiv_binprod_0gpd_corec G H K (f, g)).
  - intros K f g k; reflexivity.
  - intros K f g k; reflexivity.
  - intros K f g p q k; exact (p k, q k).
Defined. (* data: binary products of 0-groupoids, computed with *)

Example cat_binprod_diag_0gpd (G : ZeroGpd) (g : G)
  : fun01_F (cat_binprod_diag G) g = (g, g)
  := idpath.
