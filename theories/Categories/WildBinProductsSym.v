(** Symmetry and the twist of binary products in a wild 1-category with
    equivalences. The swap [x * y -> y * x] is its own inverse up to a
    2-cell, hence an equivalence, and natural; the twist
    [x * (y * z) -> y * (x * z)] likewise, with its laws against the
    projections and the pairing. The twist is what Coq-HoTT builds the
    associator of the cartesian monoidal structure from, in
    [WildBinProductsAssoc] and [WildBinProductsMonoidal].

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Products ([cat_binprod_swap],
    [cat_binprod_swap_cat_binprod_swap], [cate_binprod_swap],
    [cat_binprod_swap_corec], [cat_binprod_swap_nat],
    [cat_binprod_twist], [cat_binprod_pr1_twist],
    [cat_binprod_pr1_pr2_twist], [cat_binprod_pr2_pr2_twist],
    [cat_binprod_twist_corec], [cat_binprod_twist_cat_binprod_twist],
    [cate_binprod_twist], [cat_binprod_twist_nat]; the module names no
    author).

    Contents:
    1. The swap
    2. The twist

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong, WildEquiv,
    WildEquivInstances, WildBifunctor, WildUniverse, WildProducts,
    WildBinProducts, WildBinProductsFunctor; HoTT Basics.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildStrong WildEquiv WildEquivInstances
  WildBifunctor WildUniverse WildProducts WildBinProducts
  WildBinProductsFunctor.

Local Open Scope wild_scope.

(** * 1. The swap *)

Section Symmetry.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}.

  Definition cat_binprod_swap (x y : A) : hom (cat_binprod x y) (cat_binprod y x)
    := cat_binprod_corec cat_pr2 cat_pr1.

  Definition cat_binprod_swap_cat_binprod_swap (x y : A)
    : cat_comp (cat_binprod_swap y x) (cat_binprod_swap x y) $== cat_id _.
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr1 _ _) $@ _).
      exact (cat_binprod_beta_pr2 _ _ $@ (cat_idl _)^$).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _) $@ _).
      exact (cat_binprod_beta_pr1 _ _ $@ (cat_idl _)^$).
  Defined. (* data: a 2-cell, computed with *)

  Definition cate_binprod_swap (x y : A) : cat_binprod x y $<~> cat_binprod y x
    := cate_adjointify (cat_binprod_swap x y) (cat_binprod_swap y x)
         (cat_binprod_swap_cat_binprod_swap x y) (cat_binprod_swap_cat_binprod_swap y x).

  Definition cat_binprod_swap_corec {a b c : A} (f : hom a b) (g : hom a c)
    : cat_comp (cat_binprod_corec f g) (cat_binprod_swap b c) $== cat_binprod_corec g f.
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr1 _ _) $@ _).
      exact (cat_binprod_beta_pr2 _ _ $@ (cat_binprod_beta_pr1 _ _)^$).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _) $@ _).
      exact (cat_binprod_beta_pr1 _ _ $@ (cat_binprod_beta_pr2 _ _)^$).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_swap_nat {a b c d : A} (f : hom a c) (g : hom b d)
    : cat_comp (fmap11 (fun x y : A => cat_binprod x y) f g) (cat_binprod_swap c d)
      $== cat_comp (cat_binprod_swap a b) (fmap11 (fun x y : A => cat_binprod x y) g f)
    := cat_binprod_swap_corec _ _ $@ (cat_binprod_fmap11_corec _ _ _ _)^$.

End Symmetry.

Example cat_binprod_swap_type (X Y : Type) (p : X * Y)
  : (cat_binprod_swap (A := Type) X Y : X * Y -> Y * X) p = (snd p, fst p)
  := idpath.

(** * 2. The twist *)

Section Twist.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}.

  Local Notation F := (fun x y : A => cat_binprod x y).

  Definition cat_binprod_twist (x y z : A)
    : hom (cat_binprod x (cat_binprod y z)) (cat_binprod y (cat_binprod x z))
    := cat_binprod_corec (cat_comp cat_pr2 cat_pr1) (fmap01 F x cat_pr2).

  Definition cat_binprod_pr1_twist (x y z : A)
    : cat_comp (cat_binprod_twist x y z) cat_pr1 $== cat_comp cat_pr2 cat_pr1
    := cat_binprod_beta_pr1 _ _.

  Definition cat_binprod_pr1_pr2_twist (x y z : A)
    : cat_comp (cat_binprod_twist x y z) (cat_comp cat_pr2 cat_pr1) $== cat_pr1
    := cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ cat_pr1_fmap01_binprod _ _.

  Definition cat_binprod_pr2_pr2_twist (x y z : A)
    : cat_comp (cat_binprod_twist x y z) (cat_comp cat_pr2 cat_pr2)
      $== cat_comp cat_pr2 cat_pr2
    := cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ cat_pr2_fmap01_binprod _ _.

  Definition cat_binprod_twist_corec {w x y z : A}
    (f : hom w x) (g : hom w y) (h : hom w z)
    : cat_comp (cat_binprod_corec f (cat_binprod_corec g h)) (cat_binprod_twist x y z)
      $== cat_binprod_corec g (cat_binprod_corec f h).
  Proof.
    snapply cat_binprod_eta_pr.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_twist _ _ _) $@ _).
      refine (cat_assoc _ _ _ $@ (cat_binprod_beta_pr2 _ _ $@R _) $@ _).
      exact (cat_binprod_beta_pr1 _ _ $@ (cat_binprod_beta_pr1 _ _)^$).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _) $@ _).
      refine (cat_binprod_fmap01_corec _ _ _ $@ _ $@ (cat_binprod_beta_pr2 _ _)^$).
      exact (cat_binprod_corec_eta _ _ _ _ (cat_id _) (cat_binprod_beta_pr2 _ _)).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_twist_cat_binprod_twist (x y z : A)
    : cat_comp (cat_binprod_twist y x z) (cat_binprod_twist x y z) $== cat_id _.
  Proof.
    snapply cat_binprod_eta_pr_x_xx_id.
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_twist _ _ _) $@ _).
      exact (cat_binprod_pr1_pr2_twist _ _ _).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_pr2_twist _ _ _) $@ _).
      exact (cat_binprod_pr1_twist _ _ _).
    - refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr2_pr2_twist _ _ _) $@ _).
      exact (cat_binprod_pr2_pr2_twist _ _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition cate_binprod_twist (x y z : A)
    : cat_binprod x (cat_binprod y z) $<~> cat_binprod y (cat_binprod x z)
    := cate_adjointify (cat_binprod_twist x y z) (cat_binprod_twist y x z)
         (cat_binprod_twist_cat_binprod_twist x y z)
         (cat_binprod_twist_cat_binprod_twist y x z).

  Definition cat_binprod_twist_nat {a a' b b' c c' : A}
    (f : hom a a') (g : hom b b') (h : hom c c')
    : cat_comp (fmap11 F f (fmap11 F g h)) (cat_binprod_twist a' b' c')
      $== cat_comp (cat_binprod_twist a b c) (fmap11 F g (fmap11 F f h)).
  Proof.
    snapply cat_binprod_eta_pr_x_xx.
    - refine ((cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_twist _ _ _) $@ cat_assoc _ _ _
        $@ (cat_pr2_fmap11_binprod _ _ $@R _) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_pr1_fmap11_binprod _ _) $@ cat_assoc _ _ _) $@ _).
      exact ((cat_assoc_opp _ _ _ $@ (_ $@L cat_pr1_fmap11_binprod _ _) $@ cat_assoc _ _ _
        $@ (cat_binprod_pr1_twist _ _ _ $@R _))^$).
    - refine ((cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_pr2_twist _ _ _)
        $@ cat_pr1_fmap11_binprod _ _) $@ _).
      refine ((cat_assoc_opp _ _ _ $@ (_ $@L _) $@ cat_assoc _ _ _
        $@ (cat_binprod_pr1_pr2_twist _ _ _ $@R _))^$).
      exact (cat_assoc _ _ _ $@ (cat_pr2_fmap11_binprod _ _ $@R _) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_pr1_fmap11_binprod _ _) $@ cat_assoc _ _ _).
    - refine ((cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr2_pr2_twist _ _ _) $@ cat_assoc _ _ _
        $@ (cat_pr2_fmap11_binprod _ _ $@R _) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_pr2_fmap11_binprod _ _) $@ cat_assoc _ _ _) $@ _).
      refine ((cat_assoc_opp _ _ _ $@ (_ $@L _) $@ cat_assoc _ _ _
        $@ (cat_binprod_pr2_pr2_twist _ _ _ $@R _))^$).
      exact (cat_assoc _ _ _ $@ (cat_pr2_fmap11_binprod _ _ $@R _) $@ cat_assoc_opp _ _ _
        $@ (_ $@L cat_pr2_fmap11_binprod _ _) $@ cat_assoc _ _ _).
  Defined. (* data: a 2-cell, computed with *)

End Twist.

Example cat_binprod_twist_type (X Y Z : Type) (p : X * (Y * Z))
  : (cat_binprod_twist (A := Type) X Y Z : X * (Y * Z) -> Y * (X * Z)) p
    = (fst (snd p), (fst p, snd (snd p)))
  := idpath.
