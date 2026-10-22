(** The associator of binary products in a wild 1-category with
    equivalences, built by the twist construction from the swap and the
    twist of [WildBinProductsSym]; its laws against the projections and
    the pairing; the right unitor at a terminal object, the projection,
    with the left unitor and the triangle it gives. Section 7's wild
    categories (e2b); the pentagon, hexagon and monoidal structures are
    in [WildBinProductsMonoidal].

    Composition is diagrammatic, as in [WildCore].

    Re-proved from Coq-HoTT WildCat.Products ([symmetricbraiding_binprod],
    [associator_cat_binprod], [cat_pr1_pr1_associator_binprod],
    [cat_pr2_pr1_associator_binprod], [cat_pr2_associator_binprod],
    [cat_binprod_associator_corec], [right_unitor_binprod],
    [triangle_binprod]; the module names no author). The right unitor
    is built with [Build_NatEquiv'] from the projection, where Coq-HoTT
    unfolds [cate_buildequiv_fun] in the naturality square;
    [left_unitor_binprod] names the [left_unitor_twist] instance
    Coq-HoTT uses locally.

    Contents:
    1. The braiding and the associator
    2. The associator against projections and pairing
    3. Unitors and the triangle
    4. Examples

    Layer: Categories.
    Dependencies: Categories Category, WildCore, WildStrong,
    WildInitialTerminal, WildEquiv, WildEquivInstances, WildBifunctor,
    WildBifunctorCompose, WildNatTrans, WildNatEquiv, WildMonoidal,
    WildBraiding, WildTwist, WildTwistMonoidal, WildProducts,
    WildBinProducts, WildBinProductsFunctor, WildBinProductsSym,
    WildUniverse; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category WildCore WildStrong WildInitialTerminal WildEquiv
  WildEquivInstances WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv WildMonoidal
  WildBraiding WildTwist WildTwistMonoidal WildProducts WildBinProducts WildBinProductsFunctor
  WildBinProductsSym WildUniverse.

Local Open Scope wild_scope.

(** * 1. The braiding and the associator *)

Section Associativity.

  Context {A : Type} `{HasEquivs A} `{!HasBinaryProducts A}.

  Local Notation F := (fun x y : A => cat_binprod x y).

  Global Instance symmetricbraiding_binprod : SymmetricBraiding F.
  Proof.
    snapply Build_SymmetricBraiding.
    - snapply Build_WildNatTrans.
      + intros [x y]; exact (cat_binprod_swap x y).
      + snapply Build_Is1Natural.
        intros [a b] [c d] [f g]; cbn in f, g.
        exact (cat_binprod_swap_nat f g).
    - exact cat_binprod_swap_cat_binprod_swap.
  Defined. (* data: a symmetric braiding, computed with *)

  Global Instance associator_cat_binprod : Associator F
    := associator_twist F cat_binprod_twist cat_binprod_twist_cat_binprod_twist
         (fun _ _ _ _ _ _ => cat_binprod_twist_nat).

  (** * 2. The associator against projections and pairing *)

  Local Notation unfold := (associator_twist'_unfold F cat_binprod_twist
    cat_binprod_twist_cat_binprod_twist).

  Definition cat_pr1_pr1_associator_binprod (x y z : A)
    : cat_comp (cate_fun (wild_associator x y z)) (cat_comp cat_pr1 cat_pr1) $== cat_pr1.
  Proof.
    refine ((unfold x y z $@R _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L (cat_assoc _ _ _ $@ (cat_binprod_beta_pr1 _ _ $@R _)))
            $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_pr2_twist _ _ _) $@ _).
    exact (cat_pr1_fmap01_binprod _ _).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_pr2_pr1_associator_binprod (x y z : A)
    : cat_comp (cate_fun (wild_associator x y z)) (cat_comp cat_pr1 cat_pr2)
      $== cat_comp cat_pr2 cat_pr1.
  Proof.
    refine ((unfold x y z $@R _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L (cat_assoc _ _ _ $@ (cat_binprod_beta_pr1 _ _ $@R _)))
            $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr2_pr2_twist _ _ _) $@ _).
    refine (cat_assoc _ _ _ $@ (cat_pr2_fmap01_binprod _ _ $@R _) $@ _).
    exact (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _)).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_pr2_associator_binprod (x y z : A)
    : cat_comp (cate_fun (wild_associator x y z)) cat_pr2 $== cat_comp cat_pr2 cat_pr2.
  Proof.
    refine ((unfold x y z $@R _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_pr1_twist _ _ _) $@ _).
    refine (cat_assoc _ _ _ $@ (cat_pr2_fmap01_binprod _ _ $@R _) $@ _).
    exact (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr1 _ _)).
  Defined. (* data: a 2-cell, computed with *)

  Definition cat_binprod_associator_corec {w x y z : A}
    (f : w $-> x) (g : w $-> y) (h : w $-> z)
    : cat_comp (cat_binprod_corec f (cat_binprod_corec g h)) (cate_fun (wild_associator x y z))
      $== cat_binprod_corec (cat_binprod_corec f g) h.
  Proof.
    refine ((_ $@L unfold x y z) $@ _).
    refine (cat_assoc _ _ _ $@ (cat_assoc _ _ _ $@R _) $@ _).
    refine ((((cat_binprod_fmap01_corec _ _ _
               $@ cat_binprod_corec_eta _ _ _ _ (cat_id _) (cat_binprod_swap_corec _ _)) $@R _) $@R _)
            $@ _).
    exact ((cat_binprod_twist_corec _ _ _ $@R _) $@ cat_binprod_swap_corec _ _).
  Defined. (* data: a 2-cell, computed with *)

  (** * 3. Unitors and the triangle *)

  Context (unit : A) `{!IsWildTerminal unit}.

  Definition right_unitor_binprod : RightUnitor F unit.
  Proof.
    snapply Build_NatEquiv'.
    - snapply Build_WildNatTrans.
      + exact (fun a => cat_pr1).
      + snapply Build_Is1Natural.
        intros a b f.
        exact (cat_pr1_fmap10_binprod f unit).
    - intros a; cbn.
      refine (catie_adjointify (cat_pr1 (x := a) (y := unit))
                (cat_binprod_corec (cat_id a) (mor_terminal a unit)) (cat_binprod_beta_pr1 _ _) _).
      snapply cat_binprod_eta_pr.
      + refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr1 _ _) $@ _).
        exact (cat_idr _ $@ (cat_idl _)^$).
      + refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _) $@ _).
        exact ((mor_terminal_unique _ _ _)^$ $@ mor_terminal_unique _ _ _).
  Defined. (* data: a right unitor, computed with *)

  Local Existing Instance right_unitor_binprod.

  Definition left_unitor_binprod : LeftUnitor F unit := left_unitor_twist F unit.

  Local Existing Instance left_unitor_binprod.

  Definition triangle_binprod : TriangleIdentity F unit.
  Proof.
    snapply triangle_twist.
    intros a b.
    refine (fmap02 F a (cate_buildequiv_fun _) $@ _
            $@ (_ $@L ((fmap02 F b (cate_buildequiv_fun _))^$ $@R _))).
    snapply cat_binprod_eta_pr.
    - refine (cat_pr1_fmap01_binprod _ _ $@ _).
      refine (_ $@ (cat_assoc_opp _ _ _
                    $@ (_ $@L (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr1 _ _))))^$).
      refine (_ $@ (_ $@L (cat_pr2_fmap01_binprod _ _))^$).
      exact (cat_binprod_pr1_pr2_twist _ _ _)^$.
    - refine (cat_pr2_fmap01_binprod _ _ $@ _).
      refine (_ $@ (cat_assoc_opp _ _ _
                    $@ (_ $@L (cat_assoc_opp _ _ _ $@ (_ $@L cat_binprod_beta_pr2 _ _))))^$).
      refine (_ $@ (_ $@L (cat_pr1_fmap01_binprod _ _))^$).
      exact (cat_binprod_pr1_twist _ _ _)^$.
  Defined. (* data: a 2-cell, computed with *)

End Associativity.

(** * 4. Examples *)

Example braid_binprod {A : Type} `{HasEquivs A} `{!HasBinaryProducts A} (x y : A)
  : braid (F := fun x y : A => cat_binprod x y) x y = cat_binprod_swap x y
  := idpath.

Example associator_cat_binprod_type (X Y Z : Type) (x : X) (y : Y) (z : Z)
  : (cate_fun (wild_associator (A := Type) (F := fun x y : Type => cat_binprod x y) X Y Z)
       : X * (Y * Z) -> (X * Y) * Z) (x, (y, z))
    = ((x, y), z).
Proof. reflexivity. Qed.

Example right_unitor_binprod_type (X : Type) (x : X)
  : (cate_fun (right_unitor_binprod (A := Type) Unit X) : X * Unit -> X) (x, tt) = x.
Proof. reflexivity. Qed.
