(** Kelly's redundant coherences for a monoidal wild 1-category, and
    lax monoidal functors. Mac Lane's first axioms for a monoidal
    category had three conditions beyond the triangle and the pentagon;
    Kelly showed they follow. The left unitor of a tensor is the
    associator followed by the left unitor tensored on the right; the
    tensor on the left of a right unitor is the associator followed by
    the right unitor of the tensor; and the two unitors agree at the
    unit. A lax monoidal functor carries a natural transformation from
    the tensor of images to the image of a tensor and a morphism
    between the units, compatible with the associators and unitors; the
    transformation is natural in each variable.

    Composition is diagrammatic, as in [WildCore]. The three coherences
    are proved fresh. Tensoring with the unit on either side reflects
    2-cells, since the unitors are natural equivalences, and the
    associator and its tensors with an object cancel; the pentagon,
    triangles and naturality of the associator then close the diagram.
    Coq-HoTT moves equivalences one at a time with its [cate_move]
    lemmas; the second coherence here tensors with the unit on the
    right where Coq-HoTT's proof stays on the left.

    Re-proved from Coq-HoTT WildCat.Monoidal ([left_unitor_associator],
    [right_unitor_associator], [left_unitor_unit_right_unitor_unit],
    [IsMonoidalFunctor], [fmap_tensor], [fmap_unit],
    [fmap_tensor_assoc], [fmap_tensor_left_unitor],
    [fmap_tensor_right_unitor], [fmap_tensor_nat], [fmap_tensor_nat_l],
    [fmap_tensor_nat_r]; the module names no author). The statements
    are Coq-HoTT's. Their attribution to Mac Lane's axioms and Kelly's
    proof comes from Coq-HoTT's comment; those papers were not read.

    Contents:
    1. Kelly's coherences
    2. Monoidal functors

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Monoidal (Kelly's coherences,
    monoidal functors); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 692
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildProd WildEquiv WildEquivMove
  WildBifunctor WildBifunctorCompose WildNatTrans WildNatEquiv WildMonoidal.

Local Open Scope wild_scope.

(** * 1. Kelly's coherences *)

Section Kelly.

  Context {A : Type} (tensor : A -> A -> A) (unit : A) `{IsMonoidal A tensor unit}.

  Local Notation assoc x y z := (cate_fun (wild_associator (F := tensor) x y z)).
  Local Notation lu x := (cate_fun (left_unitor (F := tensor) (unit := unit) x)).
  Local Notation ru x := (cate_fun (right_unitor (F := tensor) (unit := unit) x)).

  (** Tensoring with the unit on the left reflects 2-cells. *)
  Local Definition reflect_left {a b : A} {f g : a $-> b}
    (p : fmap01 tensor unit f $== fmap01 tensor unit g) : f $== g
    := cate_epic_equiv (left_unitor (F := tensor) a) _ f g
         ((isnat_natequiv left_unitor f)^$ $@ (p $@R _) $@ isnat_natequiv left_unitor g).

  (** And on the right. *)
  Local Definition reflect_right {a b : A} {f g : a $-> b}
    (p : fmap10 tensor f unit $== fmap10 tensor g unit) : f $== g
    := cate_epic_equiv (right_unitor (F := tensor) a) _ f g
         ((isnat_natequiv right_unitor f)^$ $@ (p $@R _) $@ isnat_natequiv right_unitor g).

  (** A morphism with a left inverse cancels on the left. *)
  Local Definition cancelL {a b c : A} {u : a $-> b} {v : b $-> a}
    (s : cat_comp v u $== cat_id b) {f g : b $-> c} (p : cat_comp u f $== cat_comp u g)
    : f $== g
    := (cat_idl f)^$ $@ (s^$ $@R f) $@ cat_assoc_opp _ _ _ $@ (v $@L p)
       $@ cat_assoc _ _ _ $@ (s $@R g) $@ cat_idl g.

  Definition left_unitor_associator (x y : A)
    : lu (tensor x y) $== cat_comp (assoc unit x y) (fmap10 tensor (lu x) y).
  Proof.
    apply reflect_left.
    apply (cate_monic_equiv (wild_associator unit x y)).
    refine ((triangle_identity tensor unit unit (tensor x y) $@R _) $@ cat_assoc_opp _ _ _
            $@ (_ $@L wild_associator_nat_l (ru unit) x y) $@ cat_assoc _ _ _
            $@ (pentagon_identity tensor unit unit x y $@R _) $@ _).
    refine (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _) $@ _).
    refine ((_ $@L (_ $@L ((fmap10_comp tensor _ _ y)^$
                           $@ fmap20 tensor (triangle_identity tensor unit unit x)^$ y))) $@ _).
    refine ((_ $@L (wild_associator_nat_m unit (lu x) y)^$) $@ cat_assoc _ _ _ $@ _).
    exact ((fmap01_comp tensor unit _ _)^$ $@R _).
  Defined. (* data: a 2-cell, computed with *)

  Definition right_unitor_associator (x y : A)
    : fmap01 tensor x (ru y) $== cat_comp (assoc x y unit) (ru (tensor x y)).
  Proof.
    apply reflect_right.
    apply (cate_epic_equiv (wild_associator x (tensor y unit) unit)).
    refine (cancelL (u := fmap01 tensor x (assoc y unit unit))
              ((fmap01_comp tensor x _ _)^$ $@ fmap02 tensor x (cate_isretr _)
               $@ fmap01_id tensor x _) _).
    refine ((_ $@L (wild_associator_nat_m x (ru y) unit)^$) $@ cat_assoc _ _ _
            $@ ((fmap01_comp tensor x _ _)^$ $@R _)
            $@ (fmap02 tensor x (triangle_identity tensor unit y unit)^$ $@R _)
            $@ wild_associator_nat_r x y (lu unit)
            $@ (_ $@L triangle_identity tensor unit (tensor x y) unit) $@ cat_assoc _ _ _
            $@ (pentagon_identity tensor x y unit unit $@R _) $@ _).
    exact (cat_assoc_opp _ _ _ $@ (_ $@L cat_assoc_opp _ _ _)
           $@ (_ $@L (_ $@L (fmap10_comp tensor _ _ unit)^$))).
  Defined. (* data: a 2-cell, computed with *)

  Definition left_unitor_unit_right_unitor_unit : lu unit $== ru unit.
  Proof.
    apply reflect_right.
    apply (cate_epic_equiv (wild_associator unit unit unit)).
    refine ((left_unitor_associator unit unit)^$ $@ _
            $@ triangle_identity tensor unit unit unit).
    exact (cate_monic_equiv (left_unitor unit) _ _ _
             (isnat_natequiv left_unitor (lu unit)))^$.
  Defined. (* data: a 2-cell, computed with *)

End Kelly.

(** * 2. Monoidal functors *)

(** A lax monoidal functor between monoidal wild categories. *)
Class IsMonoidalFunctor {A B : Type}
  {tensorA : A -> A -> A} {tensorB : B -> B -> B} {IA : A} {IB : B}
  `{IsMonoidal A tensorA IA, IsMonoidal B tensorB IB}
  (F : A -> B) `{!Is0Functor F, !Is1Functor F} := {
  fmap_tensor
    : WildNatTrans
        (uncurry (fun a b => tensorB (F a) (F b)))
        (uncurry (fun a b => F (tensorA a b))) ;
  fmap_unit : IB $-> F IA ;
  fmap_tensor_assoc (a b c : A)
    : cat_comp (fmap01 tensorB (F a) (fmap_tensor (b, c)))
        (cat_comp (fmap_tensor (a, tensorA b c)) (fmap F (cate_fun (wild_associator a b c))))
      $== cat_comp (cate_fun (wild_associator (F a) (F b) (F c)))
            (cat_comp (fmap10 tensorB (fmap_tensor (a, b)) (F c))
               (fmap_tensor (tensorA a b, c))) ;
  fmap_tensor_left_unitor (a : A)
    : cate_fun (left_unitor (F a))
      $== cat_comp (fmap10 tensorB fmap_unit (F a))
            (cat_comp (fmap_tensor (IA, a)) (fmap F (cate_fun (left_unitor a)))) ;
  fmap_tensor_right_unitor (a : A)
    : cate_fun (right_unitor (F a))
      $== cat_comp (fmap01 tensorB (F a) fmap_unit)
            (cat_comp (fmap_tensor (a, IA)) (fmap F (cate_fun (right_unitor a)))) }.

Arguments fmap_tensor {A B tensorA tensorB IA IB _ _ _ _ _ _ _ _ _ _ _ _ _ _} F {_ _ _}.

Section MonoidalFunctor.

  Context {A B : Type} {tensorA : A -> A -> A} {tensorB : B -> B -> B} {IA : A} {IB : B}
    (F : A -> B) `{IsMonoidalFunctor A B tensorA tensorB IA IB F}.

  Definition fmap_tensor_nat {x x' y y' : A} (f : x $-> x') (g : y $-> y')
    : cat_comp (fmap11 tensorB (fmap F f) (fmap F g)) (fmap_tensor F (x', y'))
      $== cat_comp (fmap_tensor F (x, y)) (fmap F (fmap11 tensorA f g))
    := isnat (fmap_tensor F) (a := (x, y)) (a' := (x', y')) (f, g).

  Definition fmap_tensor_nat_l {x x' : A} (f : x $-> x') (y : A)
    : cat_comp (fmap10 tensorB (fmap F f) (F y)) (fmap_tensor F (x', y))
      $== cat_comp (fmap_tensor F (x, y)) (fmap F (fmap10 tensorA f y))
    := ((fmap12 tensorB _ (fmap_id F y) $@ fmap10_is_fmap11 tensorB _ _)^$ $@R _)
       $@ fmap_tensor_nat f (cat_id y)
       $@ (_ $@L fmap2 F (fmap10_is_fmap11 tensorA f y)).

  Definition fmap_tensor_nat_r (x : A) {y y' : A} (g : y $-> y')
    : cat_comp (fmap01 tensorB (F x) (fmap F g)) (fmap_tensor F (x, y'))
      $== cat_comp (fmap_tensor F (x, y)) (fmap F (fmap01 tensorA x g))
    := ((fmap21 tensorB (fmap_id F x) _ $@ fmap01_is_fmap11 tensorB _ _)^$ $@R _)
       $@ fmap_tensor_nat (cat_id x) g
       $@ (_ $@L fmap2 F (fmap01_is_fmap11 tensorA x g)).

End MonoidalFunctor.

Example fmap_tensor_nat_component {A B : Type} {tensorA : A -> A -> A}
  {tensorB : B -> B -> B} {IA : A} {IB : B}
  (F : A -> B) `{IsMonoidalFunctor A B tensorA tensorB IA IB F}
  {x x' y y' : A} (f : x $-> x') (g : y $-> y')
  : fmap_tensor_nat F f g = isnat (fmap_tensor F) (a := (x, y)) (a' := (x', y')) (f, g)
  := idpath.
