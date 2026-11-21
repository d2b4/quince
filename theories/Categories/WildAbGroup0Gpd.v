(** Abelian groups in 0-groupoids: a 0-groupoid with an addition, a
    zero and a negation whose abelian group laws hold up to morphisms
    of the 0-groupoid rather than up to paths, so that the hom-types of
    a wild 1-category can carry them without function extensionality.
    The operations are 0-functors; addition on either side and negation
    are equivalences of 0-groupoids, which gives cancellation and the
    moves of a term across an equation. An abelian group in Hierarchy's
    sense, with paths as morphisms, is an example. Homomorphisms are in
    [WildAbEnriched].

    The laws of [IsAbGroup_0gpd] are redundant, as Coq-HoTT's are: the
    right unit and right inverse laws follow from the left ones and
    commutativity, and are kept so that no proof needs commutativity
    for them.

    Re-proved from Coq-HoTT WildCat.AbEnriched ([IsAbGroup_0gpd],
    [inv_V_gg_0gpd], [inv_g_Vg_0gpd], [inv_gg_V_0gpd], [inv_gV_g_0gpd],
    [inv_inv_0gpd], [zerogpd_0gpd], [left_op_0gpd], [right_op_0gpd],
    [inv_0gpd] and their equivalences, [cancelL_0gpd], [cancelR_0gpd],
    [inv_unit_0gpd], the sixteen [move*_0gpd], [inverse_r_homotopy_0gpd],
    [inverse_l_homotopy_0gpd], [mon_unit_l_inv_0gpd],
    [mon_unit_r_inv_0gpd]; the module names no author). The operations are Hierarchy's [Plus], [Zero] and [Neg]
    where Coq-HoTT uses its [SgOp], [MonUnit] and [Inverse]. Coq-HoTT
    rewrites with [WildCat.SetoidRewrite]; here every 2-cell is
    composed by hand. The example of a Hierarchy abelian group is
    Quince's own.

    Contents:
    1. 0-groupoid abelian groups
    2. The operations as equivalences of 0-groupoids
    3. Cancellation and moves
    4. Abelian groups with paths

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.AbEnriched (`IsAbGroup_0gpd`,
    the operations as equivalences, cancellation and moves); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 344 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Categories Require Import Category WildCore WildPaths WildEquiv WildBifunctor
  WildFunctorCat
  WildZeroGpd.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. 0-groupoid abelian groups *)

Class IsAbGroup_0gpd (A : Type) `{Is0Gpd A} := {
  plus_0gpd :: Plus A ;
  zero_0gpd :: Zero A ;
  neg_0gpd :: Neg A ;
  is0bifunctor_plus_0gpd :: Is0Bifunctor (@plus A plus_0gpd) ;
  is0functor_neg_0gpd :: Is0Functor (@neg A neg_0gpd) ;
  assoc_0gpd : forall a b c : A, (a + b) + c $== a + (b + c) ;
  unit_l_0gpd : forall a : A, 0 + a $== a ;
  unit_r_0gpd : forall a : A, a + 0 $== a ;
  neg_l_0gpd : forall a : A, - a + a $== 0 ;
  neg_r_0gpd : forall a : A, a - a $== 0 ;
  comm_0gpd : forall a b : A, a + b $== b + a }.

Section Lemmas.

  Context {A : Type} `{IsAbGroup_0gpd A} (x y : A).

  Definition inv_V_gg_0gpd : - x + (x + y) $== y
    := (assoc_0gpd _ _ _)^$ $@ fmap10 plus (neg_l_0gpd x) y $@ unit_l_0gpd y.

  Definition inv_g_Vg_0gpd : x + (- x + y) $== y
    := (assoc_0gpd _ _ _)^$ $@ fmap10 plus (neg_r_0gpd x) y $@ unit_l_0gpd y.

  Definition inv_gg_V_0gpd : (x + y) - y $== x
    := assoc_0gpd _ _ _ $@ fmap01 plus x (neg_r_0gpd y) $@ unit_r_0gpd x.

  Definition inv_gV_g_0gpd : (x - y) + y $== x
    := assoc_0gpd _ _ _ $@ fmap01 plus x (neg_l_0gpd y) $@ unit_r_0gpd x.

  Definition inv_inv_0gpd : - (- x) $== x
    := (unit_r_0gpd _)^$ $@ fmap01 plus (- - x) (neg_l_0gpd x)^$
         $@ (assoc_0gpd _ _ _)^$ $@ fmap10 plus (neg_l_0gpd (- x)) x $@ unit_l_0gpd x.

End Lemmas.

(** * 2. The operations as equivalences of 0-groupoids *)

Definition zerogpd_0gpd (A : Type) `{IsAbGroup_0gpd A} : ZeroGpd
  := Build_ZeroGpd A _ _ _ _.

Definition left_op_0gpd {A : Type} `{IsAbGroup_0gpd A} (a : A)
  : hom (zerogpd_0gpd A) (zerogpd_0gpd A)
  := Build_Fun01' (A := A) (B := A) (fun b => a + b) (fun _ _ p => fmap01 plus a p).

Definition right_op_0gpd {A : Type} `{IsAbGroup_0gpd A} (a : A)
  : hom (zerogpd_0gpd A) (zerogpd_0gpd A)
  := Build_Fun01' (A := A) (B := A) (fun b => b + a) (fun _ _ p => fmap10 plus p a).

Definition neg_op_0gpd {A : Type} `{IsAbGroup_0gpd A}
  : hom (zerogpd_0gpd A) (zerogpd_0gpd A)
  := Build_Fun01 (A := A) (B := A) neg.

Example left_op_0gpd_apply {A : Type} `{IsAbGroup_0gpd A} (a b : A)
  : left_op_0gpd a b = a + b
  := idpath.

(** Addition on the left, addition on the right and negation are
    equivalences, each with the inverse operation as inverse. *)
Definition left_op_0gpd' {A : Type} `{IsAbGroup_0gpd A} (a : A)
  : zerogpd_0gpd A $<~> zerogpd_0gpd A
  := cate_adjointify (left_op_0gpd a) (left_op_0gpd (- a))
       (inv_g_Vg_0gpd a) (inv_V_gg_0gpd a).

Definition right_op_0gpd' {A : Type} `{IsAbGroup_0gpd A} (a : A)
  : zerogpd_0gpd A $<~> zerogpd_0gpd A
  := cate_adjointify (right_op_0gpd a) (right_op_0gpd (- a))
       (fun b => inv_gV_g_0gpd b a) (fun b => inv_gg_V_0gpd b a).

Definition neg_op_0gpd' {A : Type} `{IsAbGroup_0gpd A}
  : zerogpd_0gpd A $<~> zerogpd_0gpd A
  := cate_adjointify neg_op_0gpd neg_op_0gpd inv_inv_0gpd inv_inv_0gpd.

(** * 3. Cancellation and moves *)

(** None of these uses commutativity. *)

Section GroupProperties.

  Context {A : Type} `{IsAbGroup_0gpd A}.

  Definition cancelL_0gpd (a b c : A) (p : a + b $== a + c) : b $== c
    := isinj_equiv_0gpd (left_op_0gpd' a) p.

  Definition cancelR_0gpd (a b c : A) (p : b + a $== c + a) : b $== c
    := isinj_equiv_0gpd (right_op_0gpd' a) p.

  Definition inv_unit_0gpd : - 0 $== 0
    := (unit_l_0gpd (- 0))^$ $@ neg_r_0gpd 0.

  Definition moveL_gM_0gpd {a b c : A} (p : a - c $== b) : a $== b + c
    := moveL_equiv_M_0gpd (right_op_0gpd' c) p.

  Definition moveL_Mg_0gpd {a b c : A} (p : - b + a $== c) : a $== b + c
    := moveL_equiv_M_0gpd (left_op_0gpd' b) p.

  Definition moveR_gM_0gpd {a b c : A} (p : a $== c - b) : a + b $== c
    := moveR_equiv_M_0gpd (right_op_0gpd' b) p.

  Definition moveR_Mg_0gpd {a b c : A} (p : b $== - a + c) : a + b $== c
    := moveR_equiv_M_0gpd (left_op_0gpd' a) p.

  (** The inverses of the previous four. *)
  Definition moveR_gV_0gpd {a b c : A} (p : a $== c + b) : a - b $== c
    := moveR_equiv_V_0gpd (right_op_0gpd' b) p.

  Definition moveR_Vg_0gpd {a b c : A} (p : b $== a + c) : - a + b $== c
    := moveR_equiv_V_0gpd (left_op_0gpd' a) p.

  Definition moveL_gV_0gpd {a b c : A} (p : a + c $== b) : a $== b - c
    := moveL_equiv_V_0gpd (right_op_0gpd' c) p.

  Definition moveL_Vg_0gpd {a b c : A} (p : b + a $== c) : a $== - b + c
    := moveL_equiv_V_0gpd (left_op_0gpd' b) p.

  (** Versions with the unit. *)
  Definition moveL_0M_0gpd {a b : A} (p : a - b $== 0) : a $== b
    := moveL_gM_0gpd p $@ unit_l_0gpd _.

  Definition moveL_M0_0gpd {a b : A} (p : - b + a $== 0) : a $== b
    := moveL_Mg_0gpd p $@ unit_r_0gpd _.

  Definition moveL_0V_0gpd {a b : A} (p : a + b $== 0) : a $== - b
    := moveL_gV_0gpd p $@ unit_l_0gpd _.

  Definition moveL_V0_0gpd {a b : A} (p : b + a $== 0) : a $== - b
    := moveL_Vg_0gpd p $@ unit_r_0gpd _.

  Definition moveR_0M_0gpd {a b : A} (p : 0 $== b - a) : a $== b
    := (unit_l_0gpd _)^$ $@ moveR_gM_0gpd p.

  Definition moveR_M0_0gpd {a b : A} (p : 0 $== - a + b) : a $== b
    := (unit_r_0gpd _)^$ $@ moveR_Mg_0gpd p.

  Definition moveR_0V_0gpd {a b : A} (p : 0 $== b + a) : - a $== b
    := (unit_l_0gpd _)^$ $@ moveR_gV_0gpd p.

  Definition moveR_V0_0gpd {a b : A} (p : 0 $== a + b) : - a $== b
    := (unit_r_0gpd _)^$ $@ moveR_Vg_0gpd p.

  (** Equal things have zero difference. *)
  Definition inverse_r_homotopy_0gpd {a b : A} (p : a $== b) : a - b $== 0
    := fmap01 plus a (fmap neg p)^$ $@ neg_r_0gpd a.

  Definition inverse_l_homotopy_0gpd {a b : A} (p : a $== b) : - a + b $== 0
    := fmap01 plus (- a) p^$ $@ neg_l_0gpd a.

  (** Subtracting zero. *)
  Definition mon_unit_l_inv_0gpd {a : A} : a - 0 $== a
    := moveR_gV_0gpd (unit_r_0gpd a)^$.

  Definition mon_unit_r_inv_0gpd {a : A} : - 0 + a $== a
    := moveR_Vg_0gpd (unit_l_0gpd a)^$.

End GroupProperties.

(** * 4. Abelian groups with paths *)

(** An abelian group of Hierarchy, with paths as its morphisms, is a
    0-groupoid abelian group. *)
Section Paths.

  Local Existing Instance hom_paths.

  Definition isabgroup_0gpd_paths {A : Type} (op : A -> A -> A) (e : A) (i : A -> A)
    `{!IsAbGroup op e i}
    : IsAbGroup_0gpd A.
  Proof.
    snapply (Build_IsAbGroup_0gpd A _ _ _ _ op e i).
    - exact (Build_Is0Bifunctor'' op (f01 := fun a b b' p => ap (op a) p)
               (f10 := fun b a a' p => ap (fun x => op x b) p)).
    - intros a a' p; exact (ap i p).
    - intros a b c; exact (sg_assoc a b c)^.
    - exact monoid_unit_l.
    - exact monoid_unit_r.
    - exact group_inv_l.
    - exact group_inv_r.
    - exact abgroup_comm.
  Defined. (* data: an abelian group structure, computed with *)

End Paths.

Example isabgroup_0gpd_paths_plus {A : Type} (op : A -> A -> A) (e : A) (i : A -> A)
  `{!IsAbGroup op e i} (a b : A)
  : @plus A (@plus_0gpd A _ _ _ _ (isabgroup_0gpd_paths op e i)) a b = op a b
  := idpath.
