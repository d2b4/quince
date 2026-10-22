(** Type-indexed products of DCPOs: dependent functions ordered
    pointwise form a DCPO with pointwise suprema, the evaluations and
    the pairing of a family of maps are Scott-continuous, and the
    construction specialises to function DCPOs, the DCPO of subtypes
    of a type, and the DCPO of monotone maps.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Products
    (Niels van der Weide) into the Coq-HoTT foundation.

    Contents:
    1. The pointwise order and its suprema
    2. The product DCPO [depfun_dcpo] and its universal property
    3. The pointed version [depfun_pdcpo]
    4. Function DCPOs [funset_dcpo] and the subtype DCPO
    5. Monotone maps [MonotoneMapDCPO], the [MonotoneMap]s of the
       underlying partial orders, and their DCPO [monotone_map_dcpo]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, MonotoneMaps,
    ScottContinuous, ScottContinuousMaps, SubDCPO, HPropDCPO, HoTT Basics,
    Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets LeastUpperBounds DCPOs MonotoneMaps ScottContinuous
  ScottContinuousMaps SubDCPO HPropDCPO.

Local Open Scope dcpo_scope.

(** * 1. The pointwise order and its suprema *)

Section DepProduct.

  Context `{Funext} {I : Type} (D : I -> DCPO).

  Definition depfun_rel : Relation (forall i, D i) :=
    fun f g => forall i, f i ⊑ g i.

  Global Instance preorder_depfun_rel : PreOrder depfun_rel.
  Proof.
    constructor.
    - intros f i. reflexivity.
    - intros f g h p q i. exact (transitivity (p i) (q i)).
  Qed.

  Global Instance ishprop_depfun_rel (f g : forall i, D i)
    : IsHProp (depfun_rel f g).
  Proof.
    unfold depfun_rel. exact _.
  Qed.

  Lemma antisymm_depfun_rel (f g : forall i, D i)
    : depfun_rel f g -> depfun_rel g f -> f = g.
  Proof.
    intros p q. apply path_forall. intro i.
    exact (dcpo_antisymm (D i) _ _ (p i) (q i)).
  Qed.

  (** Evaluating a directed family of functions at a point. *)
  Definition app_directed_set (E : DirectedSet depfun_rel) (i : I)
    : DirectedSet (dcpo_rel (D i)) :=
    Build_DirectedSet (ds_index E) (fun e => ds_map E e i)
      (is_directed_comp (fun f => f i) (fun f g p => p i) (ds_is_directed E)).

  Definition pointwise_lub (E : DirectedSet depfun_rel) : forall i, D i :=
    fun i => dcpo_lub (app_directed_set E i).

  Lemma is_lub_pointwise_lub (E : DirectedSet depfun_rel)
    : is_least_upperbound depfun_rel (ds_map E) (pointwise_lub E).
  Proof.
    split.
    - intros e i. exact (le_dcpo_lub (app_directed_set E i) e).
    - intros f Hf i. apply dcpo_lub_le. intro e. exact (Hf e i).
  Qed.

  (** * 2. The product DCPO and its universal property *)

  Lemma is_dcpo_depfun : is_dcpo depfun_rel.
  Proof.
    intros J E HE.
    exists (pointwise_lub (Build_DirectedSet J E HE)).
    exact (is_lub_pointwise_lub (Build_DirectedSet J E HE)).
  Defined. (* data: the least upper bounds, which later proofs reduce *)

  Definition depfun_dcpo : DCPO :=
    make_dcpo (forall i, D i) depfun_rel _ antisymm_depfun_rel _ is_dcpo_depfun.

  Lemma depfun_pr_is_scott_continuous (i : I)
    : is_scott_continuous (fun f : depfun_dcpo => f i : D i).
  Proof.
    apply (is_scott_continuous_chosen_lub (fun f : depfun_dcpo => f i : D i)
             (fun f g p => p i)).
    intro E. apply dcpo_lub_eq_cofinal.
    - intro e. exists e. reflexivity.
    - intro e. exists e. reflexivity.
  Qed.

  Definition depfun_pr_scm (i : I) : ScottContinuousMap depfun_dcpo (D i) :=
    Build_ScottContinuousMap _ (depfun_pr_is_scott_continuous i).

  Lemma depfun_map_is_scott_continuous {W : DCPO}
      (fs : forall i, ScottContinuousMap W (D i))
    : is_scott_continuous (fun w : W => ((fun i => fs i w) : depfun_dcpo)).
  Proof.
    apply (is_scott_continuous_chosen_lub
             (fun w : W => ((fun i => fs i w) : depfun_dcpo))
             (fun a b p i => scm_monotone (fs i) p)).
    intro E. apply path_forall. intro i.
    refine (scm_on_lub (fs i) E @ dcpo_lub_eq_cofinal _ _).
    - intro e. exists e. reflexivity.
    - intro e. exists e. reflexivity.
  Qed.

  Definition depfun_map_scm {W : DCPO} (fs : forall i, ScottContinuousMap W (D i))
    : ScottContinuousMap W depfun_dcpo :=
    Build_ScottContinuousMap _ (depfun_map_is_scott_continuous fs).

End DepProduct.

(** * 3. The pointed version *)

Section DepProductPointed.

  Context `{Funext} {I : Type} (D : I -> PointedDCPO).

  Definition depfun_pdcpo : PointedDCPO :=
    Build_PointedDCPO (depfun_dcpo (fun i => D i)) (fun i => pdcpo_bottom (D i))
      (fun f i => pdcpo_is_bottom (D i) (f i)).

  Definition depfun_pr_sscm (i : I) : StrictScottContinuousMap depfun_pdcpo (D i) :=
    Build_StrictScottContinuousMap
      (depfun_pr_scm (fun i => D i) i : depfun_pdcpo -> D i)
      (scm_is_scott_continuous (depfun_pr_scm (fun i => D i) i), idpath).

  Definition depfun_map_sscm {W : PointedDCPO}
      (fs : forall i, StrictScottContinuousMap W (D i))
    : StrictScottContinuousMap W depfun_pdcpo :=
    Build_StrictScottContinuousMap
      (depfun_map_scm (fun i => D i) (fun i => fs i) : W -> depfun_pdcpo)
      (scm_is_scott_continuous (depfun_map_scm (fun i => D i) (fun i => fs i)),
       path_forall _ _ (fun i => sscm_on_bot (fs i))).

End DepProductPointed.

(** * 4. Function DCPOs and the subtype DCPO *)

Definition funset_dcpo `{Funext} (A : Type) (X : DCPO) : DCPO :=
  depfun_dcpo (fun _ : A => X).

Definition funset_pdcpo `{Funext} (A : Type) (X : PointedDCPO) : PointedDCPO :=
  depfun_pdcpo (fun _ : A => X).

(** The subtypes of a type, ordered by pointwise implication. *)
Definition subtype_pdcpo `{Univalence} (A : Type) : PointedDCPO :=
  funset_pdcpo A hprop_pdcpo.

(** * 5. The DCPO of monotone maps *)

(** A monotone map between DCPOs is a monotone map between their
    partial orders, a [MonotoneMap] of [MonotoneMaps]; [MonotoneMapDCPO],
    its constructor and its projections [mm_fun] and [mm_monotone] name
    it at DCPOs. The DCPO structure on it is the sub-DCPO of the function
    space, transported along the equivalence with the record (standards:
    hierarchy.md, "Sigma types are not packaging"). *)
Notation MonotoneMapDCPO X Y := (MonotoneMap (dcpo_partial_order X) (dcpo_partial_order Y)).

Definition Build_MonotoneMapDCPO `{Funext} {X Y : DCPO} (f : X -> Y) (Hf : is_monotone f)
  : MonotoneMapDCPO X Y
  := Build_MonotoneMap f Hf.

Notation mm_fun := monotone_map_fun (only parsing).
Notation mm_monotone := monotone_map_monotone (only parsing).

Example mm_fun_build `{Funext} {X Y : DCPO} (f : X -> Y) (Hf : is_monotone f) (x : X)
  : mm_fun (Build_MonotoneMapDCPO f Hf) x = f x
  := idpath.

Section MonotoneMapDCPO.

  Context `{Funext} (X Y : DCPO).

  Lemma lub_is_monotone (E : DirectedSet (dcpo_rel (funset_dcpo X Y)))
      (HE : forall e, is_monotone (ds_map E e : X -> Y))
    : is_monotone (dcpo_lub E : X -> Y).
  Proof.
    intros x y p.
    change (dcpo_lub (app_directed_set _ E x) ⊑ dcpo_lub (app_directed_set _ E y)).
    apply dcpo_lub_le. intro e.
    exact (transitivity (HE e x y p) (le_dcpo_lub (app_directed_set _ E y) e)).
  Qed.

  Definition monotone_map_sub_dcpo : DCPO :=
    sub_dcpo (funset_dcpo X Y) (fun f => Build_HProp (is_monotone (f : X -> Y)))
      lub_is_monotone.

  Definition issig_monotone_map_dcpo
    : { f : X -> Y & is_monotone f } <~> MonotoneMapDCPO X Y := ltac:(issig).

  Definition monotone_map_dcpo : DCPO :=
    equiv_dcpo monotone_map_sub_dcpo (equiv_inverse issig_monotone_map_dcpo).

  (** The order is pointwise. *)
  Example monotone_map_dcpo_le (f g : monotone_map_dcpo)
    : (f ⊑ g) = (forall x, mm_fun f x ⊑ mm_fun g x).
  Proof.
    reflexivity.
  Qed.

End MonotoneMapDCPO.
