(** Constructions on pointed partial orders: equalizers of strict
    monotone maps, dependent products, and the pointed order of strict
    monotone maps between two pointed orders.

    Translated from UniMath.OrderTheory.Posets.PointedPosets
    (Niels van der Weide), sections 6 to 8, into the Coq-HoTT
    foundation.  Split from PointedPartialOrder.v for the file-size
    budget.

    Contents:
    1. Equalizers [equalizer_ppo]
    2. Dependent products [depfun_ppo]
    3. The pointed order of strict monotone maps
       [strict_monotone_map_ppo]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.PointedPosets
    (sections 6-8); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 529
    upstream lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import PartialOrder MonotoneMaps PointedPartialOrder.

(** * 1. Equalizers *)

Section Equalizer.

  Context {X Y : Type} {RX : PointedPartialOrder X} {RY : PointedPartialOrder Y}
    {f g : X -> Y} (Hf : is_strict_monotone RX RY f) (Hg : is_strict_monotone RX RY g).

  Local Instance ishset_equalizer_target : IsHSet Y := ishset_partial_order RY.

  Definition equalizer_ppo : PointedPartialOrder { x : X & f x = g x } :=
    Build_PointedPartialOrder (equalizer_partial_order RX f g)
      (ppo_bottom RX; snd Hf @ (snd Hg)^)
      (fun y => ppo_is_bottom RX y.1).

  Definition equalizer_pr1_is_strict_monotone : is_strict_monotone equalizer_ppo RX pr1 :=
    (equalizer_pr1_is_monotone_po RX f g, idpath).

  Definition equalizer_map_is_strict_monotone {W : Type} (RW : PointedPartialOrder W)
      {h : W -> X} (Hh : is_strict_monotone RW RX h) (e : forall w, f (h w) = g (h w))
    : is_strict_monotone RW equalizer_ppo (fun w => (h w; e w)) :=
    (equalizer_map_is_monotone_po RX f g RW (fst Hh) e,
     path_sigma_hprop (h (ppo_bottom RW); e _) (ppo_bottom RX; snd Hf @ (snd Hg)^) (snd Hh)).

End Equalizer.

(** * 2. Dependent products *)

Section DepProduct.

  Context `{Funext} {I : Type} {Y : I -> Type} (RY : forall i, PointedPartialOrder (Y i)).

  Definition depfun_ppo : PointedPartialOrder (forall i, Y i) :=
    Build_PointedPartialOrder (depfun_partial_order RY) (fun i => ppo_bottom (RY i))
      (fun f i => ppo_is_bottom (RY i) (f i)).

  Definition depfun_pr_is_strict_monotone (i : I)
    : is_strict_monotone depfun_ppo (RY i) (fun f => f i) :=
    (depfun_pr_is_monotone_po RY i, idpath).

  Definition depfun_pair_is_strict_monotone {W : Type} {RW : PointedPartialOrder W}
      (fs : forall i, W -> Y i) (Hfs : forall i, is_strict_monotone RW (RY i) (fs i))
    : is_strict_monotone RW depfun_ppo (fun w i => fs i w) :=
    (depfun_pair_is_monotone_po fs (fun i => fst (Hfs i)),
     path_forall _ _ (fun i => snd (Hfs i))).

End DepProduct.

(** * 3. The pointed order of strict monotone maps *)

Section FunctionOrder.

  Context `{Funext} {X Y : Type} (RX : PointedPartialOrder X) (RY : PointedPartialOrder Y).

  Definition strict_monotone_map_rel (f g : StrictMonotoneMap RX RY) : Type :=
    forall x, RY (f x) (g x).

  Definition strict_monotone_map_partial_order : PartialOrder (StrictMonotoneMap RX RY).
  Proof.
    refine (make_partial_order strict_monotone_map_rel _ _ _).
    - constructor.
      + intros f x. exact (po_refl RY _).
      + intros f g h p q x. exact (po_trans RY (p x) (q x)).
    - intros f g p q. apply path_strict_monotone_map. intro x.
      exact (po_antisymm RY (p x) (q x)).
  Defined. (* data: its value is computed with *)

  Definition const_bottom_smm : StrictMonotoneMap RX RY :=
    Build_StrictMonotoneMap _ (const_bottom_is_strict_monotone RX RY).

  Definition strict_monotone_map_ppo : PointedPartialOrder (StrictMonotoneMap RX RY) :=
    Build_PointedPartialOrder strict_monotone_map_partial_order const_bottom_smm
      (fun f x => ppo_is_bottom RY (f x)).

End FunctionOrder.
