(** The partial order of monotone maps between two partial orders,
    ordered pointwise, with evaluation and currying monotone.

    Translated from UniMath.OrderTheory.Posets.MonotoneFunctions
    (Niels van der Weide), section 4, into the Coq-HoTT foundation.
    Split from MonotoneMaps.v for the file-size budget.

    Contents:
    1. The pointwise order [monotone_map_partial_order]
    2. Evaluation [eval_monotone_map]
    3. Currying [lam_monotone_map]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.Posets.MonotoneFunctions
    (section 4); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 355 upstream
    lines; mechanical.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.OrderTheory Require Import PartialOrder MonotoneMaps.

Section MonotoneMapOrder.

  Context `{Funext} {X Y : Type} (RX : PartialOrder X) (RY : PartialOrder Y).

  (** * 1. The pointwise order *)

  Definition monotone_map_rel (f g : MonotoneMap RX RY) : Type :=
    forall x, RY (f x) (g x).

  Definition monotone_map_partial_order : PartialOrder (MonotoneMap RX RY).
  Proof.
    refine (make_partial_order monotone_map_rel _ _ _).
    - constructor.
      + intros f x. exact (po_refl RY _).
      + intros f g h p q x. exact (po_trans RY (p x) (q x)).
    - intros f g p q. apply path_monotone_map. intro x. exact (po_antisymm RY (p x) (q x)).
  Defined. (* data: its value is computed with *)

  (** * 2. Evaluation *)

  Lemma eval_is_monotone_po
    : is_monotone_po (prod_partial_order RX monotone_map_partial_order) RY
        (fun xf => snd xf (fst xf)).
  Proof.
    intros [x f] [y g] [p q]. cbn in *.
    exact (po_trans RY (q x) (monotone_map_monotone g _ _ p)).
  Qed.

  Definition eval_monotone_map
    : MonotoneMap (prod_partial_order RX monotone_map_partial_order) RY :=
    Build_MonotoneMap _ eval_is_monotone_po.

  (** * 3. Currying *)

  Section Lam.

    Context {Z : Type} {RZ : PartialOrder Z}
      (f : MonotoneMap (prod_partial_order RX RZ) RY).

    Definition lam_monotone_map_at (z : Z) : MonotoneMap RX RY :=
      Build_MonotoneMap (fun x => f (x, z))
        (fun x1 x2 p => monotone_map_monotone f (x1, z) (x2, z) (p, po_refl RZ z)).

    Lemma lam_is_monotone_po
      : is_monotone_po RZ monotone_map_partial_order lam_monotone_map_at.
    Proof.
      intros z1 z2 p x.
      exact (monotone_map_monotone f (x, z1) (x, z2) (po_refl RX x, p)).
    Qed.

    Definition lam_monotone_map : MonotoneMap RZ monotone_map_partial_order :=
      Build_MonotoneMap lam_monotone_map_at lam_is_monotone_po.

    Example lam_monotone_map_eval (x : X) (z : Z)
      : eval_monotone_map (x, lam_monotone_map z) = f (x, z) := idpath.

  End Lam.

End MonotoneMapOrder.
