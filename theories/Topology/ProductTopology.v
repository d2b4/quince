(** The product of two topological spaces. The product [prod_subset K L]
    of a subset [K] of [X] and a subset [L] of [Y] holds at [(x, y)]
    when [K x] and [L y] do; a [rectangle] is the product of an open of
    [X] and an open of [Y]. The rectangles are a base ([IsBase]), and
    the topology they generate is the product topology [open_prod] on
    [X * Y]. The projections are continuous, and a map into [X * Y] is
    continuous when its two coordinates are, under [PropResizing] and
    [Univalence].

    Original over Space and Base; the definitions are the textbook ones
    (Badzioch, MTH 427/527 Introduction to Topology I, notes dated
    2018-08-07, Definition 12.6 and Note 12.7 (1), p. 76: the basis of
    rectangles; Proposition 12.8, pp. 76-77: the projections continuous,
    and a map continuous iff its coordinates are, of which this file
    proves the "if" direction; Theorem 15.5, p. 95, uses them).

    Contents:
    1. Products of subsets and rectangles
    2. The product topology
    3. Projections and pairs
    4. Examples

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Base Interior.

Local Open Scope hierarchy_scope.

(** * 1. Products of subsets and rectangles *)

Definition prod_subset {X Y : Type} (K : X -> HProp) (L : Y -> HProp) : X * Y -> HProp
  := fun p => Build_HProp (K (fst p) * L (snd p)).

Section Product.

  Context {X Y : Type} `{Open X, Open Y}.

  (** The index of a rectangle: an open of each factor. *)
  Definition rect_index : Type
    := {U : X -> HProp & is_open U} * {V : Y -> HProp & is_open V}.

  Definition rectangle (j : rect_index) : X * Y -> HProp
    := prod_subset (fst j).1 (snd j).1.

  (** * 2. The product topology *)

  Global Instance isbase_rectangle `{!IsTopology X, !IsTopology Y} : IsBase rectangle.
  Proof.
    split.
    - intro p. exact (tr (((⊤; open_top), (⊤; open_top)); (tt, tt))).
    - intros [[U oU] [V oV]] [[U' oU'] [V' oV']] p [u v] [u' v'].
      refine (tr (((U ⊓ U'; open_meet _ _ oU oU'), (V ⊓ V'; open_meet _ _ oV oV'));
                  (((u, u'), (v, v')), fun q w => _))).
      destruct w as [[a a'] [b b']]. exact ((a, b), (a', b')).
  Qed.

  Definition open_prod : Open (X * Y) := open_base rectangle.

  Definition istopology_prod `{Funext} `{!IsTopology X, !IsTopology Y}
    : @IsTopology (X * Y) open_prod
    := istopology_base rectangle.

  Definition open_rectangle (j : rect_index) : @is_open (X * Y) open_prod (rectangle j)
    := open_base_member rectangle j.

  Lemma open_prod_subset (U : X -> HProp) (V : Y -> HProp) (oU : is_open U) (oV : is_open V)
    : @is_open (X * Y) open_prod (prod_subset U V).
  Proof. exact (open_rectangle ((U; oU), (V; oV))). Qed.

  (** * 3. Projections and pairs *)

  Global Instance continuous_fst `{!IsTopology Y} : @IsContinuous (X * Y) X open_prod _ fst.
  Proof.
    intros U oU p u. refine (tr (((U; oU), (⊤; open_top)); ((u, tt), fun q w => fst w))).
  Qed.

  Global Instance continuous_snd `{!IsTopology X} : @IsContinuous (X * Y) Y open_prod _ snd.
  Proof.
    intros V oV p v. refine (tr (((⊤; open_top), (V; oV)); ((tt, v), fun q w => snd w))).
  Qed.

End Product.

(** A map into the product is continuous when its coordinates are. The
    preimage of an open [W] is a neighbourhood of each of its points,
    through a rectangle inside [W]; that it is then open takes
    Interior's [open_of_neighborhood] and so [PropResizing]. Base's
    [continuous_base] would form the union over all rectangles, whose
    index, the pairs of opens, is a universe above the subsets of [Z],
    which that union must be. *)

Theorem continuous_pair `{PropResizing} `{Univalence} {X Y Z : Type} `{Open X, Open Y}
  `{IsTopology Z} (f : Z -> X) (g : Z -> Y) `{!IsContinuous f, !IsContinuous g}
  : @IsContinuous Z (X * Y) _ open_prod (fun z => (f z, g z)).
Proof.
  intros W oW. apply open_of_neighborhood. intros z w.
  refine (Trunc_functor (-1) _ (oW (f z, g z) w)). intros [[[U oU] [V oV]] [[u v] s]].
  exists (preimage f U ⊓ preimage g V). refine (_, (u, v), fun z' r => s (f z', g z') r).
  exact (open_meet _ _ (continuous_preimage U oU) (continuous_preimage V oV)).
Qed.


(** * 4. Examples *)

Example prod_subset_at {X Y : Type} (K : X -> HProp) (L : Y -> HProp) (x : X) (y : Y)
  : prod_subset K L (x, y) = Build_HProp (K x * L y)
  := idpath.

Example rect_index_at {X Y : Type} `{Open X, Open Y}
  : @rect_index X Y _ _ = ({U : X -> HProp & is_open U} * {V : Y -> HProp & is_open V})%type
  := idpath.

Example rectangle_at {X Y : Type} `{Open X, Open Y} (U : X -> HProp) (V : Y -> HProp)
  (oU : is_open U) (oV : is_open V) (x : X) (y : Y)
  : rectangle ((U; oU), (V; oV)) (x, y) = Build_HProp (U x * V y)
  := idpath.

Example open_prod_at {X Y : Type} `{Open X, Open Y} (W : X * Y -> HProp)
  : @is_open (X * Y) open_prod W
    = forall p, W p -> merely {j : rect_index & (rectangle j p * subset (rectangle j) W)%type}
  := idpath.
