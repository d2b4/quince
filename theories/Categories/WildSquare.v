(** Squares of morphisms in a wild 1-category: a square with top [f10],
    left [f01], right [f21] and bottom [f12] is a 2-cell from top then
    right to left then bottom. Degenerate squares, transposition,
    horizontal and vertical pasting, inverses of squares along
    equivalences, whiskering, moving a morphism around a corner, and the
    image of a square under a 1-functor.

    Composition is diagrammatic: [Square f01 f21 f10 f12] is
    [cat_comp f10 f21 $== cat_comp f01 f12], which Coq-HoTT writes
    [f21 $o f10 $== f12 $o f01]. The variable names keep Coq-HoTT's grid:
    [xij] is the object in column [i] and row [j], and a morphism is
    named by the midpoint of its ends.

    Re-proved from Coq-HoTT WildCat.Square ([Square], [Build_Square],
    [gpdhom_square], [hdeg_square], [vdeg_square], [hrefl], [vrefl],
    [transpose], [hconcat], [vconcat], [hinverse], [hconcatL],
    [hconcatR], [vconcatL], [vconcatR], [vinverse], [whiskerTL],
    [whiskerBR], [whiskerBL], [whiskerLB], [whiskerTR], [whiskerRT],
    [move_bottom_left], [move_left_bottom], [move_right_top],
    [move_top_right], [fmap_square]; the module names no author). The
    whiskerings by an equivalence cancel with the lemmas of
    [WildEquiv] named for the diagrammatic composite.

    Contents:
    1. Squares, degenerate squares and pasting
    2. Squares and equivalences

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.WildCat.Square; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 165 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category WildCore WildEquiv WildEquivMove.

Local Open Scope wild_scope.

(** * 1. Squares, degenerate squares and pasting *)

Definition Square {A : Type} `{Is1Cat A} {x00 x20 x02 x22 : A}
  (f01 : hom x00 x02) (f21 : hom x20 x22) (f10 : hom x00 x20) (f12 : hom x02 x22) : Type
  := cat_comp f10 f21 $== cat_comp f01 f12.

(** A square is its 2-cell. [Square] is a definition, so a square
    passed where a 2-cell is expected goes through [gpdhom_square]: the
    hom of the hom-type is a definitional class, and unification would
    otherwise read [Square] itself as the graph. *)
Definition Build_Square {A : Type} `{Is1Cat A} {x00 x20 x02 x22 : A}
  {f01 : hom x00 x02} {f21 : hom x20 x22} {f10 : hom x00 x20} {f12 : hom x02 x22}
  (p : cat_comp f10 f21 $== cat_comp f01 f12)
  : Square f01 f21 f10 f12
  := p.

Definition gpdhom_square {A : Type} `{Is1Cat A} {x00 x20 x02 x22 : A}
  {f01 : hom x00 x02} {f21 : hom x20 x22} {f10 : hom x00 x20} {f12 : hom x02 x22}
  (s : Square f01 f21 f10 f12)
  : cat_comp f10 f21 $== cat_comp f01 f12
  := s.

Section Squares.

  Context {A : Type} `{Is1Cat A} {x x' x00 x20 x40 x02 x22 x42 x04 x24 : A}
    {f10 f10' : hom x00 x20} {f30 : hom x20 x40}
    {f12 f12' : hom x02 x22} {f32 : hom x22 x42} {f14 : hom x04 x24}
    {f01 f01' : hom x00 x02} {f21 f21' : hom x20 x22} {f41 : hom x40 x42}
    {f03 : hom x02 x04} {f23 : hom x22 x24}.

  Definition hdeg_square {f f' : hom x x'} (p : f $== f')
    : Square f f' (cat_id x) (cat_id x')
    := cat_idl f' $@ p^$ $@ (cat_idr f)^$.

  Definition vdeg_square {f f' : hom x x'} (p : f $== f')
    : Square (cat_id x) (cat_id x') f f'
    := cat_idr f $@ p $@ (cat_idl f')^$.

  Definition hrefl (f : hom x x') : Square f f (cat_id x) (cat_id x')
    := hdeg_square (cat_id f).

  Definition vrefl (f : hom x x') : Square (cat_id x) (cat_id x') f f
    := vdeg_square (cat_id f).

  Definition transpose (s : Square f01 f21 f10 f12) : Square f10 f12 f01 f21
    := (gpdhom_square s)^$.

  Definition hconcat (s : Square f01 f21 f10 f12) (t : Square f21 f41 f30 f32)
    : Square f01 f41 (cat_comp f10 f30) (cat_comp f12 f32)
    := cat_assoc_opp _ _ _ $@ (f10 $@L gpdhom_square t) $@ cat_assoc _ _ _ $@ (gpdhom_square s $@R f32)
         $@ cat_assoc_opp _ _ _.

  Definition vconcat (s : Square f01 f21 f10 f12) (t : Square f03 f23 f12 f14)
    : Square (cat_comp f01 f03) (cat_comp f21 f23) f10 f14
    := cat_assoc _ _ _ $@ (gpdhom_square s $@R f23) $@ cat_assoc_opp _ _ _ $@ (f01 $@L gpdhom_square t)
         $@ cat_assoc _ _ _.

  Definition hconcatL (p : f01' $== f01) (s : Square f01 f21 f10 f12)
    : Square f01' f21 f10 f12
    := gpdhom_square s $@ (p^$ $@R f12).

  Definition hconcatR (s : Square f01 f21 f10 f12) (p : f21' $== f21)
    : Square f01 f21' f10 f12
    := (f10 $@L p) $@ gpdhom_square s.

  Definition vconcatL (p : f10' $== f10) (s : Square f01 f21 f10 f12)
    : Square f01 f21 f10' f12
    := (p $@R f21) $@ gpdhom_square s.

  Definition vconcatR (s : Square f01 f21 f10 f12) (p : f12' $== f12)
    : Square f01 f21 f10 f12'
    := gpdhom_square s $@ (f01 $@L p^$).

  Definition whiskerTL {f : hom x x00} (s : Square f01 f21 f10 f12)
    : Square (cat_comp f f01) f21 (cat_comp f f10) f12
    := cat_assoc_opp _ _ _ $@ (f $@L gpdhom_square s) $@ cat_assoc _ _ _.

  Definition whiskerBR {f : hom x22 x} (s : Square f01 f21 f10 f12)
    : Square f01 (cat_comp f21 f) f10 (cat_comp f12 f)
    := cat_assoc _ _ _ $@ (gpdhom_square s $@R f) $@ cat_assoc_opp _ _ _.

  Definition move_bottom_left {g : hom x00 x} {g' : hom x x02}
    (s : Square (cat_comp g g') f21 f10 f12)
    : Square g f21 f10 (cat_comp g' f12)
    := gpdhom_square s $@ cat_assoc_opp _ _ _.

  Definition move_left_bottom {g : hom x02 x} {g' : hom x x22}
    (s : Square f01 f21 f10 (cat_comp g g'))
    : Square (cat_comp f01 g) f21 f10 g'
    := gpdhom_square s $@ cat_assoc _ _ _.

  Definition move_right_top {g : hom x00 x} {g' : hom x x20}
    (s : Square f01 f21 (cat_comp g g') f12)
    : Square f01 (cat_comp g' f21) g f12
    := cat_assoc _ _ _ $@ gpdhom_square s.

  Definition move_top_right {g : hom x20 x} {g' : hom x x22}
    (s : Square f01 (cat_comp g g') f10 f12)
    : Square f01 g' (cat_comp f10 g) f12
    := cat_assoc_opp _ _ _ $@ gpdhom_square s.

End Squares.

Notation "s $@h t" := (hconcat s t) : wild_scope.
Notation "s $@v t" := (vconcat s t) : wild_scope.
Notation "s $@hR p" := (hconcatR s p) : wild_scope.
Notation "s $@hL p" := (hconcatL p s) : wild_scope.
Notation "s $@vR p" := (vconcatR s p) : wild_scope.
Notation "s $@vL p" := (vconcatL p s) : wild_scope.

Example square_hrefl {A : Type} `{Is1Cat A} {x x' : A} (f : hom x x')
  : Square f f (cat_id x) (cat_id x') = (cat_comp (cat_id x) f $== cat_comp f (cat_id x'))
  := idpath.

Definition fmap_square {A B : Type} `{Is1Cat A} `{Is1Cat B} (F : A -> B)
  `{!Is0Functor F, !Is1Functor F} {x00 x20 x02 x22 : A}
  {f01 : hom x00 x02} {f21 : hom x20 x22} {f10 : hom x00 x20} {f12 : hom x02 x22}
  (s : Square f01 f21 f10 f12)
  : Square (fmap F f01) (fmap F f21) (fmap F f10) (fmap F f12)
  := (fmap_comp F _ _)^$ $@ fmap2 F (gpdhom_square s) $@ fmap_comp F _ _.

(** * 2. Squares and equivalences *)

(** A square whose top and bottom are equivalences turns around. *)
Definition hinverse {A : Type} `{HasEquivs A} {x00 x20 x02 x22 : A}
  {f01 : hom x00 x02} {f21 : hom x20 x22}
  (e10 : x00 $<~> x20) (e12 : x02 $<~> x22)
  (s : Square f01 f21 (cate_fun e10) (cate_fun e12))
  : Square f21 f01 (cate_fun e10^-1$) (cate_fun e12^-1$)
  := (cat_idr _)^$ $@ (_ $@L (cate_issect e12)^$) $@ cat_assoc _ _ _
       $@ ((cat_assoc_opp _ _ _ $@ (_ $@L (gpdhom_square s)^$) $@ compose_V_hh e10 f21) $@R _).

Definition vinverse {A : Type} `{HasEquivs A} {x00 x20 x02 x22 : A}
  {f10 : hom x00 x20} {f12 : hom x02 x22}
  (e01 : x00 $<~> x02) (e21 : x20 $<~> x22)
  (s : Square (cate_fun e01) (cate_fun e21) f10 f12)
  : Square (cate_fun e01^-1$) (cate_fun e21^-1$) f12 f10
  := transpose (hinverse e01 e21 (transpose s)).

Section SquaresEquiv.

  Context {A : Type} `{HasEquivs A} {x x00 x20 x02 x22 : A}
    {f10 : hom x00 x20} {f12 : hom x02 x22} {f01 : hom x00 x02} {f21 : hom x20 x22}.

  Definition whiskerBL {e : x $<~> x02} (s : Square f01 f21 f10 f12)
    : Square (cat_comp f01 (cate_fun e^-1$)) f21 f10 (cat_comp (cate_fun e) f12)
    := gpdhom_square s $@ (f01 $@L (compose_V_hh e f12)^$) $@ cat_assoc _ _ _.

  Definition whiskerLB {e : x02 $<~> x} (s : Square f01 f21 f10 f12)
    : Square (cat_comp f01 (cate_fun e)) f21 f10 (cat_comp (cate_fun e^-1$) f12)
    := gpdhom_square s $@ (f01 $@L (compose_h_Vh e f12)^$) $@ cat_assoc _ _ _.

  Definition whiskerTR {e : x20 $<~> x} (s : Square f01 f21 f10 f12)
    : Square f01 (cat_comp (cate_fun e^-1$) f21) (cat_comp f10 (cate_fun e)) f12
    := cat_assoc_opp _ _ _ $@ (f10 $@L compose_h_Vh e f21) $@ gpdhom_square s.

  Definition whiskerRT {e : x $<~> x20} (s : Square f01 f21 f10 f12)
    : Square f01 (cat_comp (cate_fun e) f21) (cat_comp f10 (cate_fun e^-1$)) f12
    := cat_assoc_opp _ _ _ $@ (f10 $@L compose_V_hh e f21) $@ gpdhom_square s.

End SquaresEquiv.

Notation "s ^h$" := (hinverse _ _ s) : wild_scope.
Notation "s ^v$" := (vinverse _ _ s) : wild_scope.
