(** Finite products of compact spaces are compact (Tychonoff's theorem
    for finite products). In the product topology of ProductTopology,
    the product [prod_subset K L] of a compact subset [K] of [X] and a
    compact subset [L] of [Y] is compact ([compact_prod_top]), and so
    is the product of finitely many compact spaces
    ([compact_fin_prod]).

    The proof is the tube lemma ([tube_top]). For a point [x] of [K],
    each point [(x, y)] of [{x} × L] lies in a rectangle inside a member
    of the cover; the second factors of these rectangles cover [L],
    finitely many do, and the meet [W] of their first factors is an
    open neighbourhood of [x] whose tube [W × L] finitely many members
    of the cover hold. Finitely many of the [W]s cover [K], and the
    lists of their tubes, joined, cover [K × L]. No choice is used:
    every choice is made under a truncation. The product of [n.+1]
    spaces is the product of the first [n] and the last one.

    Original over ProductTopology and Compact: CompactProduct's metric
    proof, with rectangles for balls. Badzioch, MTH 427/527 Introduction
    to Topology I, notes dated 2018-08-07, Theorem 15.5, p. 95 (two
    factors, by the tube lemma), and Corollary 15.6, p. 96 (finitely
    many, by induction). ProductMetric compares the metric case.

    Contents:
    1. Finite meets along a list
    2. The tube lemma
    3. Products of compact subsets
    4. Finite products
    5. Examples

    Layer: Topology.
    Dependencies: Space, Base, ProductTopology, Metric, RealMetric,
    Compact, CompactInterval, CompactBox; Reals Axioms, Dist;
    Combinatorics ListConcat; Hierarchy List, ListTheory, FinSets,
    Operations, Notations, Orders, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import List ListTheory FinSets Operations Notations
  Orders HPropLattice Subsets.
From Quince.Combinatorics Require Import ListConcat.
From Quince.Reals Require Import Axioms Dist.
From Quince.Topology Require Import Space Base ProductTopology Metric RealMetric Compact
  CompactInterval CompactBox.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Finite meets along a list *)

Fixpoint list_meet {X A : Type} (V : A -> X -> HProp) (l : list A) : X -> HProp
  := match l with
     | nil => ⊤
     | cons a m => V a ⊓ list_meet V m
     end.

Lemma list_meet_proj {X A : Type} (V : A -> X -> HProp) (l : list A) (x : X)
  (m : list_meet V l x) (a : A) (i : InList a l)
  : V a x.
Proof.
  induction l as [| b l IH]; [destruct i |].
  destruct i as [p | i].
  - destruct p. exact (fst m).
  - exact (IH (snd m) i).
Qed.

Lemma list_meet_intro {X A : Type} (V : A -> X -> HProp) (l : list A) (x : X)
  (h : forall a, InList a l -> V a x)
  : list_meet V l x.
Proof.
  induction l as [| b l IH]; [exact tt |].
  exact (h b (inl idpath), IH (fun a i => h a (inr i))).
Qed.

Lemma open_list_meet {X A : Type} `{IsTopology X} (V : A -> X -> HProp)
  (oV : forall a, is_open (V a)) (l : list A)
  : is_open (list_meet V l).
Proof.
  induction l as [| b l IH]; [exact open_top |]. exact (open_meet _ _ (oV b) IH).
Qed.

(** * 2. The tube lemma *)

Section Tube.

  Context {X Y : Type} `{Open X, Open Y}.

  (** The members of a list [l] of indices hold the tube [W × L]. *)
  Definition tube_top_covered {I : Type} (U : I -> X * Y -> HProp) (L : Y -> HProp)
    (W : X -> HProp) (l : list I) : Type
    := forall x' y, W x' -> L y -> merely {i : I & (InList i l * U i (x', y))%type}.

  Lemma tube_top `{!IsTopology X} {I : Type} (U : I -> X * Y -> HProp)
    (oU : forall i, @is_open (X * Y) open_prod (U i))
    (L : Y -> HProp) (cL : IsCompact L) (x : X)
    (c : forall y, L y -> merely {i : I & U i (x, y)})
    : merely {W : X -> HProp & {l : list I & (is_open W * W x * tube_top_covered U L W l)%type}}.
  Proof.
    pose (J := {i : I & {y : Y & {j : rect_index
                                  & (rectangle j (x, y) * subset (rectangle j) (U i))%type}}}).
    refine (Trunc_functor (-1) _
              (cL J (fun k => (snd k.2.2.1).1) (fun k => (snd k.2.2.1).2) _)).
    - intros [l hl]. exists (list_meet (fun k : J => (fst k.2.2.1).1) l), (list_map pr1 l).
      refine (open_list_meet _ (fun k => (fst k.2.2.1).2) l, _, _).
      + apply list_meet_intro. intros k _. exact (fst (fst k.2.2.2)).
      + intros x' y w ly. refine (Trunc_functor (-1) _ (hl y ly)). intros [k [ik v]].
        exists k.1. split; [exact (inlist_map pr1 l k ik) |].
        exact (snd k.2.2.2 (x', y) (list_meet_proj _ l x' w k ik, v)).
    - intros y ly. refine (Trunc_rec _ (c y ly)). intros [i u].
      refine (Trunc_functor (-1) _ (oU i (x, y) u)). intros [j [r s]].
      exact ((i; (y; (j; (r, s)))); snd r).
  Qed.

  (** * 3. Products of compact subsets *)

  Theorem compact_prod_top `{!IsTopology X} (K : X -> HProp) (L : Y -> HProp)
    (cK : IsCompact K) (cL : IsCompact L)
    : @IsCompact (X * Y) open_prod (prod_subset K L).
  Proof.
    intros I U oU c.
    pose (T := {x : X & {W : X -> HProp & {l : list I
                 & (is_open W * W x * tube_top_covered U L W l)%type}}}).
    refine (Trunc_functor (-1) _ (cK T (fun t => t.2.1) (fun t => fst (fst t.2.2.2)) _)).
    - intros [ts hts]. exists (flat_map (fun t : T => t.2.2.1) ts).
      intros [x' y] [kx ly]. refine (Trunc_rec _ (hts x' kx)). intros [t [it w]].
      refine (Trunc_functor (-1) _ (snd t.2.2.2 x' y w ly)). intros [i [il u]].
      exact (i; (inlist_flat_map _ ts t i it il, u)).
    - intros x kx.
      refine (Trunc_functor (-1) _ (tube_top U oU L cL x (fun y ly => c (x, y) (kx, ly)))).
      intros [W [l [[oW wx] h]]]. exact ((x; (W; (l; (oW, wx, h)))); wx).
  Qed.

End Tube.

(** * 4. Finite products

    The product of [n.+1] spaces is the product of the first [n] and
    the last; the product of none is [Unit], with its one topology. *)

Fixpoint fin_prod (n : nat) : (Fin n -> Type) -> Type
  := match n with
     | O => fun _ => Unit
     | S n => fun X => (fin_prod n (fun i => X (inl i)) * X (inr tt))%type
     end.

Fixpoint open_fin_prod (n : nat) : forall (X : Fin n -> Type), (forall i, Open (X i))
  -> Open (fin_prod n X)
  := match n with
     | O => fun X _ => open_discrete Unit
     | S n => fun X oX => @open_prod _ _ (open_fin_prod n (fun i => X (inl i)) (fun i => oX (inl i)))
                                        (oX (inr tt))
     end.

Definition istopology_fin_prod `{Funext} (n : nat) (X : Fin n -> Type)
  (oX : forall i, Open (X i)) (t : forall i, @IsTopology (X i) (oX i))
  : @IsTopology (fin_prod n X) (open_fin_prod n X oX).
Proof.
  induction n as [| n IH].
  - exact (istopology_discrete Unit).
  - exact (@istopology_prod _ _ _ _ _ (IH _ _ (fun i => t (inl i))) (t (inr tt))).
Qed.

Lemma compact_unit `{Open Unit} : IsCompact (⊤ : Unit -> HProp).
Proof.
  intros I U _ c. refine (Trunc_functor (-1) _ (c tt tt)). intros [i u].
  refine (cons i nil; fun x _ => _). destruct x. exact (tr (i; (inl idpath, u))).
Qed.

Theorem compact_fin_prod `{Funext} (n : nat) (X : Fin n -> Type) (oX : forall i, Open (X i))
  (t : forall i, @IsTopology (X i) (oX i))
  (c : forall i, @IsCompact (X i) (oX i) ⊤)
  : @IsCompact (fin_prod n X) (open_fin_prod n X oX) ⊤.
Proof.
  induction n as [| n IH].
  - exact compact_unit.
  - pose proof (istopology_fin_prod n _ _ (fun i => t (inl i))).
    refine (compact_ext _ _ (compact_prod_top _ _ (IH _ _ (fun i => t (inl i)) (fun i => c (inl i)))
                               (c (inr tt))) _ _).
    + intros p _. exact tt.
    + intros p _. exact (tt, tt).
Qed.

(** * 5. Examples *)

Example list_meet_cons {X A : Type} (V : A -> X -> HProp) (a : A) (l : list A)
  : list_meet V (cons a l) = V a ⊓ list_meet V l
  := idpath.

Example fin_prod_two (X : Fin 2 -> Type)
  : fin_prod 2 X = ((Unit * X (inl (inr tt))) * X (inr tt))%type
  := idpath.

(** The product of two closed intervals of [R] is compact in the product
    topology: [compact_prod_top] applies to Topology's compact sets at
    their own universes. *)
Example compact_square `{Funext} `{ExcludedMiddle} (a b c d : R)
  : @IsCompact (R * R) (@open_prod R R open_R open_R)
      (prod_subset (closed_interval a b) (closed_interval c d))
  := @compact_prod_top R R open_R open_R (istopology_metric Rdist) _ _
       (compact_interval a b) (compact_interval c d).

Example tube_top_covered_at {X Y I : Type} (U : I -> X * Y -> HProp) (L : Y -> HProp)
  (W : X -> HProp) (l : list I)
  : tube_top_covered U L W l
    = forall x' y, W x' -> L y -> merely {i : I & (InList i l * U i (x', y))%type}
  := idpath.

Example open_fin_prod_one (X : Fin 1 -> Type) (oX : forall i, Open (X i))
  : open_fin_prod 1 X oX = @open_prod Unit (X (inr tt)) (open_discrete Unit) (oX (inr tt))
  := idpath.
