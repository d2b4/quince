(** Monomorphisms from limits. An equalizer is monic, and so is the
    pullback of a monomorphism. The pullback of a cospan is the limit of
    its diagram, and the limit of a wide cospan of monomorphisms, their
    intersection, comes with a monic leg to the common codomain.

    Original, following Riehl, Category Theory in Context, 2nd ed.,
    author's PDF, section 4.7, printed pp. 178-179, where these facts
    are used in the proof of Lemma 4.7.11 without proof.

    Contents:
    1. Equalizers and pullbacks of monomorphisms
    2. Cospans and their limits

    Layer: Categories.
    Dependencies: Category, Diagram, Equalizer, MonicEpi; Combinatorics
    Graph; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Diagram Equalizer MonicEpi.

(** * 1. Equalizers and pullbacks of monomorphisms *)

Lemma ismonic_equalizer {C : PreCategory} {a b E : C} {f g : hom a b} {e : hom E a}
  (h : IsEqualizer f g e) : IsMonic e.
Proof.
  intros z u v p.
  pose (w := cat_comp u e).
  assert (q : cat_comp w f = cat_comp w g).
  { exact (assoc' _ _ _ @ ap (cat_comp u) (fst h) @ assoc _ _ _). }
  exact (ap pr1 (@path_contr _ (snd h z w q) (u; idpath) (v; p^))).
Qed.

Lemma ismonic_pullback {C : PreCategory} {a b c P : C} {f : hom a c} {g : hom b c}
  {p1 : hom P a} {p2 : hom P b} (h : IsPullback f g p1 p2) (m : IsMonic g) : IsMonic p1.
Proof.
  intros z u v p.
  assert (q : cat_comp (cat_comp u p1) f = cat_comp (cat_comp u p2) g).
  { exact (assoc' _ _ _ @ ap (cat_comp u) (fst h) @ assoc _ _ _). }
  assert (r : cat_comp v p2 = cat_comp u p2).
  { apply m.
    refine (assoc' _ _ _ @ ap (cat_comp v) (fst h)^ @ assoc _ _ _ @ _).
    exact (ap (fun w => cat_comp w f) p^ @ q). }
  exact (ap pr1 (@path_contr _ (snd h z _ _ q) (u; (idpath, idpath)) (v; (p^, r)))).
Qed.

(** * 2. Cospans and their limits *)

(** The shape of a wide cospan: a vertex for each member and one more,
    the common codomain, with one edge from each member to it. *)
Definition cospan_graph (T : Type) : PreGraph
  := Build_PreGraph (option T)
       (fun u v => match u, v with Some _, None => Unit | _, _ => Empty end).

Example cospan_graph_edge (T : Type) (t : T)
  : edge (cospan_graph T) (Some t) None = Unit := idpath.

Definition wide_cospan {C : PreCategory} {c : C} {T : Type} (a : T -> C)
  (m : forall t, hom (a t) c) : Diagram (cospan_graph T) C.
Proof.
  snapply (Build_Diagram (cospan_graph T) C
             (fun u => match u with Some t => a t | None => c end)).
  intros [t|] [t'|] e; try exact (Empty_rec e). exact (m t).
Defined. (* data: its arrows are computed with *)

Example wide_cospan_dmor {C : PreCategory} {c : C} {T : Type} (a : T -> C)
  (m : forall t, hom (a t) c) (t : T)
  : dmor (wide_cospan a m) (u := Some t) (v := None) tt = m t := idpath.

Definition cospan_diagram {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c)
  : Diagram (cospan_graph Bool) C
  := wide_cospan (fun u : Bool => if u then a else b)
       (fun u => if u as u' return hom (if u' then a else b) c then f else g).

Example cospan_diagram_false {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c)
  : dmor (cospan_diagram f g) (u := Some false) (v := None) tt = g := idpath.

Section CospanLimit.

  Context {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c)
    (L : Limit (cospan_diagram f g)).

  Local Notation l := (cone_mor (lim_cone L)).

  (** A commuting square on the cospan, a cone over its diagram. *)
  Definition square_cone {z : C} (h : hom z a) (k : hom z b) (p : cat_comp h f = cat_comp k g)
    : Cone (cospan_diagram f g) z.
  Proof.
    srapply (Build_Cone _ C (cospan_diagram f g) z
               (fun u => match u with Some true => h | Some false => k
                                 | None => cat_comp h f end)).
    intros [[|]|] [[|]|] e; try exact (Empty_rec e).
    - reflexivity.
    - exact p^.
  Defined. (* data: its legs are computed with *)

  Example square_cone_false {z : C} (h : hom z a) (k : hom z b)
    (p : cat_comp h f = cat_comp k g)
    : cone_mor (square_cone h k p) (Some false) = k := idpath.

  Lemma ispullback_limit : IsPullback f g (l (Some true)) (l (Some false)).
  Proof.
    split.
    - exact (cone_comm (lim_cone L) (u := Some true) (v := None) tt
             @ (cone_comm (lim_cone L) (u := Some false) (v := None) tt)^).
    - intros z h k p.
      snapply (@contr_retract _ _ (lim_is L z (square_cone h k p))).
      + intros [u e]. exact (u; (e (Some true), e (Some false))).
      + intros [u [e1 e2]]. exists u. intros [[|]|].
        * exact e1.
        * exact e2.
        * refine (ap (cat_comp u) (cone_comm (lim_cone L) (u := Some true) (v := None) tt)^
                  @ assoc _ _ _ @ _).
          exact (ap (fun w => cat_comp w f) e1).
      + intros [u [e1 e2]]. reflexivity.
  Qed.

End CospanLimit.

(** The intersection of a family of monomorphisms is monic into their
    codomain. *)
Lemma ismonic_wide_pullback {C : PreCategory} {c : C} {T : Type} (a : T -> C)
  (m : forall t, hom (a t) c) (mm : forall t, IsMonic (m t)) (L : Limit (wide_cospan a m))
  : IsMonic (cone_mor (lim_cone L) None).
Proof.
  intros z u v p. apply (lim_unique L). intros [t|].
  - apply (mm t).
    refine (assoc' _ _ _ @ ap (cat_comp u) (cone_comm (lim_cone L) (u := Some t) (v := None) tt)
            @ p @ _).
    exact (ap (cat_comp v) (cone_comm (lim_cone L) (u := Some t) (v := None) tt)^ @ assoc _ _ _).
  - exact p.
Qed.
