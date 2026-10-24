(** Weakly initial families and the initial-object lemma. A limit of the
    diagram of two parallel arrows is their equalizer. A family [s] of
    objects is weakly initial when every object merely receives a map
    from some member. The limit [0] of the full diagram on such a
    family, with every morphism between members as an edge, is initial
    once [C] has equalizers out of [0]: for [f, g : 0 -> c] equalized by
    [i : E -> 0], a map [h : sⱼ -> E] gives the endomorphism
    [pⱼ · h · i] of [0], which commutes with every leg since
    [h · i · pₖ] is an edge of the diagram, so it is the identity and
    [f = g]. The maps out of [0] are then a proposition, and weak
    initiality merely gives one, so there is exactly one.

    Original, following Leinster, Basic Category Theory, arXiv:1612.09375v2
    (Cambridge Studies in Advanced Mathematics 143), Lemma A.1, printed
    p. 172, which is the heart of the general adjoint functor theorem
    (Theorem 6.3.10). Leinster chooses the map [h]; here weak initiality
    is mere, and the goal [f = g] is a proposition, so no choice is
    needed. Diagrammatic composition: [pⱼ · h · i] is Leinster's
    [i h pⱼ].

    Contents:
    1. Equalizers from limits
    2. Weakly initial families
    3. The initial-object lemma

    Layer: Categories.
    Dependencies: Category, Diagram, Equalizer, Terminal; Combinatorics
    Graph; Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Diagram Equalizer Terminal.

(** * 1. Equalizers from limits *)

Record EqualizerOf {C : PreCategory} {a b : C} (f g : hom a b) := {
  eq_ob : C ;
  eq_arrow : hom eq_ob a ;
  eq_is : IsEqualizer f g eq_arrow }.

Arguments eq_ob {C a b f g} _.
Arguments eq_arrow {C a b f g} _.
Arguments eq_is {C a b f g} _.

(** Two vertices, [true] and [false], and two edges from [true] to [false]. *)
Definition parallel_graph : PreGraph
  := Build_PreGraph Bool (fun u v => if u then (if v then Empty else Bool) else Empty).

Definition parallel_diagram {C : PreCategory} {a b : C} (f g : hom a b)
  : Diagram parallel_graph C
  := Build_Diagram parallel_graph C (fun u => if u then a else b)
       (fun u v => match u, v with
                   | true, false => fun e => if e then f else g
                   | true, true => Empty_rec
                   | false, _ => Empty_rec end).

Example parallel_diagram_false {C : PreCategory} {a b : C} (f g : hom a b)
  : dmor (parallel_diagram f g) (u := true) (v := false) false = g
  := idpath.

Section EqualizerOfLimit.

  Context {C : PreCategory} {a b : C} {f g : hom a b} (L : Limit (parallel_diagram f g)).

  Local Notation l := (cone_mor (lim_cone L)).

  (** The cone over the parallel pair from a map that equalizes it. *)
  Definition parallel_cone {c : C} (h : hom c a) (p : cat_comp h f = cat_comp h g)
    : Cone (parallel_diagram f g) c.
  Proof.
    snapply Build_Cone.
    - intro u. destruct u; [exact h | exact (cat_comp h f)].
    - intros [|] [|] e; try destruct e.
      + reflexivity.
      + exact p^.
  Defined. (* data: its legs are computed with *)

  Example parallel_cone_true {c : C} (h : hom c a) (p : cat_comp h f = cat_comp h g)
    : cone_mor (parallel_cone h p) true = h
    := idpath.

  Lemma isequalizer_limit : IsEqualizer f g (l true).
  Proof.
    split.
    - exact (cone_comm (lim_cone L) (u := true) (v := false) true
             @ (cone_comm (lim_cone L) (u := true) (v := false) false)^).
    - intros c h p. snapply Build_Contr.
      + exact (lim_arrow L (parallel_cone h p); lim_arrow_comm L _ true).
      + intros [k q]. srapply path_sigma_hprop. apply (lim_unique L). intros [|].
        * exact (lim_arrow_comm L (parallel_cone h p) true @ q^).
        * refine (lim_arrow_comm L (parallel_cone h p) false @ _). cbn.
          refine (ap (fun w => cat_comp w f) q^ @ assoc' _ _ _ @ _).
          exact (ap (cat_comp k) (cone_comm (lim_cone L) (u := true) (v := false) true)).
  Qed.

  Definition equalizer_of_limit : EqualizerOf f g
    := Build_EqualizerOf C a b f g _ _ isequalizer_limit.

End EqualizerOfLimit.

Example equalizer_of_limit_arrow {C : PreCategory} {a b : C} {f g : hom a b}
  (L : Limit (parallel_diagram f g))
  : eq_arrow (equalizer_of_limit L) = cone_mor (lim_cone L) true
  := idpath.

(** * 2. Weakly initial families *)

Definition IsWeaklyInitialFamily {C : PreCategory} {I : Type} (s : I -> C) : Type
  := forall c : C, merely {i : I & hom (s i) c}.

(** The full diagram on a family: its members, and every morphism between them. *)
Definition family_graph {C : PreCategory} {I : Type} (s : I -> C) : PreGraph
  := Build_PreGraph I (fun i j => hom (s i) (s j)).

Definition family_diagram {C : PreCategory} {I : Type} (s : I -> C) : Diagram (family_graph s) C
  := Build_Diagram (family_graph s) C s (fun i j h => h).

Example family_diagram_dmor {C : PreCategory} {I : Type} (s : I -> C) {i j : I}
  (h : hom (s i) (s j))
  : dmor (family_diagram s) (u := i) (v := j) h = h
  := idpath.

(** A single object is weakly initial when every object receives a map from it. *)
Example isweaklyinitial_initial {C : PreCategory} {z : C} (hz : IsInitial z)
  : IsWeaklyInitialFamily (fun _ : Unit => z)
  := fun c => tr (tt; @center _ (hz c)).

(** * 3. The initial-object lemma *)

Section InitialObject.

  Context {C : PreCategory} {I : Type} (s : I -> C) (w : IsWeaklyInitialFamily s)
    (L : Limit (family_diagram s))
    (E : forall (c : C) (f g : hom (lim_ob L) c), EqualizerOf f g).

  Local Notation p := (cone_mor (lim_cone L)).

  Lemma hom_limit_family_hprop (c : C) : IsHProp (hom (lim_ob L) c).
  Proof.
    apply hprop_allpath. intros f g.
    pose proof (w (eq_ob (E c f g))) as m. strip_truncations. destruct m as [j h].
    set (i := eq_arrow (E c f g)).
    assert (u : cat_comp (cat_comp (p j) h) i = cat_id (lim_ob L)).
    { apply (lim_unique L). intro k.
      refine (assoc' _ _ _ @ assoc' _ _ _ @ _ @ (id_left _)^).
      exact (cone_comm (lim_cone L) (u := j) (v := k) (cat_comp h (cat_comp i (p k)))). }
    refine ((id_left f)^ @ ap (fun y => cat_comp y f) u^ @ assoc' _ _ _ @ _).
    refine (ap (cat_comp _) (fst (eq_is (E c f g))) @ assoc _ _ _ @ _).
    exact (ap (fun y => cat_comp y g) u @ id_left g).
  Qed.

  Theorem isinitial_limit_family : IsInitial (lim_ob L).
  Proof.
    intro c. pose proof (hom_limit_family_hprop c) as hp. apply (contr_inhabited_hprop _).
    pose proof (w c) as m. strip_truncations. destruct m as [j h].
    exact (cat_comp (p j) h).
  Qed.

End InitialObject.
