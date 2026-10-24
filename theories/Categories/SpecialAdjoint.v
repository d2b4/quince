(** The special adjoint functor theorem. Let [G : C -> D] be continuous,
    with [C] complete, well-powered by a family of subobject
    representatives at each object, and with a coseparating family [k]
    indexed by a type no larger than [C]'s hom-types. Then [G] has a
    left adjoint. The category under each [d : D] is complete (Lemma
    A.2); a morphism there is monic exactly when its part in [C] is,
    the converse because the projection to [C] preserves the kernel
    pair; so the subobject representatives of [C] give those under
    [d], and the objects [(k j, f)] over every [f : d -> G (k j)] form
    a coseparating family under [d]. The initial-object lemma gives an
    initial object under each [d], a reflection of [d], and reflections
    at every [d] form a left adjoint.

    Original, following Riehl, Category Theory in Context, 2nd edition,
    the author's PDF, Theorem 4.7.10, printed p. 178, and its proof,
    printed p. 179. The subobjects are representatives given up to mere
    isomorphism, so the reflection is built without choice.

    Contents:
    1. Monomorphisms under an object
    2. Well-powering and coseparating family under an object
    3. The special adjoint functor theorem

    Layer: Categories.
    Dependencies: Category, Iso, Functor, Comma, Adjunction, Diagram,
    Chain, Continuity, MonicEpi, Terminal, Reflection, Under,
    LimitMonic, SpecialInitial; Combinatorics Graph; Hierarchy
    Operations, Notations; HoTT Basics, Types, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Iso Functor Comma Adjunction Diagram Chain
  Continuity MonicEpi Terminal Reflection Under LimitMonic SpecialInitial.

(** * 1. Monomorphisms under an object *)

(** Two morphisms under [d] are equal when their parts in [C] are. *)
Lemma path_under_mor {C D : PreCategory} (G : Functor C D) {d : D} {x y : under G d}
  (m n : hom x y) : snd m.1 = snd n.1 -> m = n.
Proof.
  intro e. apply path_comma_mor. exact (path_prod' (path_contr _ _) e).
Qed.

(** The projection reflects monomorphisms. *)
Lemma ismonic_under_reflect {C D : PreCategory} (G : Functor C D) {d : D} {x y : under G d}
  (m : hom x y) : IsMonic (snd m.1) -> IsMonic m.
Proof.
  intros mm z g h p. apply path_under_mor. apply mm. exact (ap (fun n => snd n.1) p).
Qed.

Section UnderMonic.

  Universes uo uh vo.

  Context `{Funext} {C : PreCategory@{uo uh}} {D : PreCategory@{vo uh}} (G : Functor C D)
    (lim : HasLimits C) (cont : PreservesLimits G) (d : D).

  (** A commuting square on the projection of a cospan under [d], a
      cone over that projection. *)
  Definition under_square_cone {x y z : under G d} (m : hom x z) (n : hom y z) {w : C}
    (g : hom w x.2.1) (h : hom w y.2.1) (p : cat_comp g (snd m.1) = cat_comp h (snd n.1))
    : Cone (map_diagram (under_pr G d) (cospan_diagram m n)) w.
  Proof.
    srapply (Build_Cone _ C (map_diagram (under_pr G d) (cospan_diagram m n)) w
               (fun u => match u with Some true => g | Some false => h
                                 | None => cat_comp g (snd m.1) end)).
    intros [[|]|] [[|]|] e; try exact (Empty_rec e).
    - reflexivity.
    - exact p^.
  Defined. (* data: its legs are computed with *)

  Example under_square_cone_true {x y z : under G d} (m : hom x z) (n : hom y z) {w : C}
    (g : hom w x.2.1) (h : hom w y.2.1) (p : cat_comp g (snd m.1) = cat_comp h (snd n.1))
    : cone_mor (under_square_cone m n g h p) (Some true) = g := idpath.

  (** The projection preserves monomorphisms: the kernel pair of a
      monomorphism under [d], taken by Lemma A.2, has equal legs, and
      its part in [C] is the kernel pair there. *)
  Lemma ismonic_under_pr2 {x y : under G d} (m : hom x y) : IsMonic m -> IsMonic (snd m.1).
  Proof.
    intros mm w g h p.
    pose (L := haslimits_under G lim cont d _ (cospan_diagram m m)).
    pose (LC := lim _ (map_diagram (under_pr G d) (cospan_diagram m m))).
    assert (e : cone_mor (lim_cone L) (Some true) = cone_mor (lim_cone L) (Some false)).
    { apply mm.
      exact (cone_comm (lim_cone L) (u := Some true) (v := None) tt
             @ (cone_comm (lim_cone L) (u := Some false) (v := None) tt)^). }
    pose (K := under_square_cone m m g h p).
    refine ((lim_arrow_comm LC K (Some true))^ @ _ @ lim_arrow_comm LC K (Some false)).
    exact (ap (cat_comp (lim_arrow LC K)) (ap (fun n => snd n.1) e)).
  Qed.

  (** * 2. Well-powering and coseparating family under an object *)

  (** The subobjects of [x] under [d]: a representative [s] of a
      subobject of [x]'s object in [C], with a factorisation of [x]'s
      structure map through [G s]. *)
  Definition wellpowering_under (W : WellPowering (C := C))
    : WellPowering@{_ uh _ _} (C := under G d).
  Proof.
    intro x.
    snapply (Build_SubobjectFamily (under G d) x
               {t : sub_index (W x.2.1) & {f : hom d (G (sub_ob (W x.2.1) t))
                  & cat_comp f (fmor G (sub_arrow (W x.2.1) t)) = x.2.2}}
               (fun i => under_ob G i.2.1)
               (fun i => under_mor G (under_ob G i.2.1) x (sub_arrow (W x.2.1) i.1) i.2.2)).
    - intro i. apply ismonic_under_reflect. exact (sub_monic _ i.1).
    - intros a m mm.
      refine (Trunc_functor (-1) _ (sub_all (W x.2.1) a.2.1 (snd m.1) (ismonic_under_pr2 m mm))).
      intros [t [u e]].
      pose (q := assoc' _ _ _ @ ap (cat_comp a.2.2) ((fmor_comp G _ _)^ @ ap (fmor G) e)
                 @ (m.2)^ @ id_left _).
      exists (t; (cat_comp a.2.2 (fmor G u); q)).
      snrefine (Build_Iso _ _ _ (under_mor G a (under_ob G (cat_comp a.2.2 (fmor G u))) u idpath)
                  (Build_IsIso _ _ _ _
                     (under_mor G (under_ob G (cat_comp a.2.2 (fmor G u))) a (iso_inv (iso_is_iso u)) _) _ _);
         _).
      + exact (assoc' _ _ _ @ ap (cat_comp a.2.2) ((fmor_comp G _ _)^
               @ ap (fmor G) (iso_sect (iso_is_iso u)) @ fmor_id G _) @ id_right _).
      + apply path_under_mor. exact (iso_sect (iso_is_iso u)).
      + apply path_under_mor. exact (iso_retr (iso_is_iso u)).
      + apply path_under_mor. exact e.
  Defined. (* data: its representatives are computed with *)

  Example wellpowering_under_ob (W : WellPowering (C := C)) (x : under G d)
    (i : sub_index (wellpowering_under W x))
    : (sub_ob (wellpowering_under W x) i).2.1 = sub_ob (W x.2.1) i.1 := idpath.

End UnderMonic.

(** The objects [(k j, f)] over every [f : d -> G (k j)] are a
    coseparating family under [d]: a map [y -> k j] in [C] is a
    morphism under [d] to [(k j, y's structure map then G of it)]. *)
Lemma iscoseparating_under {C D : PreCategory} (G : Functor C D) {I : Type} (k : I -> C)
  (cs : IsCoseparating k) (d : D)
  : IsCoseparating (C := under G d)
      (fun jf : {j : I & hom d (G (k j))} => under_ob G jf.2).
Proof.
  intros x y f g p. apply path_under_mor. apply cs. intros j h.
  exact (ap (fun n => snd n.1)
           (p (j; cat_comp y.2.2 (fmor G h)) (under_mor G y (under_ob G _) h idpath))).
Qed.

(** * 3. The special adjoint functor theorem *)

Section SAFT.

  Universes uo uh vo.

  Context `{Funext} {C : PreCategory@{uo uh}} {D : PreCategory@{vo uh}} (G : Functor C D)
    (lim : HasLimits C) (cont : PreservesLimits G) (W : WellPowering (C := C))
    {I : Type@{uh}} (k : I -> C) (cs : IsCoseparating k).

  (** The initial object under [d], the intersection of all subobjects
      of the product of the coseparating family under [d]. *)
  Definition saft_reflection (d : D) : Reflection G d
    := reflection_of_initial G
         (isinitial_saft_meet (haslimits_under G lim cont d) (wellpowering_under G lim cont d W)
            (fun jf : {j : I & hom d (G (k j))} => under_ob G jf.2)
            (iscoseparating_under G k cs d)).

  Example saft_reflection_ob (d : D)
    : refl_ob (saft_reflection d)
      = (saft_meet (haslimits_under G lim cont d) (wellpowering_under G lim cont d W)
           (fun jf : {j : I & hom d (G (k j))} => under_ob G jf.2)).2.1
    := idpath.

  (** Riehl's Theorem 4.7.10. *)
  Theorem special_adjoint_functor : Adjunction (reflections_functor saft_reflection) G.
  Proof.
    exact (reflections_adjunction saft_reflection).
  Defined. (* data: its unit and counit are computed with *)

End SAFT.
