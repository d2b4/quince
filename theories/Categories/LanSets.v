(** The pointwise left Kan extension of a set-valued functor. Under
    Funext, for [P : C₁ -> C₂] and [F : C₁ -> Set], the value of the
    extension at [x] is the colimit of [F] over the comma category
    [P ↓ x]: triples [(c, f, u)] with [f : P c -> x] and [u : F c],
    quotiented by [(c, P g · f, u) ~ (c', f, F g u)] for [g : c -> c'].
    A morphism [h : x -> x'] acts by postcomposition, and [u ↦ (c, 1, u)]
    is the unit. Every [s : F => G P] factors through it by
    [(c, f, u) ↦ G f (s_c u)], and uniquely, so this is a left Kan
    extension.

    Translated from UniMath CategoryTheory.LeftKanExtension ([lan_point],
    [lan_mor], [lan], [lan_commute]; the module names no author) into
    the Coq-HoTT foundation; reproved for sets with the colimit written
    as the kernel's set quotient, not taken from a general colimit
    construction. The factorisation of section 3 is the universal
    property upstream obtains through the counit of
    [lan_precomposition_are_adjoints]; upstream's [lan_nat_trans], the
    extension of [F => G] to the extensions of [F] and [G], is not
    ported.

    Contents:
    1. The extension at an object, and its functoriality
    2. The unit
    3. The universal property

    Layer: Categories.

    Provenance: UniMath; module UniMath.CategoryTheory.LeftKanExtension;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 668 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Reflection KanExtension.

Section LanSets.

  Context `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (F : Functor C1 hset_precategory).

  (** * 1. The extension at an object, and its functoriality *)

  Definition lan_triple (x : C2) : Type := {c : C1 & hom (P c) x * F c}.

  Definition lan_rel (x : C2) (a b : lan_triple x) : Type
    := {g : hom a.1 b.1 & (fst a.2 = cat_comp (fmor P g) (fst b.2)) * (fmor F g (snd a.2) = snd b.2)}.

  Definition lan_ob (x : C2) : HSet := Build_HSet (Quotient (lan_rel x)).

  Definition lan_class {x : C2} (c : C1) (f : hom (P c) x) (u : F c) : lan_ob x
    := class_of (lan_rel x) (c; (f, u)).

  Definition lan_fmor {x x' : C2} (h : hom x x') : lan_ob x -> lan_ob x'.
  Proof.
    srapply (Quotient_rec (lan_rel x) (lan_ob x')
               (fun a => lan_class a.1 (cat_comp (fst a.2) h) (snd a.2))).
    intros a b [g [e1 e2]]. apply qglue. refine (g; (_, e2)).
    exact (ap (fun w => cat_comp w h) e1 @ assoc' _ _ _).
  Defined. (* data: its value is computed with *)

  Example lan_fmor_class {x x' : C2} (h : hom x x') (c : C1) (f : hom (P c) x) (u : F c)
    : lan_fmor h (lan_class c f u) = lan_class c (cat_comp f h) u := idpath.

  Definition lan_sets_functor : Functor C2 hset_precategory.
  Proof.
    snapply (Build_Functor C2 hset_precategory lan_ob (fun x x' h => lan_fmor h)).
    - intro x. apply path_forall.
      srapply (Quotient_ind_hprop (lan_rel x)). intros [c [f u]].
      exact (ap (fun w => lan_class c w u) (id_right f)).
    - intros x x' x'' h h'. apply path_forall.
      srapply (Quotient_ind_hprop (lan_rel x)). intros [c [f u]].
      exact (ap (fun w => lan_class c w u) (assoc f h h')).
  Defined. (* data: its value is computed with *)

  (** * 2. The unit *)

  Definition lan_sets_unit : NatTrans F (functor_compose P lan_sets_functor).
  Proof.
    snapply (Build_NatTrans C1 hset_precategory F (functor_compose P lan_sets_functor)
               (fun c u => lan_class c (@cat_id C2 _ (cat_idm C2) (P c)) u)).
    intros c c' g. apply path_forall. intro u.
    change (lan_class c' (cat_id (P c')) (fmor F g u)
            = lan_class c (cat_comp (cat_id (P c)) (fmor P g)) u).
    exact (qglue (R := lan_rel (P c')) (a := (c; (cat_comp (cat_id (P c)) (fmor P g), u)))
             (b := (c'; (cat_id (P c'), fmor F g u))) (g; (id_left _ @ (id_right _)^, idpath)))^.
  Defined. (* data: its value is computed with *)

  Example lan_sets_unit_component (c : C1) (u : F c)
    : lan_sets_unit c u = lan_class c (cat_id (P c)) u := idpath.

  (** * 3. The universal property *)

  Section Factor.

    Context {G : Functor C2 hset_precategory} (s : NatTrans F (functor_compose P G)).

    Definition lan_sets_factor_ob (x : C2) : lan_ob x -> G x.
    Proof.
      srapply (Quotient_rec (lan_rel x) (G x) (fun a => fmor G (fst a.2) (s a.1 (snd a.2)))).
      intros [c [f u]] [c' [f' u']] [g [e1 e2]]. cbn in e1, e2 |- *.
      refine (ap (fun w => fmor G w (s c u)) e1 @ ap10 (fmor_comp G _ _) _ @ _).
      exact (ap (fmor G f') ((ap10 (nt_natural s g) u)^ @ ap (s c') e2)).
    Defined. (* data: its value is computed with *)

    Definition lan_sets_factor : NatTrans lan_sets_functor G.
    Proof.
      snapply (Build_NatTrans C2 hset_precategory lan_sets_functor G lan_sets_factor_ob).
      intros x x' h. apply path_forall.
      srapply (Quotient_ind_hprop (lan_rel x)). intros [c [f u]].
      exact (ap10 (fmor_comp G f h) _).
    Defined. (* data: its value is computed with *)

    Lemma lan_sets_factor_beta
      : cat_comp (A := functor_precategory C1 hset_precategory)
          lan_sets_unit (fmor (precompose P hset_precategory) lan_sets_factor) = s.
    Proof.
      apply path_nattrans. intro c. apply path_forall. intro u.
      exact (ap10 (fmor_id G (P c)) _).
    Qed.

    Lemma lan_sets_factor_unique (t : NatTrans lan_sets_functor G)
      (e : cat_comp (A := functor_precategory C1 hset_precategory)
             lan_sets_unit (fmor (precompose P hset_precategory) t) = s)
      : t = lan_sets_factor.
    Proof.
      apply path_nattrans. intro x. apply path_forall.
      srapply (Quotient_ind_hprop (lan_rel x)). intros [c [f u]].
      refine (ap (t x) (ap (fun w => lan_class c w u) (id_left f)^) @ _).
      refine (ap10 (nt_natural t f) (lan_class c (cat_id (P c)) u) @ _).
      exact (ap (fmor G f) (ap10 (ap (fun n : NatTrans F (functor_compose P G) => nt_component n c) e) u)).
    Qed.

  End Factor.

  Definition lan_sets : LeftKan P hset_precategory F.
  Proof.
    snrefine (Build_Reflection (precompose P hset_precategory) F lan_sets_functor lan_sets_unit _).
    intros G s. snrefine (Build_Contr _ (lan_sets_factor s; lan_sets_factor_beta s) _).
    intros [t e]. apply path_sigma_hprop. exact (lan_sets_factor_unique s t e)^.
  Defined. (* data: its value is computed with *)

  Example lan_sets_functor_ob (x : C2)
    : lan_functor P hset_precategory lan_sets x = lan_ob x := idpath.

End LanSets.
