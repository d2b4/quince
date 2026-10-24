(** The category under an object along a functor. For [G : C -> D] and
    [d : D], an object under [d] is an object [c] of [C] with a morphism
    [d -> G c], and a morphism to [(c', f')] is a morphism [k : c -> c']
    whose image under [G] carries [f] to [f']. It is the comma category
    [(d ⇒ G)], here the comma of the functor at [d] from the unit
    precategory. Its initial objects are the reflections of [d] along
    [G]. When [G] preserves a limit in [C] of the projection of a
    diagram under [d], the structure maps of the diagram factor through
    the image of that limit, and the factorisation is a limit under
    [d]; so each category under [d] is complete when [C] is and [G] is
    continuous.

    Original, following Leinster, Basic Category Theory, arXiv:1612.09375v2
    (Cambridge Studies in Advanced Mathematics 143), Corollary 2.3.7,
    printed p. 63, and its Lemma A.2, printed p. 172, which leaves the
    proof as an exercise.

    Contents:
    1. The category under an object
    2. Initial objects and reflections
    3. Limits under an object

    Layer: Categories.
    Dependencies: Category, Functor, Comma, Diagram, Chain, Continuity,
    Terminal, Reflection; Combinatorics Graph; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor Comma Diagram Chain Continuity Terminal
  Reflection.

(** * 1. The category under an object *)

(** The functor from the unit precategory picking out [d]. *)
Definition functor_point {D : PreCategory} (d : D) : Functor unit_precategory D
  := Build_Functor unit_precategory D (fun _ => d) (fun _ _ _ => cat_id d)
       (fun _ => idpath) (fun _ _ _ _ _ => (id_left _)^).

Example functor_point_fobj {D : PreCategory} (d : D) (u : unit_precategory)
  : functor_point d u = d := idpath.

Definition under {C D : PreCategory} (G : Functor C D) (d : D) : PreCategory
  := comma (functor_point d) G.

Definition under_ob {C D : PreCategory} (G : Functor C D) {d : D} {c : C} (f : hom d (G c))
  : under G d := (tt; (c; f)).

Example under_hom {C D : PreCategory} (G : Functor C D) {d : D} {c c' : C}
  (f : hom d (G c)) (f' : hom d (G c'))
  : hom (under_ob G f) (under_ob G f')
    = {uk : Unit * hom c c' & cat_comp (cat_id d) f' = cat_comp f (fmor G (snd uk))}
  := idpath.

Example under_ob_arrow {C D : PreCategory} (G : Functor C D) {d : D} {c : C}
  (f : hom d (G c)) : (under_ob G f).2.2 = f := idpath.

(** The projection to [C]. *)
Definition under_pr {C D : PreCategory} (G : Functor C D) (d : D) : Functor (under G d) C
  := comma_pr2 (functor_point d) G.

Example under_pr_fobj {C D : PreCategory} (G : Functor C D) {d : D} {c : C} (f : hom d (G c))
  : under_pr G d (under_ob G f) = c := idpath.

(** A morphism of [C] that carries one structure map to the other is a
    morphism under [d]. *)
Definition under_mor {C D : PreCategory} (G : Functor C D) {d : D} (s t : under G d)
  (k : hom s.2.1 t.2.1) (p : cat_comp s.2.2 (fmor G k) = t.2.2) : hom s t
  := ((tt, k); id_left _ @ p^).

Example under_mor_fst {C D : PreCategory} (G : Functor C D) {d : D} (s t : under G d)
  (k : hom s.2.1 t.2.1) (p : cat_comp s.2.2 (fmor G k) = t.2.2)
  : snd (under_mor G s t k p).1 = k := idpath.

(** * 2. Initial objects and reflections *)

Section Reflections.

  Context {C D : PreCategory} (G : Functor C D) {d : D}.

  (** The morphisms out of [under_ob G eta] are the factorisations
      through [eta]. *)
  Definition under_hom_retr {c : C} (eta : hom d (G c)) (t : under G d)
    : hom (under_ob G eta) t -> {g : hom c t.2.1 & cat_comp eta (fmor G g) = t.2.2}
    := fun m => (snd m.1; m.2^ @ id_left _).

  Definition under_hom_sect {c : C} (eta : hom d (G c)) (t : under G d)
    : {g : hom c t.2.1 & cat_comp eta (fmor G g) = t.2.2} -> hom (under_ob G eta) t
    := fun x => under_mor G (under_ob G eta) t x.1 x.2.

  Example under_hom_retr_sect {c : C} (eta : hom d (G c)) (t : under G d)
    (x : {g : hom c t.2.1 & cat_comp eta (fmor G g) = t.2.2})
    : (under_hom_retr eta t (under_hom_sect eta t x)).1 = x.1 := idpath.

  Lemma isreflection_isinitial {c : C} (eta : hom d (G c))
    : IsReflection G eta <-> IsInitial (under_ob G eta).
  Proof.
    split.
    - intros h t.
      snapply (@contr_retract _ _ (h t.2.1 t.2.2) (under_hom_sect eta t) (under_hom_retr eta t)).
      intro m. apply path_comma_mor. destruct m as [[u g] e]. destruct u. reflexivity.
    - intros h c' f.
      snapply (@contr_retract _ _ (h (under_ob G f)) (under_hom_retr eta (under_ob G f))
                 (under_hom_sect eta (under_ob G f))).
      intros [g e]. apply path_sigma_hprop. reflexivity.
  Qed.

  (** An initial object under [d] is a reflection of [d]. *)
  Definition reflection_of_initial {z : under G d} (h : IsInitial z) : Reflection G d.
  Proof.
    destruct z as [u [c eta]]. destruct u.
    exact (Build_Reflection G d c eta (snd (isreflection_isinitial eta) h)).
  Defined. (* data: its object and arrow are computed with *)

  Example reflection_of_initial_ob {c : C} (eta : hom d (G c)) (h : IsInitial (under_ob G eta))
    : refl_ob (reflection_of_initial h) = c := idpath.

End Reflections.

(** * 3. Limits under an object *)

Section UnderLimit.

  Context `{Funext} {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph}
    (Dg : Diagram J (under G d)) (L : Limit (map_diagram (under_pr G d) Dg))
    (pres : PreservesLimit G (map_diagram (under_pr G d) Dg)).

  Local Notation P := (map_diagram (under_pr G d) Dg).
  Local Notation p := (cone_mor (lim_cone L)).

  (** The structure maps, a cone with apex [d] over [G] of the projection. *)
  Definition under_structure_cone : Cone (map_diagram G P) d.
  Proof.
    snapply (Build_Cone J D (map_diagram G P) d (fun v => (dob Dg v).2.2)).
    intros u v e. exact ((dmor Dg e).2^ @ id_left _).
  Defined. (* data: its legs are computed with *)

  Example under_structure_cone_mor (v : vertex J)
    : cone_mor under_structure_cone v = (dob Dg v).2.2 := idpath.

  (** The image of [L] under [G], a limit. *)
  Definition under_image_limit : Limit (map_diagram G P)
    := Build_Limit J D (map_diagram G P) (G (lim_ob L)) (map_cone G (lim_cone L))
         (pres _ _ (lim_is L)).

  Example under_image_limit_ob : lim_ob under_image_limit = G (lim_ob L) := idpath.

  Definition under_limit_ob : under G d
    := under_ob G (lim_arrow under_image_limit under_structure_cone).

  Example under_limit_ob_arrow
    : under_limit_ob.2.2 = lim_arrow under_image_limit under_structure_cone := idpath.

  Definition under_limit_cone : Cone Dg under_limit_ob.
  Proof.
    snapply (Build_Cone J (under G d) Dg under_limit_ob
               (fun v => under_mor G under_limit_ob (dob Dg v) (p v)
                           (lim_arrow_comm under_image_limit under_structure_cone v))).
    intros u v e. apply path_comma_mor. exact (path_prod' idpath (cone_comm (lim_cone L) e)).
  Defined. (* data: its legs are computed with *)

  Example under_limit_cone_mor (v : vertex J)
    : snd (cone_mor under_limit_cone v).1 = p v := idpath.

  Lemma islimcone_under : IsLimCone under_limit_cone.
  Proof.
    intros z K.
    set (KC := map_cone (under_pr G d) K).
    set (h := lim_arrow L KC).
    assert (sq : cat_comp z.2.2 (fmor G h) = lim_arrow under_image_limit under_structure_cone).
    { apply (lim_unique under_image_limit). intro v. cbn.
      refine (assoc' _ _ _ @ ap (cat_comp _) (fmor_comp G _ _)^ @ _).
      refine (ap (fun w => cat_comp z.2.2 (fmor G w)) (lim_arrow_comm L KC v) @ _).
      refine ((cone_mor K v).2^ @ id_left _ @ _).
      exact (lim_arrow_comm under_image_limit under_structure_cone v)^. }
    snrefine (Build_Contr _ (under_mor G z under_limit_ob h sq; _) _).
    - intro v. apply path_comma_mor. exact (path_prod' (path_contr _ _) (lim_arrow_comm L KC v)).
    - intros [m e]. apply path_sigma_hprop. apply path_comma_mor. cbn.
      destruct m as [[u g] s]. destruct u. refine (path_prod' idpath _).
      apply (lim_unique L). intro v.
      refine (lim_arrow_comm L KC v @ _).
      exact (ap (fun n => snd n.1) (e v))^.
  Qed.

  (** The limit under [d], Leinster's Lemma A.2. *)
  Theorem under_limit : Limit Dg.
  Proof.
    exact (Build_Limit J (under G d) Dg under_limit_ob under_limit_cone islimcone_under).
  Defined. (* data: its object and cone are computed with *)

End UnderLimit.

Example under_limit_ob_pr `{Funext} {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph}
  (Dg : Diagram J (under G d)) (L : Limit (map_diagram (under_pr G d) Dg))
  (pres : PreservesLimit G (map_diagram (under_pr G d) Dg))
  : (lim_ob (under_limit G d Dg L pres)).2.1 = lim_ob L := idpath.

(** Each category under [d] is complete when [C] is and [G] is continuous. *)
Corollary haslimits_under@{uo uh vo +} `{Funext} {C : PreCategory@{uo uh}}
  {D : PreCategory@{vo uh}} (G : Functor C D) (lim : HasLimits C) (cont : PreservesLimits G)
  (d : D) : HasLimits (under G d).
Proof.
  intros J Dg. exact (under_limit G d Dg (lim J _) (cont J _)).
Defined. (* data: its limits are computed with *)
