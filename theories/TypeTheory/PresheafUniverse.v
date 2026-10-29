(** The Hofmann–Streicher lifting of a universe of small codes to
    presheaves. Over a precategory [K] and a universe [(U0, El0)] of
    sets, the lifted presheaf sends [c] to the presheaves of small codes
    on the elements of [y c], the slice over [c], and restricts along
    [f] by precomposing with the functor of elements of [y f]; its
    functor laws hold by the identity and associativity laws of [K].
    The generic small family [hs_el] over the lifted presheaf takes
    [(c; A)] to [A] at the identity of [c], and acts along [u] by [A]
    along the slice morphism [id → u]. Codes form a set, so an action
    of a presheaf of codes moves along any path of codes with the same
    ends; every proof here uses that.

    Small sets are not used. In the Coq-HoTT foundation the type of
    small sets is a groupoid, not a set, so presheaves of them would not
    be presheaves of sets. The lifted presheaf takes codes in the set
    [U0] instead, as PresheafTypes' model of types does, and leaves
    each later type former to supply codes for what it builds. This is
    the choice the Glue types row's first sub-node records.

    Original over PresheafTypes and Categories Elements and Yoneda; the
    definitions are Hofmann and Streicher, "Lifting Grothendieck
    universes" (unpublished note, spring 1997), p. 2: [U(I)] the small
    presheaves on [C↓I], [U(f)(A) := A ∘ (C↓f)^op], [El(⟨I, A⟩) :=
    A(id_I)], [El(f)(a) := A(f : f → id_I)(a)]. The note checks none
    of the laws.

    Contents:
    1. Moving actions along paths of codes
    2. The lifted presheaf
    3. The generic small family

    Layer: TypeTheory.
    Dependencies: PresheafTypes; Categories Category, Functor,
    NaturalTransformation, FunctorCategory, Presheaf, Elements, Yoneda;
    Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Presheaf Elements Yoneda.
From Quince.TypeTheory Require Import PresheafTypes.

Section Lifting.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet).

  (** * 1. Moving actions along paths of codes *)

  (** Two presheaves of codes are equal when their codes agree pointwise
      and their actions agree along that agreement. *)
  Lemma path_codepsh_pointwise {D : PreCategory} (A B : CodePsh U0 El0 D)
    (e : forall a, cpsh_ob A a = cpsh_ob B a)
    (m : forall (a b : D) (f : hom a b) (x : El0 (cpsh_ob A a)),
        transport El0 (e b) (cpsh_mor A f x) = cpsh_mor B f (transport El0 (e a) x))
    : A = B.
  Proof.
    unshelve refine (path_codepsh U0 El0 A B (path_forall _ _ e) _).
    intros a b f x.
    refine (transport_compose El0 (fun h => h b) _ _ @ _).
    refine (ap (fun q => transport El0 q _) (ap10_path_forall _ _ e b) @ m a b f x @ _).
    apply ap. refine (_ @ (transport_compose El0 (fun h => h a) _ _)^).
    exact (ap (fun q => transport El0 q x) (ap10_path_forall _ _ e a)^).
  Qed.

  (** Codes form a set, so the path along which [El0] is transported
      does not matter, only its ends: an action on elements of [X] is
      moved along paths of the second components. *)
  Lemma cpsh_mor_elem {C : PreCategory} {X : Functor C hset_precategory}
    (A : CodePsh U0 El0 (elements X)) {x y : C} {u u' : X x} {w w' : X y}
    (pu : u = u') (pw : w = w') (f : hom ((x; u) : elements X) (y; w))
    (g : hom ((x; u') : elements X) (y; w')) (r : f.1 = g.1)
    (qa : cpsh_ob A (x; u) = cpsh_ob A (x; u')) (qb : cpsh_ob A (y; w) = cpsh_ob A (y; w'))
    (z : El0 (cpsh_ob A (x; u)))
    : transport El0 qb (cpsh_mor A f z) = cpsh_mor A g (transport El0 qa z).
  Proof.
    destruct pu, pw.
    destruct (path_ishprop idpath qa), (path_ishprop idpath qb).
    exact (ap (fun h => cpsh_mor A h z) (path_elem_mor _ f g r)).
  Qed.

  (** Two actions from one element with the same morphism of [C] agree,
      whatever second components their targets carry. *)
  Lemma cpsh_mor_elem_eq {C : PreCategory} {X : Functor C hset_precategory}
    (A : CodePsh U0 El0 (elements X)) {x y : C} {u : X x} {w1 w2 : X y}
    (f1 : hom ((x; u) : elements X) (y; w1)) (f2 : hom ((x; u) : elements X) (y; w2))
    (r : f1.1 = f2.1) {t : U0} (q1 : cpsh_ob A (y; w1) = t) (q2 : cpsh_ob A (y; w2) = t)
    (z : El0 (cpsh_ob A (x; u)))
    : transport El0 q1 (cpsh_mor A f1 z) = transport El0 q2 (cpsh_mor A f2 z).
  Proof.
    assert (pw : w1 = w2) by exact (f1.2^ @ ap (fun h => fmor X h u) r @ f2.2).
    destruct pw. destruct (path_ishprop q1 q2).
    exact (ap (fun h => transport El0 q1 (cpsh_mor A h z)) (path_elem_mor _ f1 f2 r)).
  Qed.

  (** An action moved along a path of presheaves of codes. *)
  Lemma cpsh_mor_path {D : PreCategory} {B1 B2 : CodePsh U0 El0 D} (N : B1 = B2) {a b : D}
    (f : hom a b) {t : U0} (q1 : cpsh_ob B1 b = t) (q2 : cpsh_ob B2 b = t)
    (qa : cpsh_ob B1 a = cpsh_ob B2 a) (z : El0 (cpsh_ob B1 a))
    : transport El0 q1 (cpsh_mor B1 f z) = transport El0 q2 (cpsh_mor B2 f (transport El0 qa z)).
  Proof.
    destruct N. destruct (path_ishprop idpath qa), (path_ishprop q1 q2). reflexivity.
  Qed.

  (** * 2. The lifted presheaf *)

  Context (K : PreCategory).

  (** Hofmann and Streicher's [U(I)]: the small presheaves on the
      elements of [y I], the slice over [I]. *)
  Definition hs_ob (c : K) : HSet := Build_HSet (CodePsh U0 El0 (elements (yoneda_obj K c))).

  (** [U(f)(A) = A ∘ (C↓f)]. *)
  Definition hs_mor {c d : K} (f : hom d c) (A : hs_ob c) : hs_ob d
    := codepsh_pre U0 El0 (elements_on_nattrans (yoneda_mor K f)) A.

  Example hs_mor_ob {c d : K} (f : hom d c) (A : hs_ob c) (x : K) (g : hom x d)
    : cpsh_ob (hs_mor f A) (x; g) = cpsh_ob A (x; cat_comp g f) := idpath.

  Lemma hs_mor_id (c : K) : (fun A : hs_ob c => hs_mor (cat_id c) A) = idmap.
  Proof.
    apply path_forall; intro A.
    unshelve refine (path_codepsh_pointwise (hs_mor (cat_id c) A) A
      (fun a : elements (yoneda_obj K c)
       => ap (cpsh_ob A) (ap (fun v => ((a.1; v) : elements (yoneda_obj K c))) (id_right a.2)))
      _).
    intros a b f z.
    exact (cpsh_mor_elem A (id_right a.2) (id_right b.2)
      (fmor (elements_on_nattrans (yoneda_mor K (cat_id c))) f) f idpath _ _ z).
  Qed.

  Lemma hs_mor_comp (a b c : opposite K) (f : hom a b) (g : hom b c)
    : (fun A : hs_ob a => hs_mor (@cat_comp (opposite K) _ _ a b c f g) A)
      = (fun A => hs_mor g (hs_mor f A)).
  Proof.
    apply path_forall; intro A.
    unshelve refine (path_codepsh_pointwise (hs_mor (cat_comp f g) A) (hs_mor g (hs_mor f A))
      (fun e : elements (yoneda_obj K c)
       => ap (cpsh_ob A) (ap (fun v => ((e.1; v) : elements (yoneda_obj K a))) (assoc e.2 g f)))
      _).
    intros d e h z.
    exact (cpsh_mor_elem A (assoc d.2 g f) (assoc e.2 g f)
      (fmor (elements_on_nattrans (yoneda_mor K (@cat_comp (opposite K) _ _ a b c f g))) h)
      (fmor (elements_on_nattrans (yoneda_mor K f))
         (fmor (elements_on_nattrans (yoneda_mor K g)) h))
      idpath _ _ z).
  Qed.

  Definition hs_presheaf : Functor (opposite K) hset_precategory
    := Build_Functor (opposite K) hset_precategory hs_ob (fun a b f => hs_mor f) hs_mor_id
         hs_mor_comp.

  (** * 3. The generic small family *)


  (** The morphism [f : f → id_I] of the slice, for [u : d → c]:
      [(c; id) → (d; id ∘ u)] in the elements of [y c]. *)
  Definition hs_slice_mor {c d : opposite K} (u : hom c d)
    : hom ((c; cat_id c) : elements (yoneda_obj K c))
        ((d; yoneda_mor K u d (cat_id d)) : elements (yoneda_obj K c))
    := (u; @id_right K _ _ _ _ d c u @ (@id_left K _ _ _ _ d c u)^).

  (** [El(f : ⟨J, U(f)(A)⟩ → ⟨I, A⟩)(a) := A(f : f → id_I)(a)], here
      covariantly in the elements: [A] along [hs_slice_mor], which lands
      in [U(u)(A)] at [(d; id)], then along [p]. *)
  Definition hs_el_mor {a b : elements hs_presheaf} (f : hom a b)
    (z : El0 (cpsh_ob a.2 (a.1; cat_id a.1))) : El0 (cpsh_ob b.2 (b.1; cat_id b.1))
    := transport (fun B : hs_ob b.1 => El0 (cpsh_ob B (b.1; cat_id b.1))) f.2
         (cpsh_mor a.2 (hs_slice_mor f.1) z).

  Lemma hs_el_id (a : elements hs_presheaf) (z : El0 (cpsh_ob a.2 (a.1; cat_id a.1)))
    : hs_el_mor (cat_id a) z = z.
  Proof.
    unfold hs_el_mor.
    refine (transport_compose El0 (fun B : hs_ob a.1 => cpsh_ob B (a.1; cat_id a.1)) _ _
              @ _ @ cpsh_id a.2 _ z).
    match goal with |- transport _ ?P (cpsh_mor _ ?F1 _) = cpsh_mor _ ?F2 _
      => exact (cpsh_mor_elem_eq a.2 F1 F2 idpath P idpath z) end.
  Qed.

  Lemma hs_el_comp (a b c : elements hs_presheaf) (f : hom a b) (g : hom b c)
    (z : El0 (cpsh_ob a.2 (a.1; cat_id a.1)))
    : hs_el_mor (cat_comp f g) z = hs_el_mor g (hs_el_mor f z).
  Proof.
    unfold hs_el_mor.
    refine (transport_compose El0 (fun B : hs_ob c.1 => cpsh_ob B (c.1; cat_id c.1)) _ _ @ _
              @ (transport_compose El0 (fun B : hs_ob c.1 => cpsh_ob B (c.1; cat_id c.1)) _ _)^).
    refine (_ @ ap (fun w => transport El0 _ (cpsh_mor b.2 (hs_slice_mor g.1) w))
                  (transport_compose El0 (fun B : hs_ob b.1 => cpsh_ob B (b.1; cat_id b.1)) _ _)^).
    destruct a as [a A], b as [b B], c as [c C], f as [u p], g as [v q].
    change (hs_mor u A = B) in p. change (hs_mor v B = C) in q. destruct q, p.
    cbn [pr1 pr2 ap transport].
    refine (_ @ cpsh_comp A (hs_slice_mor u)
                  (fmor (elements_on_nattrans (yoneda_mor K u)) (hs_slice_mor v)) z).
    match goal with |- transport _ ?P (cpsh_mor _ ?F1 _) = cpsh_mor _ ?F2 _
      => exact (cpsh_mor_elem_eq A F1 F2 idpath P idpath z) end.
  Qed.

  (** Hofmann and Streicher's [El], over the lifted presheaf. *)
  Definition hs_el : CodePsh U0 El0 (elements hs_presheaf)
    := Build_CodePsh U0 El0 (elements hs_presheaf) (fun a => cpsh_ob a.2 (a.1; cat_id a.1))
         (fun a b f => hs_el_mor f) hs_el_id hs_el_comp.

  Example hs_el_ob (c : opposite K) (A : hs_ob c) : cpsh_ob hs_el (c; A) = cpsh_ob A (c; cat_id c)
    := idpath.

  Example hs_slice_mor_first {c d : opposite K} (u : hom c d) : (hs_slice_mor u).1 = u
    := idpath.

  Example hs_presheaf_fmor {c d : opposite K} (u : hom c d) (A : hs_ob c)
    : fmor hs_presheaf u A = hs_mor u A := idpath.

  Lemma hs_el_transport {d : opposite K} {B B' : hs_ob d} (p : B = B') {t : U0}
    (q : cpsh_ob B' (d; cat_id d) = t) (w : El0 (cpsh_ob B (d; cat_id d)))
    : transport El0 q (transport (fun B0 : hs_ob d => El0 (cpsh_ob B0 (d; cat_id d))) p w)
      = transport El0 (ap (fun B0 : hs_ob d => cpsh_ob B0 (d; cat_id d)) p @ q) w.
  Proof. destruct p. exact (ap (fun r => transport El0 r w) (concat_1p q)^). Qed.

End Lifting.
