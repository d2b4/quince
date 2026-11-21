(** Dependent epimorphisms. A map [f : A -> B] is a dependent
    epimorphism when precomposition with it,
    [(forall b, C b) -> (forall a, C (f a))], is an embedding for every
    family [C] over [B] ([IsDependentEpimorphism]). A dependent
    epimorphism is an epimorphism, the family being constant. The
    converse goes through acyclic maps: a type [A] is acyclic exactly
    when, for all [x y : X], the constant map
    [(x = y) -> (A -> x = y)] is an equivalence
    ([isacyclic_iff_isequiv_const_paths]), and precomposition with [f]
    is, up to the equivalence [A <~> {b : B & hfiber f b}], the map
    that sends [h] to the constant functions [hfiber f b -> C b] at
    [h b], an embedding fibre by fibre when [f] is acyclic
    ([isdependentepimorphism_isacyclicmap]). So the acyclic maps, the
    epimorphisms and the dependent epimorphisms are the same maps.

    Adapted from agda-unimath (commit 75518656), modules
    foundation.dependent-epimorphisms ([is-dependent-epimorphism],
    [is-epimorphism-is-dependent-epimorphism]) and
    synthetic-homotopy-theory.acyclic-maps, lines 196–310
    ([is-equiv-diagonal-exponential-Id-is-acyclic],
    [is-acyclic-is-equiv-diagonal-exponential-Id],
    [is-acyclic-map-is-dependent-epimorphism],
    [is-dependent-epimorphism-is-acyclic-map],
    [is-dependent-epimorphism-is-epimorphism]); Fredrik Bakke, Tom de
    Jong, Egbert Rijke, Vojtěch Štěpančík and the agda-unimath
    contributors. Upstream shows the map on functions over the fibres
    an embedding by its functoriality on dependent products; here the
    kernel's [hfiber_functor_forall_id] gives its fibres.

    Contents:
    1. Dependent epimorphisms
    2. Acyclic types and the constant maps of identity types
    3. Acyclic maps are the dependent epimorphisms

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module foundation.dependent-epimorphisms
    (`is-dependent-epimorphism`, `is-epimorphism-is-dependent-epimorphism`),
    synthetic-homotopy-theory.acyclic-maps, lines 196–310
    (`is-equiv-diagonal-exponential-Id-is-acyclic`,
    `is-acyclic-is-equiv-diagonal-exponential-Id`,
    `is-dependent-epimorphism-is-acyclic-map`,
    `is-acyclic-map-is-dependent-epimorphism`,
    `is-dependent-epimorphism-is-epimorphism`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 74, 586 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber.
From Quince.SyntheticHomotopy Require Import Acyclic Epimorphism AcyclicMap.

(** * 1. Dependent epimorphisms *)

Definition IsDependentEpimorphism {A B : Type} (f : A -> B) : Type
  := forall C : B -> Type, IsEmbedding (fun h : forall b, C b => fun a => h (f a)).

Definition ishprop_isdependentepimorphism `{Funext} {A B : Type} (f : A -> B)
  : IsHProp (IsDependentEpimorphism f)
  := _.

(** Precomposition with a map applies the function at the image. *)
Example isdependentepimorphism_apply {A B : Type} (C : B -> Type) (f : A -> B)
  (h : forall b, C b) (a : A)
  : (fun h : forall b, C b => fun a => h (f a)) h a = h (f a)
  := idpath.

Definition isepimorphism_isdependentepimorphism {A B : Type} (f : A -> B)
  : IsDependentEpimorphism f -> IsEpimorphism f
  := fun e X => e (fun _ => X).

(** * 2. Acyclic types and the constant maps of identity types *)

(** Through [ap10], [ap] of the constant map [X -> (A -> X)] is the
    constant map [(x = y) -> (A -> x = y)]. *)
Definition ap10_ap_const {A X : Type} {x y : X} (p : x = y)
  : ap10 (ap (fun (z : X) (_ : A) => z) p) = (fun _ : A => p).
Proof.
  destruct p; reflexivity.
Qed.

Theorem isacyclic_iff_isequiv_const_paths `{Funext} (A : Type)
  : IsAcyclicType A
    <-> (forall (X : Type) (x y : X), IsEquiv (fun (p : x = y) (_ : A) => p)).
Proof.
  split.
  - intros ac X x y.
    pose proof (fst (isacyclic_iff_isembedding_const A) ac X) as e.
    pose proof (isequiv_ap_isembedding (fun (z : X) (_ : A) => z) x y) as i.
    srefine (@isequiv_homotopic _ _ (fun p : x = y => @ap10 A X (fun _ => x) (fun _ => y)
                                       (ap (fun (z : X) (_ : A) => z) p)) _ _ _).
    exact ap10_ap_const.
  - intro c.
    apply (snd (isacyclic_iff_isembedding_const A)).
    intro X.
    apply isembedding_isequiv_ap; intros x y.
    pose proof (c X x y) as i.
    assert (j : IsEquiv (fun p : x = y => @ap10 A X (fun _ => x) (fun _ => y)
                                            (ap (fun (z : X) (_ : A) => z) p)))
      by exact (@isequiv_homotopic _ _ _ _ i (fun p => (ap10_ap_const p)^)).
    exact (cancelL_isequiv ap10).
Qed.

(** * 3. Acyclic maps are the dependent epimorphisms *)

Theorem isdependentepimorphism_isacyclicmap `{Funext} {A B : Type} (f : A -> B)
  : IsAcyclicMap f -> IsDependentEpimorphism f.
Proof.
  intros ac C.
  (* The constant maps [C b -> (hfiber f b -> C b)], an embedding for each [b]. *)
  pose (d := fun b (c : C b) (_ : hfiber f b) => c).
  assert (ed : forall b, IsEmbedding (d b)).
  { intro b. exact (fst (isacyclic_iff_isembedding_const (hfiber f b)) (ac b) (C b)). }
  assert (eF : IsEmbedding (functor_forall_id d)).
  { intro k. exact (istrunc_equiv_istrunc _ (hfiber_functor_forall_id d k)^-1). }
  (* Uncurrying, then precomposition with [A <~> {b : B & hfiber f b}]. *)
  pose (u := fun k : forall b, hfiber f b -> C b => fun s : {b : B & hfiber f b} => k s.1 s.2).
  pose (r := fun (k : forall s : {b : B & hfiber f b}, C s.1) (a : A) => k (f a; (a; idpath))).
  assert (iu : IsEquiv u) by exact (equiv_isequiv (equiv_sig_ind (fun s => C s.1))).
  assert (ir : IsEquiv r)
    by exact (equiv_isequiv (equiv_functor_forall_pb (equiv_fibration_replacement f)
                                (P := fun s => C s.1))).
  assert (eru : IsEmbedding (r o u)).
  { pose proof (isequiv_compose u r) as i. exact (fun k => _). }
  exact (istruncmap_compose (-1) (functor_forall_id d) (r o u)).
Qed.

Theorem isacyclicmap_iff_isdependentepimorphism `{Funext} {A B : Type} (f : A -> B)
  : IsAcyclicMap f <-> IsDependentEpimorphism f.
Proof.
  split.
  - exact (isdependentepimorphism_isacyclicmap f).
  - intro e. apply (snd (isacyclicmap_iff_isepimorphism f)).
    exact (isepimorphism_isdependentepimorphism f e).
Qed.

(** Every epimorphism is a dependent epimorphism. *)
Definition isdependentepimorphism_isepimorphism `{Funext} {A B : Type} (f : A -> B)
  : IsEpimorphism f -> IsDependentEpimorphism f
  := fun e => isdependentepimorphism_isacyclicmap f
               (snd (isacyclicmap_iff_isepimorphism f) e).
