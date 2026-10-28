(** Classes of a partial equivalence relation. For a relation [R] on a
    type [A] that is symmetric and transitive, the elements related to
    themselves are the representatives, and their classes under [R] form
    a set quotient. A representative [a] belongs to a class [x] when its
    own class is [x]; this is a proposition, two classes sharing related
    members are equal, and, given univalence, two members of one class
    are related. Operations on classes are defined from operations on
    representatives that respect [R]. When none exists without first
    choosing a representative, [Hierarchy.UniqueChoice]'s [iota] gives
    the one class with a property that holds of at most one class and
    merely of some.

    Original. It serves the term model of Castellan, Clairambault and
    Dybjer, "Categories with families: unityped, simply typed,
    dependently typed", arXiv 1904.00827v2, Theorem 6 (page 34), whose
    contexts, substitutions, types and terms are classes of derivable
    judgments under derivable equality.

    Contents:
    1. Classes and members
    2. Members of one class are related
    3. Operations on classes

    Layer: TypeTheory.
    Dependencies: HoTT Basics, Types, Truncations.Core, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient.

(** * 1. Classes and members *)

Section Classes.

  Context {A : Type} (R : A -> A -> Type).

  (** The representatives, and [R] on them, merely. *)
  Definition per_dom : Type := {a : A & merely (R a a)}.

  Definition per_rel (x y : per_dom) : Type := merely (R x.1 y.1).

  Definition PerQuot : Type := Quotient per_rel.

  Global Instance ishset_perquot : IsHSet PerQuot := _.

  Definition pcl (a : A) (h : merely (R a a)) : PerQuot := class_of per_rel (a; h).

  Definition pcl_rel {a a' : A} (h : merely (R a a)) (h' : merely (R a' a')) (r : merely (R a a'))
    : pcl a h = pcl a' h'
    := @qglue _ per_rel (a; h) (a'; h') r.

  (** [a] belongs to [x]. *)
  Definition PIn (x : PerQuot) (a : A) : Type := {h : merely (R a a) & pcl a h = x}.

  Global Instance ishprop_pin (x : PerQuot) (a : A) : IsHProp (PIn x a) := _.

  Definition pin_pcl (a : A) (h : merely (R a a)) : PIn (pcl a h) a := (h; idpath).

  Lemma pin_exists (x : PerQuot) : merely {a : A & PIn x a}.
  Proof.
    revert x. srapply Quotient_ind_hprop. intros [a h]. exact (tr (a; pin_pcl a h)).
  Qed.

  (** Classes with related members are equal. *)
  Lemma pin_unique {x x' : PerQuot} {a a' : A} (m : PIn x a) (m' : PIn x' a') (r : merely (R a a'))
    : x = x'.
  Proof. exact (m.2^ @ pcl_rel m.1 m'.1 r @ m'.2). Qed.

  Lemma pin_path {x x' : PerQuot} {a : A} (m : PIn x a) (m' : PIn x' a) : x = x'.
  Proof. exact (m.2^ @ ap (pcl a) (path_ishprop m.1 m'.1) @ m'.2). Qed.

  Lemma pin_transport {x x' : PerQuot} (e : x = x') {a : A} (m : PIn x a) : PIn x' a.
  Proof. exact (transport (fun y => PIn y a) e m). Qed.

End Classes.

Arguments per_dom {A} R.
Arguments PerQuot {A} R.
Arguments pcl {A R} a h.
Arguments PIn {A R} x a.
Arguments pin_pcl {A R} a h.

Example pin_pcl_proj {A : Type} (R : A -> A -> Type) (a : A) (h : merely (R a a))
  : (pin_pcl a h).1 = h := idpath.

(** * 2. Members of one class are related *)

Section Related.

  Context {A : Type} (R : A -> A -> Type)
    (rsym : forall a a', R a a' -> R a' a)
    (rtrans : forall a a' a'', R a a' -> R a' a'' -> R a a'').

  Local Instance reflexive_per_rel : Reflexive (per_rel R) := fun x => x.2.

  Local Instance symmetric_per_rel : Symmetric (per_rel R).
  Proof. intros x y. apply (Trunc_functor (-1)). exact (rsym _ _). Qed.

  Local Instance transitive_per_rel : Transitive (per_rel R).
  Proof.
    intros x y z r r'. strip_truncations. exact (tr (rtrans _ _ _ r r')).
  Qed.

  Lemma pin_rel `{Univalence} {x : PerQuot R} {a a' : A} (m : PIn x a) (m' : PIn x a')
    : merely (R a a').
  Proof.
    exact (related_quotient_paths (per_rel R) (a; m.1) (a'; m'.1) (m.2 @ m'.2^)).
  Qed.

  (** A representative related to a member is a member. *)
  Lemma pin_pres {x : PerQuot R} {a a' : A} (m : PIn x a) (r : merely (R a a')) : PIn x a'.
  Proof.
    assert (h : merely (R a' a')).
    { strip_truncations. exact (tr (rtrans _ _ _ (rsym _ _ r) r)). }
    exact (h; (pcl_rel R m.1 h r)^ @ m.2).
  Qed.

End Related.

(** * 3. Operations on classes *)

Section Maps.

  Context `{Funext} {A1 A2 A3 : Type} (R1 : A1 -> A1 -> Type) (R2 : A2 -> A2 -> Type)
    (R3 : A3 -> A3 -> Type).

  (** An operation that respects the relations passes to the classes. *)
  Section Map1.

    Context (op : A1 -> A3) (resp : forall a a', R1 a a' -> R3 (op a) (op a')).

    Definition pq_map : PerQuot R1 -> PerQuot R3.
    Proof.
      srapply Quotient_rec.
      - intros [a h]. exact (pcl (op a) (Trunc_functor (-1) (resp a a) h)).
      - intros [a h] [a' h'] r. apply pcl_rel. exact (Trunc_functor (-1) (resp a a') r).
    Defined. (* data: the map on classes *)

    Lemma pin_pq_map {x : PerQuot R1} {a : A1} (m : PIn x a) : PIn (pq_map x) (op a).
    Proof. destruct m as [h e]. destruct e. exact (pin_pcl _ _). Qed.

  End Map1.

  Section Map2.

    Context (op : A1 -> A2 -> A3)
      (resp : forall a a' b b', R1 a a' -> R2 b b' -> R3 (op a b) (op a' b')).

    Definition pq_map2 : PerQuot R1 -> PerQuot R2 -> PerQuot R3.
    Proof.
      srapply Quotient_rec.
      - intros [a h]. srapply Quotient_rec.
        + intros [b k]. refine (pcl (op a b) _).
          strip_truncations. exact (tr (resp a a b b h k)).
        + intros [b k] [b' k'] r. apply pcl_rel.
          strip_truncations. exact (tr (resp a a b b' h r)).
      - intros [a h] [a' h'] r. apply path_forall. srapply Quotient_ind_hprop.
        intros [b k]. apply pcl_rel. strip_truncations. exact (tr (resp a a' b b r k)).
    Defined. (* data: the map on classes *)

    Lemma pin_pq_map2 {x : PerQuot R1} {y : PerQuot R2} {a : A1} {b : A2} (m : PIn x a)
      (n : PIn y b)
      : PIn (pq_map2 x y) (op a b).
    Proof.
      destruct m as [h e], n as [k e']. destruct e, e'. exact (pin_pcl _ _).
    Qed.

  End Map2.

End Maps.

Example pq_map_pcl `{Funext} {A1 A3 : Type} (R1 : A1 -> A1 -> Type) (R3 : A3 -> A3 -> Type)
  (op : A1 -> A3) (resp : forall a a', R1 a a' -> R3 (op a) (op a')) (a : A1)
  (h : merely (R1 a a))
  : pq_map R1 R3 op resp (pcl a h) = pcl (op a) (Trunc_functor (-1) (resp a a) h)
  := idpath.
