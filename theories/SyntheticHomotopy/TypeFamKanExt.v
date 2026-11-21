(** Kan extensions of type families along a map. For [P : X -> Type]
    and [j : X -> Y], the left Kan extension [P <| j] sends [y] to the
    sum of [P] over the fibre of [j] at [y], and the right Kan extension
    [P |> j] to the product. Along an embedding both extend [P]
    ([isext_leftkanfam], [isext_rightkanfam], with univalence). Over a
    point outside the image the left one is empty and the right one
    contractible. Reading a family as a functor on the paths of [X],
    with [MapFam] its transformations, the two are the left and right
    Kan extensions: their units and counits are in section 2 below;
    their universal properties, contractible with funext, and their
    adjunctions to restriction along [j] are in [TypeFamKanExtUniv]; that the
    extensions along an embedding are embeddings of type families is in
    [TypeFamKanExtEmbed].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.TypeFamKanExt, lines 1–141; the Coq-HoTT
    contributors, formalizing section 4 of M. Escardó, "Injective types
    in univalent mathematics". The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. The two extensions, and extension along embeddings
    2. Transformations of families, units and counits

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.TypeFamKanExt
    (lines 1–141: LeftKanFam, RightKanFam, isext_leftkanfam,
    isext_rightkanfam, equiv_leftkanfam, equiv_rightkanfam, MapFam, units and
    counits); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 281 upstream
    lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.

(** * 1. The two extensions, and extension along embeddings *)

(** We are careful about universe variables for these first few definitions because they are used in the rest of the paper.  We use [u], [v], [w], etc. as our typical universe variables. Our convention for the max of two universes [u] and [v] is [uv]. *)

Section UniverseStructure.
  Universes u v w uv uw vw uvw.
  Constraint u <= uv, v <= uv, u <= uw, w <= uw, v <= vw, w <= vw,
    uv <= uvw, uw <= uvw, vw <= uvw.

  Definition LeftKanFam@{} {X : Type@{u}} {Y : Type@{v}} (P : X -> Type@{w}) (j : X -> Y)
    : Y -> Type@{uvw}
    := fun y => sig@{uv w} (fun (w : hfiber j y) => P (w.1)).

  Definition RightKanFam@{} {X : Type@{u}} {Y : Type@{v}} (P : X -> Type@{w}) (j : X -> Y)
    : Y -> Type@{uvw}
    := fun y => forall (w : hfiber j y), P (w.1).

  Example LeftKanFam_apply {X : Type@{u}} {Y : Type@{v}} (P : X -> Type@{w}) (j : X -> Y)
    (y : Y) : LeftKanFam P j y = {w : hfiber j y & P w.1}
    := idpath.

  (** Below we will introduce notations [P <| j] and [P |> j] for these Kan extensions. *)

  (** If [j] is an embedding, then [P <| j] and [P |> j] are extensions in the following sense: [(P <| j o j) x <~> P x <~> (P |> j o j) x].  So, with univalence, we get that they are extensions. *)

  Definition isext_equiv_leftkanfam@{} {X : Type@{u}} {Y : Type@{v}}
    (P : X -> Type@{w}) (j : X -> Y) (isem : IsEmbedding@{u v uv} j) (x : X)
    : Equiv@{uvw w} (LeftKanFam@{} P j (j x)) (P x).
  Proof.
    exact (@equiv_contr_sigma (hfiber j (j x)) _ _).
  Defined. (* data: an equivalence, its map computed with *)

  Definition isext_equiv_rightkanfam@{} `{Funext} {X : Type@{u}} {Y : Type@{v}}
    (P : X -> Type@{w}) (j : X -> Y) (isem : IsEmbedding@{u v uv} j) (x : X)
    : Equiv@{uvw w} (RightKanFam@{} P j (j x)) (P x).
  Proof.
    exact (@equiv_contr_forall _ (hfiber j (j x)) _ _).
  Defined. (* data: an equivalence, its map computed with *)

  Definition isext_leftkanfam@{suvw | uvw < suvw} `{Univalence} {X : Type@{u}} {Y : Type@{v}}
    (P : X -> Type@{w}) (j : X -> Y) (isem : IsEmbedding@{u v uv} j) (x : X)
    : @paths@{suvw} Type@{uvw} (LeftKanFam@{} P j (j x)) (P x)
    := path_universe_uncurried (isext_equiv_leftkanfam _ _ _ _).

  Definition isext_rightkanfam@{suvw | uvw < suvw} `{Univalence} {X : Type@{u}} {Y : Type@{v}}
    (P : X -> Type@{w}) (j : X -> Y) (isem : IsEmbedding@{u v uv} j) (x : X)
    : @paths@{suvw} Type@{uvw} (RightKanFam@{} P j (j x)) (P x)
    := path_universe_uncurried (isext_equiv_rightkanfam _ _ _ _).

End UniverseStructure.

Notation "P <| j" := (LeftKanFam P j) : function_scope.
Notation "P |> j" := (RightKanFam P j) : function_scope.

(** For [y : Y] not in the image of [j], [(P <| j) y] is empty and [(P |> j) y] is contractible. *)
Definition isempty_leftkanfam {X : Type} {Y : Type}
  (P : X -> Type) (j : X -> Y) (y : Y) (ynin : forall x : X, j x <> y)
  : (P <| j) y -> Empty
  := fun '((x; p); _) => ynin x p.

Definition contr_rightkanfam `{Funext} {X : Type} {Y : Type}
  (P : X -> Type@{w}) (j : X -> Y) (y : Y) (ynin : forall x : X, j x <> y)
  : Contr ((P |> j) y).
Proof.
  snapply contr_forall.
  intros [x p].
  apply (Empty_rec (ynin x p)).
Qed.

(** The following equivalences tell us that [{ y : Y & (P <| j) y}] and [forall y : Y, (P |> j) y] can be thought of as just different notation for the sum and product of a type family. *)
Definition equiv_leftkanfam {X : Type} {Y : Type}
  (P : X -> Type) (j : X -> Y)
  : {x : X & P x} <~> {y : Y & (P <| j) y}.
Proof.
  snapply equiv_adjointify.
  - exact (fun w : {x : X & P x} => (j w.1; (w.1; idpath); w.2)).
  - exact (fun '((y; ((x; p); y')) : {y : Y & (P <| j) y}) => (x; y')).
  - by intros [y [[x []] y']].
  - reflexivity.
Defined. (* data: a map of families, computed with *)

Definition equiv_rightkanfam `{Funext} {X : Type} {Y : Type}
  (P : X -> Type@{w}) (j : X -> Y)
  : (forall x, P x) <~> (forall y, (P |> j) y).
Proof.
  snapply equiv_adjointify.
  - intros g y w. exact (g w.1).
  - exact (fun h x => h (j x) (x; idpath)).
  - intros h. by funext y [x []].
  - intros g. by apply path_forall.
Defined. (* data: a map of families, computed with *)

Example equiv_leftkanfam_apply {X Y : Type} (P : X -> Type) (j : X -> Y) (x : X) (c : P x)
  : equiv_leftkanfam P j (x; c) = (j x; (x; idpath); c)
  := idpath.

Example equiv_rightkanfam_apply `{Funext} {X Y : Type} (P : X -> Type) (j : X -> Y)
  (g : forall x, P x) (x : X)
  : equiv_rightkanfam P j g (j x) (x; idpath) = g x
  := idpath.

(** * 2. Transformations of families, units and counits *)

(** Here we are taking the perspective of a type family [P : X -> Type] as an oo-presheaf, considering the interpretation of [X] as an oo-groupoid and [Type] as a universe of spaces i.e. an appropriate generalization of the category of sets. It is easy to see that a type family [P] is functorial if we define its action on paths with [transport]. Functoriality then reduces to known lemmas about the [transport] function. *)

(** With this in mind, we define the type of transformations between two type families. [concat_Ap] says that these transformations are automatically natural. *)
Definition MapFam {X : Type} (P : X -> Type) (R : X -> Type)
  := forall x, P x -> R x.

Notation "P >=> R" := (MapFam P R) : function_scope.

(** Composition of transformations. *)
Definition compose_mapfam {X} {P R Q : X -> Type} (b : R >=> Q) (a : P >=> R)
  : P >=> Q
  := fun x => (b x) o (a x).

(** If [j] is an embedding then [(P <| j) =< (P |> j)]. *)
Definition transform_leftkanfam_rightkanfam {X Y : Type}
  (P : X -> Type) (j : X -> Y) (isem : IsEmbedding j)
  : (P <| j) >=> (P |> j).
Proof.
  intros y [w' z] w.
  snapply (transport (fun a => P a.1) _ z).
  srapply path_ishprop.
Defined. (* data: a map of families, computed with *)

(** Under this interpretation, we can think of the maps [P <| j] and [P |> j] as left and right Kan extensions of [P : X -> Type] along [j : X -> Y]. To see this we can construct the (co)unit transformations of our extensions. *)
Definition unit_leftkanfam {X Y : Type} (P : X -> Type) (j : X -> Y)
  : P >=> ((P <| j) o j)
  := fun x A => ((x; idpath); A).

Definition counit_rightkanfam {X Y : Type} (P : X -> Type) (j : X -> Y)
  : ((P |> j) o j) >=> P
  := fun x A => A (x; idpath).

Definition counit_leftkanfam {X Y : Type} (R : Y -> Type) (j : X -> Y)
  : ((R o j) <| j) >=> R.
Proof.
  intros y [[x p] C].
  exact (transport R p C).
Defined. (* data: a map of families, computed with *)

Definition unit_rightkanfam {X Y : Type} (R : Y -> Type) (j : X -> Y)
  : R >=> ((R o j) |> j).
Proof.
  intros y C [x p].
  exact (transport R p^ C).
Defined. (* data: a map of families, computed with *)

Example counit_leftkanfam_idpath {X Y : Type} (R : Y -> Type) (j : X -> Y) (x : X)
  (c : R (j x))
  : counit_leftkanfam R j (j x) ((x; idpath); c) = c
  := idpath.

Example unit_rightkanfam_idpath {X Y : Type} (R : Y -> Type) (j : X -> Y) (x : X)
  (c : R (j x))
  : unit_rightkanfam R j (j x) c (x; idpath) = c
  := idpath.
