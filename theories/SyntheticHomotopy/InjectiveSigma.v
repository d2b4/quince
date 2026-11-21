(** Injectivity of sigma types. A sigma type over an algebraically
    flabby type is algebraically flabby when the map
    [A (center_af f) -> forall h, A (f h)] has a section for every
    proposition [P] and [f : P -> X]. Over the universe the condition
    may be stated with the [forall] or the [sigma] flabbiness of
    [Type] and a chosen transport [T] along equivalences, so the type
    of pointed types is algebraically flabby, and so is a subuniverse
    closed under proposition-indexed products (or sums), every
    reflective subuniverse among them.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.InjectiveSigma; the Coq-HoTT contributors,
    after M. Escardó's TypeTopology (InjectiveTypes.Sigma and
    InjectiveTypes.MathematicalStructuresMoreGeneral) and section 7 of
    his "Injective types in univalent mathematics" (arXiv 1903.01211v4,
    p. 16). That section's item 23 assumes a subuniverse closed under
    subsingletons and under sums (or products) and concludes algebraic
    flabbiness and injectivity; [alg_flab_subuniverse_sigma] and
    [alg_flab_subuniverse_forall] assume only closure under sums (or
    products) indexed by a proposition, which item 23's hypothesis
    implies, and conclude the flabbiness. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Contents:
    1. Sigma types over an algebraically flabby type
    2. Sigma types over the universe
    3. Pointed types and subuniverses

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.InjectiveSigma;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 155 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Modalities.ReflectiveSubuniverse.
From Quince.SyntheticHomotopy Require Import InjectiveTypes AlgebraicFlabby.

(** * 1. Sigma types over an algebraically flabby type *)

Section AlgFlabSigma.
  Context {X : Type} (A : X -> Type) (Xaf : IsAlgebraicFlabbyType X).

  (** The condition for a sigma type over an algebraically flabby type
      to be algebraically flabby is a section of this map for every [P]
      and [f]. *)
  Definition alg_flab_map (P : HProp) (f : P -> X)
    : (A (center_af f)) -> (forall h, A (f h))
    := fun a h => contr_af f h # a.

  (** The condition. (A section up to homotopy in its domain would be
      enough.) *)
  Definition alg_flab_sigma_condition
    := forall P f, {s : _ & alg_flab_map P f o s == idmap}.

  (** A sigma type over an algebraically flabby type is algebraically
      flabby, and so algebraically injective, when the condition
      holds. *)
  Definition alg_flab_sigma (cond : alg_flab_sigma_condition)
    : IsAlgebraicFlabbyType {x : X & A x}.
  Proof.
    snapply Build_IsAlgebraicFlabbyType; intros P f.
    all: pose (C := cond P (pr1 o f)).
    - exists (center_af (pr1 o f)).
      exact (C.1 (pr2 o f)).
    - intros h; cbn.
      change (cond P (fun x : P => (f x).1)) with C.
      snapply path_sigma; cbn.
      + napply contr_af.
      + exact (apD10 (C.2 (pr2 o f)) h).
  Defined. (* data: a flabbiness structure *)

  Definition alg_inj_sigma (cond : alg_flab_sigma_condition)
    : IsAlgebraicInjectiveType {x : X & A x}
    := alg_inj_alg_flab (alg_flab_sigma cond).

End AlgFlabSigma.

(** The centre of a sigma type's flabbiness structure has first
    component the centre of the base's, and second the section's value. *)
Example center_af_alg_flab_sigma {X : Type} (A : X -> Type)
  (Xaf : IsAlgebraicFlabbyType X) (cond : alg_flab_sigma_condition A Xaf)
  (P : HProp) (f : P -> {x : X & A x})
  : (@center_af _ (alg_flab_sigma A Xaf cond) P f)
    = (center_af (pr1 o f); (cond P (pr1 o f)).1 (pr2 o f))
  := idpath.

(** * 2. Sigma types over the universe *)

Section AlgFlabUniverse.
  (** [T] is a transport in [A] along equivalences. It could be
      transport after univalence; a caller may choose one more
      convenient. *)
  Context (A : Type -> Type) (T : forall {X Y}, X <~> Y -> A X -> A Y)
    (Trefl : forall X, (T (equiv_idmap X) == idmap)).
  Arguments T {X Y} _ _.

  (** With [Type]'s [forall] flabbiness, [alg_flab_map] is homotopic to
      this simpler map. *)
  Definition alg_flab_map_forall `{Funext}
    (P : HProp) (f : P -> Type)
    : A (forall h, f h) -> (forall h, A (f h)).
  Proof.
    intros a h.
    srefine (T _ a).
    apply (@equiv_contr_forall _ _ (contr_inhabited_hprop _ _)).
  Defined. (* data: a map *)

  (** With its [sigma] flabbiness, to this one. *)
  Definition alg_flab_map_sigma
    (P : HProp) (f : P -> Type)
    : A {h : P & f h} -> (forall h, A (f h)).
  Proof.
    intros a h.
    srefine (T _ a).
    apply (@equiv_contr_sigma _ _ (contr_inhabited_hprop _ _)).
  Defined. (* data: a map *)

  (** The conditions, closure conditions of [A] under proposition-indexed
      products and sums. *)
  Definition alg_flab_sigma_condition_forall `{Funext}
    := forall P f, {s : _ & alg_flab_map_forall P f o s == idmap}.

  Definition alg_flab_sigma_condition_sigma
    := forall P f, {s : _ & alg_flab_map_sigma P f o s == idmap}.

  Definition homotopic_alg_flab_map_alg_flab_map_forall `{Univalence}
    (P : HProp) (f : P -> Type)
    : alg_flab_map_forall P f == alg_flab_map A alg_flab_Type_forall P f.
  Proof.
    intros a. funext h.
    srefine (homotopic_trequiv A (@T) (@univalent_transport H A) Trefl _ _ a).
    apply univalent_transport_idequiv.
  Qed.

  Definition homotopic_alg_flab_map_alg_flab_map_sigma `{Univalence}
    (P : HProp) (f : P -> Type)
    : alg_flab_map_sigma P f == alg_flab_map A alg_flab_Type_sigma P f.
  Proof.
    intros s. funext h.
    srefine (homotopic_trequiv A (@T) (@univalent_transport H A) Trefl _ _ s).
    apply univalent_transport_idequiv.
  Qed.

  (** Each reformulated condition implies [alg_flab_sigma_condition]. *)
  Definition sigma_condition_sigma_condition_forall `{Univalence}
    (condf : alg_flab_sigma_condition_forall)
    : alg_flab_sigma_condition A _.
  Proof.
    intros P f.
    destruct (condf _ f) as [s J].
    exists s.
    intro g.
    lhs_V napply (homotopic_alg_flab_map_alg_flab_map_forall P f (s g)).
    apply J.
  Defined. (* data: the chosen sections *)

  Definition alg_flab_sigma_forall `{Univalence}
    (condf : alg_flab_sigma_condition_forall)
    : IsAlgebraicFlabbyType {X : Type & A X}.
  Proof.
    napply alg_flab_sigma.
    exact (sigma_condition_sigma_condition_forall condf).
  Defined. (* data: a flabbiness structure *)

  Definition sigma_condition_sigma_condition_sigma `{Univalence}
    (condf : alg_flab_sigma_condition_sigma)
    : alg_flab_sigma_condition A alg_flab_Type_sigma.
  Proof.
    intros P f.
    destruct (condf _ f) as [s J].
    exists s.
    intro g.
    lhs_V napply (homotopic_alg_flab_map_alg_flab_map_sigma P f (s g)).
    apply J.
  Defined. (* data: the chosen sections *)

  Definition alg_flab_sigma_sigma `{Univalence}
    (conds : alg_flab_sigma_condition_sigma)
    : IsAlgebraicFlabbyType {X : Type & A X}.
  Proof.
    napply alg_flab_sigma.
    exact (sigma_condition_sigma_condition_sigma conds).
  Defined. (* data: a flabbiness structure *)

End AlgFlabUniverse.

(** * 3. Pointed types and subuniverses *)

(** The type of pointed types is algebraically flabby. *)
Definition alg_flab_pType `{Univalence}
  : IsAlgebraicFlabbyType {X : Type & X}.
Proof.
  rapply (alg_flab_sigma_forall _ (@equiv_fun)).
  - reflexivity.
  - intros P f.
    exists idmap.
    reflexivity.
Defined. (* data: a flabbiness structure *)

(** The centre of a family of pointed types indexed by a proposition is
    their product, pointed at the family of points. *)
Example center_af_alg_flab_pType `{Univalence} (P : HProp)
  (f : P -> {X : Type & X})
  : (@center_af _ alg_flab_pType P f) = ((forall h, (f h).1); fun h => (f h).2)
  := idpath.

(** After section 7 of Escardó's "Injective types in univalent
    mathematics": for a subuniverse, flabbiness follows from closure
    under proposition-indexed products, or sums. *)
Definition alg_flab_subuniverse_forall `{Univalence} (O : Subuniverse)
  (condForall : forall (P : HProp) A, (forall h : P, In O (A h))
    -> In O (forall h : P, A h))
  : IsAlgebraicFlabbyType@{u su} (Type_ O).
Proof.
  rapply (alg_flab_sigma_forall _ (fun X Y f H => @inO_equiv_inO' O X Y H f)).
  - intros X A. apply path_ishprop.
  - intros P A.
    exists _.
    intros s. apply path_ishprop.
Defined. (* data: a flabbiness structure *)

Definition alg_flab_subuniverse_sigma `{Univalence} (O : Subuniverse)
  (condSigma : forall (P : HProp) A, (forall h : P, In O (A h))
    -> In O {h : P & A h})
  : IsAlgebraicFlabbyType@{u su} (Type_ O).
Proof.
  rapply (alg_flab_sigma_sigma _ (fun X Y f H => @inO_equiv_inO' O X Y H f)).
  - intros X A. apply path_ishprop.
  - intros P A.
    exists _.
    intros s. apply path_ishprop.
Defined. (* data: a flabbiness structure *)

(** Reflective subuniverses are closed under all products, so they are
    algebraically flabby. *)
Definition alg_flab_reflective_subuniverse `{Univalence}
  (O : ReflectiveSubuniverse)
  : IsAlgebraicFlabbyType@{u su} (Type_ O)
  := alg_flab_subuniverse_forall _ _.
