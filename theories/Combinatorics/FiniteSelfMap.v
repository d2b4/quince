(** Self-maps of a finite type: injective, surjective and an equivalence
    are the same. An injective self-map of a [Finite] type is an
    equivalence: being an equivalence is a proposition, so the type may
    be taken to be [Fin n], through the equivalence it merely has, and
    there FinInjective's [isequiv_fin_injective] applies. A surjective
    self-map merely has a section, by finite choice; the section is
    injective, so an equivalence, and the map, homotopic to its
    inverse, is one too. The same holds for a map [X -> Y] when [X] is
    finite and equivalent to [Y].

    Original. The statements follow Mathlib's
    [Finite.surjective_of_injective], [Finite.injective_iff_surjective],
    [Finite.injective_iff_bijective], [Finite.surjective_iff_bijective]
    and [Finite.injective_iff_surjective_of_equiv] (Data/Fintype/Card.lean,
    Apache-2.0, commit 56a00585), with Mathlib's bijective read as an
    equivalence; the proofs are written here, over Quince's [Fin n],
    with no count of an image.

    Contents:
    1. Injective self-maps
    2. Surjective self-maps
    3. The three conditions agree
    4. Maps between equivalent finite types

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Universes.HSet Truncations.Core
  Modalities.Modality.
From Quince.Combinatorics Require Import FiniteType FiniteDecidable
  FinInjective.

(** * 1. Injective self-maps *)

(** An injective self-map of a finite type is an equivalence. *)
Theorem isequiv_finite_injective `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (inj : IsInjective f)
  : IsEquiv f.
Proof.
  pose proof (merely_equiv_fin X) as m.
  strip_truncations.
  set (g := m o f o m^-1).
  assert (ginj : IsFinInjective g).
  { intros x y p. apply (equiv_inj m^-1). apply inj. exact (equiv_inj m p). }
  pose proof (isequiv_fin_injective g ginj) as ge.
  refine (isequiv_homotopic (m^-1 o g o m) _).
  intro x. unfold g. simpl. rewrite !eissect. reflexivity.
Qed.

Definition equiv_finite_injective `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (inj : IsInjective f)
  : X <~> X
  := Build_Equiv _ _ f (isequiv_finite_injective f inj).

Example equiv_finite_injective_apply `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (inj : IsInjective f) (x : X)
  : equiv_finite_injective f inj x = f x
  := idpath.

(** An embedding of a finite type into itself is an equivalence. *)
Corollary isequiv_finite_embedding `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (e : IsEmbedding f)
  : IsEquiv f.
Proof.
  exact (isequiv_finite_injective f (isinj_embedding f e)).
Qed.

(** * 2. Surjective self-maps *)

(** A surjective self-map of a finite type is an equivalence. *)
Theorem isequiv_finite_surjective `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (s : IsSurjection f)
  : IsEquiv f.
Proof.
  pose proof (finite_choice (hfiber f) (fun _ => tt) (fun y => center _)) as c.
  strip_truncations.
  set (r := fun y => (c y).1).
  assert (rs : f o r == idmap) by exact (fun y => (c y).2).
  assert (rinj : IsInjective r).
  { intros x y p. exact ((rs x)^ @ ap f p @ rs y). }
  pose proof (isequiv_finite_injective r rinj) as re.
  refine (isequiv_homotopic (r^-1) _).
  intro x. exact ((rs (r^-1 x))^ @ ap f (eisretr r x)).
Qed.

Definition equiv_finite_surjective `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (s : IsSurjection f)
  : X <~> X
  := Build_Equiv _ _ f (isequiv_finite_surjective f s).

Example equiv_finite_surjective_apply `{Funext} {X : Type} `{Finite X}
  (f : X -> X) (s : IsSurjection f) (x : X)
  : equiv_finite_surjective f s x = f x
  := idpath.

(** * 3. The three conditions agree *)

Theorem finite_injective_iff_isequiv `{Funext} {X : Type} `{Finite X} (f : X -> X)
  : IsInjective f <-> IsEquiv f.
Proof.
  split.
  - exact (isequiv_finite_injective f).
  - intros e x y p. exact (equiv_inj f p).
Qed.

Theorem finite_surjective_iff_isequiv `{Funext} {X : Type} `{Finite X} (f : X -> X)
  : IsSurjection f <-> IsEquiv f.
Proof.
  split.
  - exact (isequiv_finite_surjective f).
  - intro e. exact _.
Qed.

Theorem finite_injective_iff_surjective `{Funext} {X : Type} `{Finite X} (f : X -> X)
  : IsInjective f <-> IsSurjection f.
Proof.
  split.
  - intro i. pose proof (isequiv_finite_injective f i). exact _.
  - intro s. exact (snd (finite_injective_iff_isequiv f) (isequiv_finite_surjective f s)).
Qed.

(** * 4. Maps between equivalent finite types

    For [f : X -> Y] with [X] finite and [e : X <~> Y], the self-map
    [e^-1 o f] of [X] is injective, surjective or an equivalence
    exactly when [f] is. *)

Theorem isequiv_finite_injective_equiv `{Funext} {X Y : Type} `{Finite X}
  (e : X <~> Y) (f : X -> Y) (inj : IsInjective f)
  : IsEquiv f.
Proof.
  assert (gi : IsInjective (e^-1 o f)).
  { intros x y p. exact (inj x y (equiv_inj e^-1 p)). }
  pose proof (isequiv_finite_injective _ gi) as ge.
  refine (isequiv_homotopic (e o (e^-1 o f)) _).
  intro x. exact (eisretr e (f x)).
Qed.

Theorem isequiv_finite_surjective_equiv `{Funext} {X Y : Type} `{Finite X}
  (e : X <~> Y) (f : X -> Y) (s : IsSurjection f)
  : IsEquiv f.
Proof.
  assert (gs : IsSurjection (e^-1 o f)) by exact _.
  pose proof (isequiv_finite_surjective _ gs) as ge.
  refine (isequiv_homotopic (e o (e^-1 o f)) _).
  intro x. exact (eisretr e (f x)).
Qed.

Theorem finite_injective_iff_surjective_equiv `{Funext} {X Y : Type} `{Finite X}
  (e : X <~> Y) (f : X -> Y)
  : IsInjective f <-> IsSurjection f.
Proof.
  split.
  - intro i. pose proof (isequiv_finite_injective_equiv e f i). exact _.
  - intros s x y p. pose proof (isequiv_finite_surjective_equiv e f s).
    exact (equiv_inj f p).
Qed.
