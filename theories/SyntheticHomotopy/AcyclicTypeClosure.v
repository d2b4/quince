(** Closure properties of acyclic types. The map from a dependent sum
    [{a : A & P a}] to [Unit] is the projection to [A], whose fibres
    are the types [P a], followed by the map [A -> Unit]; acyclic maps
    compose (SyntheticHomotopy/AcyclicClosure), so a dependent sum of
    acyclic types over an acyclic type is acyclic ([isacyclic_sigma]),
    and so is a product of two acyclic types ([isacyclic_prod]). An
    inhabited type whose identity types are acyclic is acyclic
    ([isacyclic_merely_isacyclic_paths]): for a point [a], the map
    [Unit -> A] at [a] has the fibres [a = b], and the composite
    [Unit -> A -> Unit] is acyclic, so the right cancellation of acyclic
    maps makes [A -> Unit] acyclic.

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.acyclic-maps, lines 501–560
    ([is-acyclic-Σ], [is-acyclic-product],
    [is-acyclic-inhabited-is-acyclic-Id]); Fredrik Bakke, Tom de Jong,
    Egbert Rijke, Vojtěch Štěpančík and the agda-unimath contributors.
    Upstream proves products acyclic through pullbacks; here a product
    is the dependent sum of a constant family.

    Contents:
    1. Dependent sums and products
    2. Inhabited, locally acyclic types

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.acyclic-maps,
    lines 501–560 (`is-acyclic-Σ`, `is-acyclic-product`,
    `is-acyclic-inhabited-is-acyclic-Id`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 586 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber Truncations.Core.
From Quince.SyntheticHomotopy Require Import Acyclic AcyclicMap AcyclicClosure.

(** * 1. Dependent sums and products *)

(** The first projection is acyclic when its fibres are. *)
Definition isacyclicmap_pr1 {A : Type} (P : A -> Type)
  : (forall a, IsAcyclicType (P a)) -> IsAcyclicMap (pr1 : sig P -> A)
  := fun ac a => isacyclic_equiv' (hfiber_fibration a P) (ac a).

Theorem isacyclic_sigma `{Funext} {A : Type} (P : A -> Type)
  : IsAcyclicType A -> (forall a, IsAcyclicType (P a)) -> IsAcyclicType (sig P).
Proof.
  intros acA acP.
  apply (snd (isacyclic_iff_isacyclicmap_const_tt (sig P))).
  exact (isacyclicmap_compose (const_tt A) pr1
           (fst (isacyclic_iff_isacyclicmap_const_tt A) acA) (isacyclicmap_pr1 P acP)).
Qed.

Theorem isacyclic_prod `{Funext} {A B : Type}
  : IsAcyclicType A -> IsAcyclicType B -> IsAcyclicType (A * B).
Proof.
  intros acA acB.
  exact (isacyclic_equiv' (equiv_sigma_prod0 A B)
           (isacyclic_sigma (fun _ : A => B) acA (fun _ => acB))).
Qed.

(** * 2. Inhabited, locally acyclic types *)

(** The fibre of the point [a : Unit -> A] over [b] is [a = b]. *)
Definition equiv_hfiber_unit_point {A : Type} (a b : A)
  : hfiber (fun _ : Unit => a) b <~> (a = b)
  := equiv_contr_sigma (fun _ : Unit => a = b).

Example equiv_hfiber_unit_point_apply {A : Type} (a : A)
  : equiv_hfiber_unit_point a a (tt; idpath) = idpath
  := idpath.

Theorem isacyclic_merely_isacyclic_paths `{Funext} (A : Type)
  : merely A -> (forall a b : A, IsAcyclicType (a = b)) -> IsAcyclicType A.
Proof.
  intros m ac.
  pose proof (ishprop_isacyclic A).
  strip_truncations.
  rename m into a.
  apply (snd (isacyclic_iff_isacyclicmap_const_tt A)).
  apply (isacyclicmap_cancelR (const_tt A) (fun _ : Unit => a)).
  - exact (fst (isacyclic_iff_isacyclicmap_const_tt Unit) isacyclic_unit).
  - exact (fun b => isacyclic_equiv (equiv_hfiber_unit_point a b) (ac a b)).
Qed.
