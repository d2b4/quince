(** Complete lattices: [IsCompleteLattice A] refines [IsLattice A] by
    the supremum [sup f] of every indexed family being its least upper
    bound in the lattice order. The infimum, the top and the bottom are
    derived, with their laws; a complete lattice is a bounded lattice;
    binary joins are suprema over [Bool]. Under Univalence, [HProp] with
    existential quantification is the example.

    Re-proved from UniMath.OrderTheory.Lattice.CompleteHeyting
    (sections 1, 3 and 4: is_complete_lattice, the lub and order laws
    of section 3, and the glb as the supremum of the lower bounds, as
    upstream's complete_heyting_algebra_glb; Niels van der Weide) onto
    the Quince tower. Differences: the supremum is an operation class
    [Sup] and the laws a property class over it, where upstream
    carries the supremum as data in a sigma type; the top and the bottom are derived from the
    supremum, where upstream's are a bounded lattice's data; no
    resizing, so the universe of the index types is a parameter and
    [HProp] has only small suprema. Not ported: the exponential (the
    Heyting part) and its laws, complete_lattice_from_glb, bases and
    complete Boolean algebras (sections 5 to 7).

    Contents:
    1. Upper bounds and [IsCompleteLattice]; a proposition under Funext
    2. The infimum
    3. Top, bottom, the bounded lattice; binary joins as suprema
    4. [HProp] as a complete lattice

    Layer: Hierarchy.

    Provenance: UniMath; module UniMath.OrderTheory.Lattice.CompleteHeyting
    (sections 1, 3 and 4: the lub and the glb, no exponential; top and bottom
    derived here); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 756
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders Lattice LatticeOrder
  BoundedLattice HPropLattice.
Local Open Scope hierarchy_scope.

(** * 1. Complete lattices *)

Definition is_upper_bound {A : Type} `{Le A} {I : Type} (f : I -> A) (x : A) : Type
  := forall i : I, f i ≤ x.

Class IsCompleteLattice (A : Type) `{Meet A, Join A, Sup A} := {
  complete_lattice_lattice :: IsLattice A ;
  sup_upper_bound : forall {I : Type} (f : I -> A), is_upper_bound f (sup f) ;
  sup_least : forall {I : Type} (f : I -> A) (y : A), is_upper_bound f y -> sup f ≤ y }.

Global Instance ishprop_iscompletelattice `{Funext} {A : Type} `{Meet A, Join A, Sup A}
  : IsHProp (IsCompleteLattice A).
Proof.
  apply hprop_allpath. intros [l u s] [l' u' s'].
  destruct (path_ishprop l l'), (path_ishprop u u'), (path_ishprop s s').
  reflexivity.
Qed.

Section CompleteLatticeLemmas.

  Context {A : Type} `{IsCompleteLattice A}.

  (** * 2. The infimum *)

  Definition is_lower_bound {I : Type} (f : I -> A) (x : A) : Type := forall i : I, x ≤ f i.

  (** The supremum of the lower bounds. *)
  Definition inf {I : Type} (f : I -> A) : A
    := sup (fun l : { x : A & is_lower_bound f x } => l.1).

  Lemma inf_lower_bound {I : Type} (f : I -> A) : is_lower_bound f (inf f).
  Proof.
    intro i. exact (sup_least _ (f i) (fun l : { x : A & is_lower_bound f x } => l.2 i)).
  Qed.

  Definition inf_greatest {I : Type} (f : I -> A) (y : A) (h : is_lower_bound f y) : y ≤ inf f
    := sup_upper_bound (fun l : { x : A & is_lower_bound f x } => l.1) (y; h).

  (** * 3. Top, bottom, the bounded lattice *)

  Definition top_sup : A := sup idmap.
  Definition bot_sup : A := sup (fun e : Empty => Empty_rec e).

  Definition le_top_sup (x : A) : x ≤ top_sup := sup_upper_bound idmap x.
  Definition bot_sup_le (x : A) : bot_sup ≤ x := sup_least _ x (fun e => Empty_rec e).

  Definition isboundedlattice_iscompletelattice
    : @IsBoundedLattice A _ _ top_sup bot_sup.
  Proof.
    constructor.
    - exact _.
    - intro x.
      exact (antisymm_lattice_le _ _ (join_le_case _ _ _ (bot_sup_le x) (reflexivity x))
               (join_le_r _ _)).
    - intro x.
      exact (antisymm_lattice_le _ _ (meet_le_r _ _)
               (meet_le_case _ _ _ (le_top_sup x) (reflexivity x))).
  Qed.

  (** A binary join is the supremum of the two-element family. *)
  Lemma join_sup_bool (x y : A) : x ⊔ y = sup (fun b : Bool => if b then x else y).
  Proof.
    apply antisymm_lattice_le.
    - exact (join_le_case _ _ _ (sup_upper_bound _ true) (sup_upper_bound _ false)).
    - apply sup_least. intros [|].
      + exact (join_le_l x y).
      + exact (join_le_r x y).
  Qed.

End CompleteLatticeLemmas.

(** * 4. [HProp] as a complete lattice *)

Global Instance sup_hprop : Sup HProp
  := fun I f => Build_HProp (merely { i : I & f i }).

Example sup_hprop_example : (sup (fun b : Bool => Build_HProp (b = true)) : HProp)
  := tr (true; idpath).

Section HPropCompleteLattice.

  Context `{Univalence}.

  Global Instance iscompletelattice_hprop : IsCompleteLattice HProp.
  Proof.
    constructor.
    - exact _.
    - intros I f i. apply path_iff_hprop.
      + exact fst.
      + intro p. exact (p, tr (i; p)).
    - intros I f y h. apply path_iff_hprop.
      + exact fst.
      + intro s. refine (s, _). strip_truncations. destruct s as [i p].
        exact (snd (transport (fun P : HProp => P) (h i)^ p)).
  Qed.

End HPropCompleteLattice.

(** The suprema of [HProp] are of families indexed in the universe of
    its propositions. The derived [inf] and [top_sup] index a family by
    the carrier itself, one universe up, so they do not apply to [HProp]
    without propositional resizing, which upstream assumes. *)
