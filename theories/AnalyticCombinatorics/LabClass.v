(** Labelled combinatorial classes. A labelled class is a family of
    structures [G L] on label types [L], with a relabelling [G L <~> G L']
    along each equivalence [L <~> L'] and finitely many structures on a
    finite label type ([IsLabClass]). Its counting sequence counts the
    structures on [Fin n] ([lab_count]); relabelling makes it the count
    on any label type with [n] elements ([lab_count_equiv]). The class
    with one structure on each label type of size [k] ([lab_point k],
    the structures [merely (L <~> Fin k)]) is the neutral class at
    [k = 0] and the atomic class at [k = 1] ([lab_count_point]). The sum
    of two classes adds counts ([lab_count_sum]). Urns, one structure on
    every label type ([lab_urn]), count [1] ([lab_count_urn]);
    permutations, the structures [L <~> L] ([lab_perm], under [Funext]),
    count [n!] ([lab_count_perm]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), chapter II: the neutral and atomic
    classes, p. 98; Examples II.2 (permutations, [Pₙ = n!]) and II.3
    (urns, [Uₙ = 1]), pp. 98–99 (pages rendered 2026-11-17). The book's
    labelled objects carry the integer labels [1, …, n]; here, as in
    Yorgey's species in *Combinatorial Species and Labelled Structures*
    (PhD thesis, 2014), as docs/hints/30-analytic-combinatorics.md,
    Combinatorial classes (b), Route, reads it, a structure lives on any finite
    label type and is moved along equivalences, and the count is taken on
    [Fin n]. The relabelling is data with no functoriality laws, which
    no count here needs. The hint's lemmas 1, 3 and 11 give the route.

    Contents:
    1. Labelled classes and counts
    2. The one-structure classes: neutral and atom
    3. Sum
    4. Urns and permutations
    5. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType FiniteClosure Counting Factorial.

(** * 1. Labelled classes and counts *)

(** Structures on label types, moved along equivalences of labels, with
    finitely many on a finite label type. *)
Class IsLabClass (G : Type -> Type) :=
  { lab_relabel : forall {L L' : Type}, L <~> L' -> G L <~> G L' ;
    lab_finite : forall (L : Type), Finite L -> Finite (G L) }.

Global Existing Instance lab_finite.

(** [Aₙ], the number of structures on the labels [Fin n]. *)
Definition lab_count (G : Type -> Type) `{IsLabClass G} (n : nat) : nat
  := fcard (G (Fin n)).

(** The count on any finite label type is the count at its size. *)
Lemma lab_count_equiv (G : Type -> Type) `{IsLabClass G} (L : Type) `{Finite L}
  : fcard (G L) = lab_count G (fcard L).
Proof.
  pose proof (merely_equiv_fin L) as e. strip_truncations.
  exact (fcard_equiv' (lab_relabel e)).
Qed.

(** * 2. The one-structure classes: neutral and atom *)

(** One structure on each label type with [k] elements. *)
Definition lab_point (k : nat) : Type -> Type := fun L => merely (L <~> Fin k).

(** On a finite label type, a structure is the fact [fcard L = k]. *)
Definition lab_point_iff (k : nat) (L : Type) `{Finite L}
  : lab_point k L <~> (fcard L = k).
Proof.
  apply equiv_iff_hprop.
  - intro e. strip_truncations. exact (fcard_equiv' e).
  - intro p. pose proof (merely_equiv_fin L) as e. strip_truncations.
    exact (tr (transport (fun m => L <~> Fin m) p e)).
Defined. (* computes: counts of [lab_point k] reduce through it, as the Examples show *)

Global Instance islabclass_point (k : nat) : IsLabClass (lab_point k).
Proof.
  snapply Build_IsLabClass.
  - intros L L' e. apply equiv_iff_hprop.
    + intro f. strip_truncations. exact (tr (f oE e^-1)).
    + intro f. strip_truncations. exact (tr (f oE e)).
  - intros L fL.
    exact (finite_equiv' _ (lab_point_iff k L)^-1 (finite_decidable_hprop _)).
Defined. (* computes: the counts, as the Examples show *)

Lemma lab_count_point (k n : nat)
  : lab_count (lab_point k) n = if dec (n = k) then 1%nat else 0%nat.
Proof.
  refine (fcard_equiv' (lab_point_iff k (Fin n)) (H0 := finite_decidable_hprop _) @ _).
  exact (fcard_decidable_hprop (n = k)).
Qed.

(** The neutral class [E]: one structure, of size [0]. *)
Definition lab_neutral : Type -> Type := lab_point 0.

(** The atomic class [Z]: one structure, of size [1]. *)
Definition lab_atom : Type -> Type := lab_point 1.

(** * 3. Sum *)

Definition lab_sum (G H : Type -> Type) : Type -> Type := fun L => G L + H L.

Global Instance islabclass_sum (G H : Type -> Type) `{IsLabClass G} `{IsLabClass H}
  : IsLabClass (lab_sum G H).
Proof.
  snapply Build_IsLabClass.
  - intros L L' e. exact (equiv_functor_sum' (lab_relabel e) (lab_relabel e)).
  - intros L fL. exact (finite_sum _ _).
Defined. (* computes: the counts *)

Lemma lab_count_sum (G H : Type -> Type) `{IsLabClass G} `{IsLabClass H} (n : nat)
  : lab_count (lab_sum G H) n = (lab_count G n + lab_count H n)%nat.
Proof. exact (fcard_sum _ _). Qed.

(** * 4. Urns and permutations *)

(** Example II.3: urns, one structure on every label type. *)
Definition lab_urn : Type -> Type := fun _ => Unit.

Global Instance islabclass_urn : IsLabClass lab_urn.
Proof.
  snapply Build_IsLabClass.
  - intros L L' e. exact equiv_idmap.
  - intros L fL. exact finite_unit.
Defined. (* computes: the counts *)

Definition lab_count_urn (n : nat) : lab_count lab_urn n = 1%nat := idpath.

(** Example II.2: permutations, the structures [L <~> L]. *)
Definition lab_perm : Type -> Type := fun L => L <~> L.

Global Instance islabclass_perm `{Funext} : IsLabClass lab_perm.
Proof.
  snapply Build_IsLabClass.
  - intros L L' e. exact (equiv_functor_equiv e e).
  - intros L fL. exact (finite_aut L).
Defined. (* computes: the counts *)

(** [Pₙ = n!]. *)
Lemma lab_count_perm `{Funext} (n : nat) : lab_count lab_perm n = factorial n.
Proof. exact (fcard_aut (Fin n)). Qed.

(** * 5. Examples *)

Example lab_count_atom_1 : lab_count lab_atom 1 = 1%nat := idpath.

Example lab_count_atom_2 : lab_count lab_atom 2 = 0%nat := idpath.

Example lab_count_neutral_0 : lab_count lab_neutral 0 = 1%nat := idpath.

(** [E + Z + U] has two structures on one label. *)
Example lab_count_sum_1 : lab_count (lab_sum lab_atom (lab_sum lab_neutral lab_urn)) 1 = 2%nat
  := idpath.

Example lab_count_perm_3 `{Funext} : lab_count lab_perm 3 = 6%nat
  := lab_count_perm 3.
