(** The VC dimension and the growth function of a class of binary
    hypotheses, as bounds, and the Sauer-Shelah lemma for a class. A
    class is a family [h : I -> D -> Bool]. A labelling [u] of points
    [c : Fin m -> D] is realised when some hypothesis gives it. The
    class has VC dimension at most [d] when no [m] points with every
    labelling realised have [m > d]; its growth function is at most
    [t] at [m] when no set of labellings of [m] points, each realised,
    has more than [t] members. Neither the maximum of Definition 6.5
    nor that of Definition 6.9 is defined: both are stated as bounds.
    Lemma 6.10: a class of VC dimension at most [d] has growth at most
    [sum_{i <= d} C(m, i)] at every [m].

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: Definitions 6.2 and
    6.3 (p. 69), 6.5 (p. 70) and 6.9 (p. 74), and the first bound of
    Lemma 6.10 (p. 74), from Combinatorics/Shattering's form for a set
    of patterns.

    Contents:
    1. Realised labellings, VC dimension and growth
    2. Shattered subsets of realised labellings
    3. The Sauer-Shelah lemma for a class

    Layer: Learning.
    Dependencies: Combinatorics PatternCount, Shattering, FinSubsets,
    FinSubsetsCard, FiniteType, FiniteSubset, BinomialCoefficient;
    Hierarchy FinSets, Operations, Notations, RangeSum; HoTT Basics,
    Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations RangeSum.
From Quince.Combinatorics Require Import FinSubsets FinSubsetsCard FiniteType
  FiniteSubset BinomialCoefficient PatternCount Shattering.

(** The natural numbers as the carrier of the sums, as in
    Combinatorics/Shattering. *)
#[local] Instance plus_nat_vc_dimension : Plus nat := nat_add.
#[local] Instance zero_nat_vc_dimension : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Realised labellings, VC dimension and growth *)

Section Class.
  Context {I D : Type} (h : I -> D -> Bool).

  (** The labelling [u] of the points [c] is in the restriction of the
      class to them (Definition 6.2). *)
  Definition realised {m : nat} (c : Fin m -> D) (u : Fin m -> Bool) : Type
    := merely {i : I & forall j, h i (c j) = u j}.

  (** Every [m] points shattered by the class (Definition 6.3) number at
      most [d] (Definition 6.5). *)
  Definition VCdimLe (d : nat) : Type
    := forall (m : nat) (c : Fin m -> D), (forall v, realised c v) -> m <= d.

  (** Every set of realised labellings of [m] points has at most [t]
      members (Definition 6.9). *)
  Definition GrowthLe (m t : nat) : Type
    := forall (c : Fin m -> D) (A : (Fin m -> Bool) -> Bool),
       (forall u, A u = true -> realised c u) -> npatterns m A <= t.

  (** * 2. Shattered subsets of realised labellings *)

  (** A subset [B] of the points shattered by realised labellings gives
      [|B|] points, those of [B] listed in some order, with every
      labelling realised. *)
  Lemma shattered_realised_le `{Funext} (d : nat) (hv : VCdimLe d) {m : nat}
    (c : Fin m -> D) (A : (Fin m -> Bool) -> Bool)
    (hA : forall u, A u = true -> realised c u)
    (B : Fin m -> Bool) (s : shatters A B)
    : subset_size B <= d.
  Proof.
    rewrite subset_size_fcard.
    pose proof (merely_equiv_fin {x : Fin m & B x = true}) as t.
    strip_truncations. rename t into e.
    apply (hv _ (fun j => c (e^-1 j).1)). intros v'.
    pose (v x := match dec (B x = true) with
                 | inl p => v' (e (x; p))
                 | inr _ => false
                 end).
    pose proof (s v) as t. strip_truncations. destruct t as [u [k1 k2]].
    pose proof (hA u k1) as t. strip_truncations. destruct t as [i hi].
    apply tr. exists i. intros j.
    refine (hi _ @ k2 _ (e^-1 j).2 @ _). unfold v.
    destruct (dec (B (e^-1 j).1 = true)) as [p | n].
    - refine (ap (fun y => v' (e y)) _ @ ap v' (eisretr e j)).
      exact (path_sigma_hprop ((e^-1 j).1; p) (e^-1 j) idpath).
    - elim (n (e^-1 j).2).
  Qed.

  (** * 3. The Sauer-Shelah lemma for a class *)

  (** Lemma 6.10: VC dimension at most [d] bounds the growth at [m] by
      [sum_{i <= d} C(m, i)]. *)
  Theorem growth_of_vcdim `{Funext} (d : nat) (hv : VCdimLe d) (m : nat)
    : GrowthLe m (sum_range (nat_choose m) (S d)).
  Proof.
    intros c A hA.
    exact (sauer_shelah m d A (shattered_realised_le d hv c A hA)).
  Qed.

End Class.

(** The constant class [true] realises the labelling [true] everywhere,
    but no labelling with a [false]: its VC dimension is [0], and its
    growth is [1]. *)
Example realised_const (m : nat)
  : realised (fun (_ : Unit) (_ : Unit) => true) (fun _ : Fin m => tt) (fun _ => true)
  := tr (tt; fun _ => idpath).

Example vcdimle_const : VCdimLe (fun (_ : Unit) (_ : Unit) => true) 0.
Proof.
  intros [| m] c hv; [exact _ |].
  pose proof (hv (fun _ => false)) as t. strip_truncations.
  elim (false_ne_true (t.2 (inr tt))^).
Qed.

Example growthle_const `{Funext} (m : nat)
  : GrowthLe (fun (_ : Unit) (_ : Unit) => true) m 1.
Proof.
  refine (transport (GrowthLe _ m) _ (growth_of_vcdim _ 0 vcdimle_const m)).
  exact (nat_choose_zero_r m).
Qed.
