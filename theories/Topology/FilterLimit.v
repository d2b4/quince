(** Limits along filters in a topological space. The neighbourhood
    filter [locally x] of a point holds of the neighbourhoods of [x];
    it is a filter, and the filter of the point is finer than it. A
    filter [F] converges to [x] when it is finer than [locally x], and a map [f] tends to [x] along [F] when its image
    filter does, that is, when [F] holds of the preimage of every open
    containing [x]. The filter of a point converges to it, a finer
    filter converges wherever a coarser one does, and a constant map
    tends to its value along any prefilter. For sequences, along
    [eventually], this is the usual definition: each open around the
    limit holds of the sequence from some index on.

    A map is continuous at [x] when it tends to [f x] along
    [locally x]. A continuous map is continuous at every point, and
    continuity at a point composes with limits. In a Hausdorff space,
    where distinct points have disjoint open neighbourhoods, a filter
    converges to at most one point: two limits are not distinct, and
    equal when paths are decidable. A type with decidable paths is
    Hausdorff in the discrete topology.

    That a map continuous at every point is continuous needs the union
    of the opens inside the preimage of an open, a family indexed by
    subsets; as for [neighborhood_isOpen] (see Space), it needs
    propositional resizing and is not stated; MetricLimit proves it for
    maps out of a metric space.

    Translated from UniMath Topology.Topology (Catherine Lelay: [locally],
    [is_filter_lim], [is_lim], [continuous_at], [continuous_comp]) into
    the Coq-HoTT foundation; the characterisation by opens, the
    sequential form and the Hausdorff uniqueness are original over it
    (Bourbaki, General Topology, I.7 and I.8, for the statements).

    Contents:
    1. The neighbourhood filter
    2. Limits of filters and of maps
    3. Continuity at a point
    4. Hausdorff spaces and uniqueness of limits

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions; Hierarchy
    Operations, Notations, HPropLattice, Subsets; HoTT Basics, Types,
    Truncations, Universes.TruncType, Spaces.Nat.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets.
From Quince.Topology Require Import Space Filter FilterConstructions.

Local Open Scope hierarchy_scope.

(** * 1. The neighbourhood filter *)

Definition locally {X : Type} `{Open X} (x : X) : (X -> HProp) -> HProp
  := fun P => Build_HProp (neighborhood x P).

Example locally_discrete {X : Type} (x : X) (P : X -> HProp) (p : P x)
  : @locally X (open_discrete X) x P
  := tr (P; (tt, p, subset_refl P)).

Definition locally_open {X : Type} `{Open X} (U : X -> HProp) (oU : is_open U) (x : X)
  (u : U x)
  : locally x U
  := open_neighborhood U oU x u.

Lemma locally_point {X : Type} `{Open X} (x : X) : filter_le (filter_point x) (locally x).
Proof.
  intros P n. strip_truncations. destruct n as [U [[_ u] s]]. exact (s x u).
Qed.

Global Instance isfilter_locally {X : Type} `{IsTopology X} (x : X) : IsFilter (locally x).
Proof.
  snapply Build_IsFilter.
  - snapply Build_IsPreFilter.
    + intros P Q s n. strip_truncations. destruct n as [U [[oU u] sU]].
      exact (tr (U; (oU, u, subset_trans U P Q sU s))).
    + exact (locally_open ⊤ open_top x tt).
    + intros P Q p q. strip_truncations.
      destruct p as [U [[oU u] sU]], q as [V [[oV v] sV]].
      exact (tr (U ⊓ V; (open_meet U V oU oV, (u, v), subset_meet P Q (U ⊓ V)
        (subset_trans _ U P (subset_meet_l U V) sU)
        (subset_trans _ V Q (subset_meet_r U V) sV)))).
  - intros P n. exact (tr (x; locally_point x P n)).
Defined.

(** * 2. Limits of filters and of maps *)

Definition is_filter_lim {X : Type} `{Open X} (F : (X -> HProp) -> HProp) (x : X) : Type
  := filter_le F (locally x).

Definition is_lim {A X : Type} `{Open X} (f : A -> X) (F : (A -> HProp) -> HProp) (x : X)
  : Type
  := filterlim f F (locally x).

Example is_lim_at {A X : Type} `{Open X} (f : A -> X) (F : (A -> HProp) -> HProp) (x : X)
  : is_lim f F x = is_filter_lim (filter_image f F) x := idpath.

Section Limits.

  Context {A X : Type} `{Open X}.

  Definition is_filter_lim_point (x : X) : is_filter_lim (filter_point x) x
    := locally_point x.

  Definition is_filter_lim_le (F G : (X -> HProp) -> HProp) (x : X) (p : filter_le G F)
    (l : is_filter_lim F x)
    : is_filter_lim G x
    := filter_le_trans G F (locally x) p l.

  (** A map tends to [x] along [F] exactly when [F] holds of the
      preimage of each open containing [x]. *)

  Definition is_lim_open (f : A -> X) (F : (A -> HProp) -> HProp) (x : X)
    (l : is_lim f F x) (U : X -> HProp) (oU : is_open U) (u : U x)
    : F (preimage f U)
    := l U (locally_open U oU x u).

  Lemma is_lim_of_open (f : A -> X) (F : (A -> HProp) -> HProp) `{!IsPreFilter F} (x : X)
    (h : forall U, is_open U -> U x -> F (preimage f U))
    : is_lim f F x.
  Proof.
    intros P n. strip_truncations. destruct n as [U [[oU u] sU]].
    exact (filter_imply (preimage f U) (preimage f P) (fun a => sU (f a)) (h U oU u)).
  Qed.

  Definition is_lim_const (F : (A -> HProp) -> HProp) `{!IsPreFilter F} (x : X)
    : is_lim (fun _ => x) F x
    := fun P n => filter_forall F _ (fun _ => locally_point x P n).

End Limits.

(** For a sequence, the limit along [eventually] is the usual one. *)

Section Sequences.

  Context {X : Type} `{Open X}.

  Definition is_lim_sequence (u : nat -> X) (x : X) (l : is_lim u eventually x)
    (U : X -> HProp) (oU : is_open U) (v : U x)
    : merely {N : nat & forall n, (N <= n)%nat -> U (u n)}
    := is_lim_open u eventually x l U oU v.

  Definition is_lim_of_sequence (u : nat -> X) (x : X)
    (h : forall U, is_open U -> U x -> merely {N : nat & forall n, (N <= n)%nat -> U (u n)})
    : is_lim u eventually x
    := is_lim_of_open u eventually x h.

End Sequences.

Example is_lim_sequence_bool
  : @is_lim nat Bool (open_discrete Bool) (fun n => if n then false else true) eventually true
  := fun P n => tr (1%nat; fun k h => match k as k return (1 <= k)%nat -> P (if k then false else true) with
                                   | O => fun h => match not_lt_zero_r 0 h with end
                                   | S _ => fun _ => locally_point (H := open_discrete Bool) true P n
                                   end h).

(** * 3. Continuity at a point *)

Definition continuous_at {X Y : Type} `{Open X, Open Y} (f : X -> Y) (x : X) : Type
  := is_lim f (locally x) (f x).

Section ContinuousAt.

  Context {A X Y Z : Type} `{Open X, Open Y, Open Z}.

  Lemma continuous_at_of_continuous (f : X -> Y) `{!IsContinuous f} (x : X)
    : continuous_at f x.
  Proof.
    intros P n. strip_truncations. destruct n as [V [[oV v] sV]].
    exact (tr (preimage f V; (continuous_preimage V oV, v, fun a w => sV (f a) w))).
  Qed.

  Definition is_lim_compose (f : A -> X) (g : X -> Y) (F : (A -> HProp) -> HProp) (x : X)
    (l : is_lim f F x) (c : continuous_at g x)
    : is_lim (g o f) F (g x)
    := filterlim_compose f g F (locally x) (locally (g x)) l c.

  Definition continuous_at_idmap (x : X) : continuous_at idmap x := filterlim_idmap _.

  Definition continuous_at_compose (f : X -> Y) (g : Y -> Z) (x : X)
    (c : continuous_at f x) (d : continuous_at g (f x))
    : continuous_at (g o f) x
    := filterlim_compose f g (locally x) (locally (f x)) (locally (g (f x))) c d.

End ContinuousAt.

(** * 4. Hausdorff spaces and uniqueness of limits *)

Class IsHausdorff (X : Type) `{Open X}
  := hausdorff : forall x y : X, x <> y
       -> merely {U : X -> HProp & {V : X -> HProp &
            (is_open U * is_open V * U x * V y * forall z, U z -> V z -> Empty)%type}}.

Section Hausdorff.

  Context {A X : Type} `{IsHausdorff X}.

  Lemma filter_lim_unique (F : (X -> HProp) -> HProp) `{!IsFilter F} (x y : X)
    (lx : is_filter_lim F x) (ly : is_filter_lim F y)
    : ~~ (x = y).
  Proof.
    intro ne. pose proof (hausdorff x y ne) as h. strip_truncations.
    destruct h as [U [V [[[[oU oV] u] v] d]]].
    pose proof (filter_meet U V (lx U (locally_open U oU x u)) (ly V (locally_open V oV y v)))
      as m.
    pose proof (filter_inhabited _ m) as e. strip_truncations.
    exact (d e.1 (fst e.2) (snd e.2)).
  Qed.

  Definition is_lim_unique (f : A -> X) (F : (A -> HProp) -> HProp) `{!IsFilter F} (x y : X)
    (lx : is_lim f F x) (ly : is_lim f F y)
    : ~~ (x = y)
    := filter_lim_unique (filter_image f F) x y lx ly.

  Lemma filter_lim_unique_dec `{DecidablePaths X} (F : (X -> HProp) -> HProp) `{!IsFilter F}
    (x y : X) (lx : is_filter_lim F x) (ly : is_filter_lim F y)
    : x = y.
  Proof.
    destruct (dec_paths x y) as [p | n].
    - exact p.
    - destruct (filter_lim_unique F x y lx ly n).
  Qed.

End Hausdorff.

Definition hausdorff_discrete (X : Type) `{DecidablePaths X}
  : @IsHausdorff X (open_discrete X)
  := fun x y ne => tr (fun z => Build_HProp (x = z); (fun z => Build_HProp (y = z);
       (tt, tt, idpath, idpath, fun z p q => ne (p @ q^)))).
