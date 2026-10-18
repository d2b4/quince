(** Filters. A prefilter on a type [X] is a predicate [F] on the
    subsets [X -> HProp] of Hierarchy/Subsets that is closed upwards,
    holds of the whole type, and is closed under binary meets; a filter
    is a prefilter whose members are inhabited. From the laws, a
    prefilter holds of every subset that holds everywhere and of finite
    meets of its members, a filter never holds of the empty subset, a
    proposition it holds of as a constant subset is true, and there is
    no filter on the empty type.

    Filters are ordered by refinement: [filter_le F G], [F] finer than
    [G], when every member of [G] is a member of [F], which is inclusion
    [subset G F] of subsets of subsets, so it is reflexive, transitive
    and, under Univalence, antisymmetric. The image of a filter along a
    map [f] holds of the subsets whose preimage it holds of, and is
    again a (pre)filter; a map tends to [G] along [F] ([filterlim]) when
    the image of [F] is finer than [G]. Limits along filters compose,
    and are monotone in both filters.

    Translated from UniMath Topology.Filters (Catherine Lelay, sections
    Filter_def, PreFilter_pty, Filter_pty, the order on filters,
    filterim and the filter version of limits: [isPreFilter],
    [isFilter], [filter_forall], [filter_const], [emptynofilter],
    [filter_le], [filterim], [filterlim], [filterlim_comp],
    [filterlim_decr_1], [filterlim_incr_2]) into the Coq-HoTT
    foundation. Upstream states closure under finite meets over
    sequences and derives the binary law; here the binary law is the
    field and finite meets over [Fin n] the consequence. Upstream's
    [filter_const] concludes a double negation; a filter's inhabited
    member gives the proposition itself.

    Contents:
    1. Prefilters and filters
    2. Consequences of the laws
    3. The order on filters
    4. Images and limits along filters

    Layer: Topology.
    Dependencies: Space; Hierarchy Operations, Notations, HPropLattice,
    CompleteLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, Spaces.Finite.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations HPropLattice CompleteLattice Subsets.
From Quince.Topology Require Import Space.

Local Open Scope hierarchy_scope.

(** * 1. Prefilters and filters

    A type carries many filters, so the filter [F] is an explicit
    argument rather than an operation class. *)

Class IsPreFilter {X : Type} (F : (X -> HProp) -> HProp) := {
  filter_imply : forall P Q : X -> HProp, subset P Q -> F P -> F Q ;
  filter_top : F ⊤ ;
  filter_meet : forall P Q : X -> HProp, F P -> F Q -> F (P ⊓ Q) }.

Class IsFilter {X : Type} (F : (X -> HProp) -> HProp) := {
  filter_prefilter :: IsPreFilter F ;
  filter_inhabited : forall P : X -> HProp, F P -> merely {x : X & P x} }.

(** * 2. Consequences of the laws *)

Section Laws.

  Context {X : Type} (F : (X -> HProp) -> HProp).

  Definition filter_forall `{!IsPreFilter F} (P : X -> HProp) (h : forall x, P x) : F P
    := filter_imply ⊤ P (fun x _ => h x) filter_top.

  Lemma filter_meet_fin `{!IsPreFilter F} (n : nat) (P : Fin n -> X -> HProp)
    (h : forall i, F (P i))
    : F (meet_fin n P).
  Proof.
    induction n as [| n IH].
    - exact filter_top.
    - exact (filter_meet _ _ (IH _ (fun i => h (inl i))) (h (inr tt))).
  Qed.

  Lemma filter_not_bot `{!IsFilter F} : ~ F ⊥.
  Proof.
    intro b. pose proof (filter_inhabited _ b) as e. strip_truncations. exact e.2.
  Qed.

  Lemma filter_const `{!IsFilter F} (A : HProp) (a : F (fun _ => A)) : A.
  Proof.
    pose proof (filter_inhabited _ a) as e. strip_truncations. exact e.2.
  Qed.

  Lemma filter_merely_point `{!IsFilter F} : merely X.
  Proof.
    pose proof (filter_inhabited _ filter_top) as e. strip_truncations. exact (tr e.1).
  Qed.

End Laws.

Lemma empty_no_filter (F : (Empty -> HProp) -> HProp) : ~ IsFilter F.
Proof.
  intro h. pose proof (filter_merely_point F) as e. strip_truncations. exact e.
Qed.

(** * 3. The order on filters

    [filter_le F G] reads "[F] is finer than [G]": every member of [G]
    is a member of [F]. *)

Definition filter_le {X : Type} (F G : (X -> HProp) -> HProp) : Type := subset G F.

Example filter_le_at {X : Type} (F G : (X -> HProp) -> HProp)
  : filter_le F G = forall P, G P -> F P := idpath.

Section Order.

  Context {X : Type}.

  Definition filter_le_refl (F : (X -> HProp) -> HProp) : filter_le F F := subset_refl F.

  Definition filter_le_trans (F G H : (X -> HProp) -> HProp)
    (p : filter_le F G) (q : filter_le G H)
    : filter_le F H
    := subset_trans H G F q p.

  Lemma filter_le_antisym `{Univalence} (F G : (X -> HProp) -> HProp)
    (p : filter_le F G) (q : filter_le G F)
    : F = G.
  Proof. exact (path_subset F G q p). Qed.

  (** Every prefilter is finer than the filter of the subsets that hold
      everywhere. *)

  Definition filter_le_forall (F : (X -> HProp) -> HProp) `{!IsPreFilter F}
    : filter_le F (fun P => Build_HProp (merely (forall x, P x)))
    := fun P h => Trunc_rec (filter_forall F P) h.

End Order.

(** * 4. Images and limits along filters

    The image of [F] along [f] is the preimage of [F] along [preimage f],
    so it holds of [P] when [F] holds of [preimage f P]. *)

Definition filter_image {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp)
  : (Y -> HProp) -> HProp
  := preimage (preimage f) F.

Example filter_image_at {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp) (P : Y -> HProp)
  : filter_image f F P = F (fun x => P (f x)) := idpath.

Example filter_image_compose {X Y Z : Type} (f : X -> Y) (g : Y -> Z)
  (F : (X -> HProp) -> HProp)
  : filter_image (g o f) F = filter_image g (filter_image f F) := idpath.

Section Image.

  Context {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp).

  Global Instance isprefilter_image `{!IsPreFilter F} : IsPreFilter (filter_image f F).
  Proof.
    snapply Build_IsPreFilter.
    - intros P Q s. exact (filter_imply (preimage f P) (preimage f Q) (fun x => s (f x))).
    - exact (filter_top (F := F)).
    - intros P Q. exact (filter_meet (preimage f P) (preimage f Q)).
  Defined.

  Global Instance isfilter_image `{!IsFilter F} : IsFilter (filter_image f F).
  Proof.
    snapply Build_IsFilter.
    - exact _.
    - intros P h. pose proof (filter_inhabited (F := F) _ h) as e. strip_truncations.
      exact (tr (f e.1; e.2)).
  Defined.

  Definition filter_image_le (G : (X -> HProp) -> HProp) (p : filter_le F G)
    : filter_le (filter_image f F) (filter_image f G)
    := fun P => p (preimage f P).

End Image.

(** A map [f] tends to [G] along [F] when every member of [G] has a
    preimage in [F]. *)

Definition filterlim {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp)
  (G : (Y -> HProp) -> HProp)
  : Type
  := filter_le (filter_image f F) G.

Example filterlim_at {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp)
  (G : (Y -> HProp) -> HProp)
  : filterlim f F G = forall P, G P -> F (preimage f P) := idpath.

Section Limits.

  Context {X Y Z : Type}.

  Definition filterlim_idmap (F : (X -> HProp) -> HProp) : filterlim idmap F F
    := filter_le_refl F.

  Definition filterlim_compose (f : X -> Y) (g : Y -> Z) (F : (X -> HProp) -> HProp)
    (G : (Y -> HProp) -> HProp) (H : (Z -> HProp) -> HProp)
    (p : filterlim f F G) (q : filterlim g G H)
    : filterlim (g o f) F H
    := fun P h => p (preimage g P) (q P h).

  Definition filterlim_le_l (f : X -> Y) (F F' : (X -> HProp) -> HProp)
    (G : (Y -> HProp) -> HProp) (p : filter_le F' F) (q : filterlim f F G)
    : filterlim f F' G
    := fun P h => p _ (q P h).

  Definition filterlim_le_r (f : X -> Y) (F : (X -> HProp) -> HProp)
    (G G' : (Y -> HProp) -> HProp) (p : filter_le G G') (q : filterlim f F G)
    : filterlim f F G'
    := fun P h => q P (p P h).

End Limits.
