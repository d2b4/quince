(** Projective types: [X] is projective for a modality [O] when every
    map from [X] lifts, merely, along every surjection between
    [O]-modal types ([IsOProjective]); [X] has [O]-choice when a
    family of merely inhabited [O]-modal types over [X] merely has a
    section ([HasOChoice]). For [O]-modal [X] the two agree, and both
    are equivalent to every surjection onto [X] merely splitting.
    [purely] gives (oo,-1)-projectivity [IsProjective] and
    (oo,-1)-choice [HasChoice], and [Tr n] gives [IsTrProjective n] and
    [HasTrChoice n]. Choice passes to sigma types, and [Unit] is
    projective. Under AC_(oo,-1) (the HoTT Book, first edition, Exercise
    7.8, p. 256) every type merely has a set as projective cover: the
    case [n = oo] of Exercise 7.9 (p. 256), which asks it for an
    [n]-type under AC_(n,-1), not proved here for finite [n]; and the
    projective types are exactly the sets.

    Re-proved from Coq-HoTT (commit fd312335), module Projective; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Projectivity, and surjections splitting
    2. Choice, and its agreement with projectivity
    3. Projectivity and AC_(oo,-1)
    4. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Projective; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 151 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Truncations.Core Truncations.SeparatedTrunc.
From HoTT Require Import Modalities.Modality Modalities.Identity.
From HoTT Require Import Limits.Pullback.

(** * 1. Projectivity, and surjections splitting *)

(** [X] is [O]-projective: a map from [X] to an [O]-modal type lifts,
    merely, along any surjection from an [O]-modal type. Quantifying
    over a modality takes in every truncation level, infinity
    included. *)
Definition IsOProjective (O : Modality) (X : Type) : Type
  := forall A, In O A -> forall B, In O B ->
     forall f : X -> B, forall p : A -> B,
     IsSurjection p -> merely (exists s : X -> A, p o s == f).

(** (oo,-1)-projectivity. *)
Notation IsProjective := (IsOProjective purely).

(** (n,-1)-projectivity. *)
Notation IsTrProjective n := (IsOProjective (Tr n)).

(** An [O]-modal [X] is [O]-projective exactly when every surjection
    onto it from an [O]-modal type merely splits; a lift of [f] along
    [p] is a splitting of the pullback of [p] along [f]. *)
Proposition iff_isoprojective_surjections_split
  (O : Modality) (X : Type) `{In O X}
  : IsOProjective O X <->
    (forall (Y : Type), In O Y -> forall (p : Y -> X),
          IsSurjection p -> merely (exists s : X -> Y, p o s == idmap)).
Proof.
  split.
  - intros isprojX Y oY p S.
    exact (isprojX Y _ X _ idmap p S).
  - intros splits A oA B oB f p S.
    pose proof (splits (Pullback p f) _ pullback_pr2 _) as s'.
    strip_truncations.
    destruct s' as [s E].
    refine (tr (pullback_pr1 o s; _)).
    intro x.
    exact (pullback_commsq p f (s x) @ ap f (E x)).
Defined. (* computes: hasochoice_unit_bool reduces through it *)

Corollary equiv_isoprojective_surjections_split
  `{Funext} (O : Modality) (X : Type) `{In O X}
  : IsOProjective O X <~>
    (forall (Y : Type), In O Y -> forall (p : Y -> X),
          IsSurjection p -> merely (exists s : X -> Y, p o s == idmap)).
Proof.
  exact (equiv_iff_hprop_uncurried (iff_isoprojective_surjections_split O X)).
Qed.

(** * 2. Choice, and its agreement with projectivity *)

(** [X] has [O]-choice: choices indexed by [X] among [O]-modal types
    can be made, merely. Topos theory calls such an [X] projective;
    the name [HasOChoice] keeps it apart from [IsOProjective]. *)
Class HasOChoice (O : Modality) (A : Type) :=
  hasochoice :
    forall (B : A -> Type), (forall x, In O (B x)) ->
    (forall x, merely (B x)) -> merely (forall x, B x).

(** (oo,-1)-choice. *)
Notation HasChoice := (HasOChoice purely).

(** (n,-1)-choice. *)
Notation HasTrChoice n := (HasOChoice (Tr n)).

(** Choice over [A] and over each [B a] gives choice over the sum:
    choose in each fibre, then choose the family of those choices. *)
Global Instance hasochoice_sigma
  `{Funext} {A : Type} {B : A -> Type} (O : Modality)
  (chA : HasOChoice O A)
  (chB : forall a : A, HasOChoice O (B a))
  : HasOChoice O {a : A | B a}.
Proof.
  intros C sC f.
  set (f' := fun a => chB a (fun b => C (a; b)) _ (fun b => f (a; b))).
  specialize (chA (fun a => forall b, C (a; b)) _ f').
  strip_truncations.
  apply tr.
  intros [a b].
  exact (chA a b).
Qed.

(** Choice gives projectivity: choose a point in each fibre of the
    surjection over [f x]. *)
Proposition isoprojective_ochoice (O : Modality) (X : Type)
  : HasOChoice O X -> IsOProjective O X.
Proof.
  intros chX A ? B ? f p S.
  assert (g : merely (forall x:X, hfiber p (f x))).
  - rapply chX.
    intro x.
    exact (center _).
  - strip_truncations; apply tr.
    exists (fun x:X => pr1 (g x)).
    intro x.
    exact (g x).2.
Defined. (* computes: hasochoice_unit_bool reduces through it *)

(** For [O]-modal [X], projectivity gives choice: the first
    projection of [{x : X & P x}] is a surjection, and a splitting of
    it is a choice. *)
Proposition hasochoice_oprojective (O : Modality) (X : Type) `{In O X}
  : IsOProjective O X -> HasOChoice O X.
Proof.
  refine (_ o fst (iff_isoprojective_surjections_split O X)).
  intros splits P oP S.
  specialize splits with {x : X & P x} pr1.
  pose proof (splits _ (fst (iff_merely_issurjection P) S)) as M.
  clear S splits.
  strip_truncations; apply tr.
  destruct M as [s p].
  intro x.
  exact (transport _ (p x) (s x).2).
Defined. (* computes: hasochoice_unit_bool reduces through it *)

Proposition iff_isoprojective_hasochoice (O : Modality) (X : Type) `{In O X}
  : IsOProjective O X <-> HasOChoice O X.
Proof.
  split.
  - apply hasochoice_oprojective. exact _.
  - apply isoprojective_ochoice.
Defined. (* computes: hasochoice_unit_bool reduces through it *)

Proposition equiv_isoprojective_hasochoice
  `{Funext} (O : Modality) (X : Type) `{In O X}
  : IsOProjective O X <~> HasOChoice O X.
Proof.
  refine (equiv_iff_hprop_uncurried (iff_isoprojective_hasochoice O X)).
  exact istrunc_forall.
Qed.

(** [Unit] has choice, so it is projective. *)
Proposition isprojective_unit : IsProjective Unit.
Proof.
  apply (isoprojective_ochoice purely Unit).
  intros P trP S.
  specialize S with tt.
  strip_truncations; apply tr.
  apply Unit_ind.
  exact S.
Defined. (* computes: hasochoice_unit_bool reduces through it *)

(** * 3. Projectivity and AC_(oo,-1) *)

(** AC_(oo,-1) is the HoTT Book's Exercise 7.8: every set has choice.
    Upstream leaves the generalization to (n,m) as a TODO. *)
Section AC_oo_neg1.

  Context {AC : forall X : HSet, HasChoice X}.

  (** Under AC_(oo,-1) every type merely has a projective cover
      (the HoTT Book's Exercise 7.9 at [n = oo]): a section of [tr : A -> Tr 0 A],
      which exists by choice, is a surjection from a set onto [A]. *)
  Proposition projective_cover_AC `{Univalence} (A : Type)
    : merely (exists X:HSet, exists p : X -> A, IsSurjection p).
  Proof.
    pose (X := Build_HSet (Tr 0 A)).
    pose proof ((equiv_isoprojective_hasochoice _ X)^-1 (AC X)) as P.
    pose proof (P A _ X _ idmap tr _) as F; clear P.
    strip_truncations.
    destruct F as [f p].
    refine (tr (X; (f; BuildIsSurjection f _))).
    intro a; unfold hfiber.
    apply equiv_O_sigma_O.
    refine (tr (tr a; _)).
    rapply (equiv_path_Tr _ _)^-1%equiv.
    apply p.
  Qed.

  (** Under AC_(oo,-1) the projective types are exactly the sets: a
      projective type is a retract of its projective cover, a set. *)
  Theorem equiv_isprojective_ishset_AC `{Univalence} (X : Type)
    : IsProjective X <~> IsHSet X.
  Proof.
    apply equiv_iff_hprop.
    - intro isprojX.
      pose proof (projective_cover_AC X) as P; strip_truncations.
      destruct P as [P [p issurj_p]].
      pose proof (isprojX P _ X _ idmap p issurj_p) as S; strip_truncations.
      exact (inO_retract_inO (Tr 0) X P S.1 p S.2).
    - intro ishsetX.
      apply (equiv_isoprojective_hasochoice purely X)^-1.
      rapply AC.
  Qed.

End AC_oo_neg1.

(** * 4. Examples *)

(** The identity of [Bool] lifts along itself: the lift that
    [isprojective_unit] gives for a point of [Bool], composed with the
    point, is a map [Unit -> Bool] sending [tt] to [true]. *)
Example isoprojective_unit_lift
  : merely (exists s : Unit -> Bool, idmap o s == (fun _ => true))
  := isprojective_unit Bool _ Bool _ (fun _ => true) idmap _.

(** Choice over [Unit] for the family [fun _ => Bool], with the point
    [true] merely in each fibre, computes: the chosen family, taken at
    [tt], is [true]. *)
Example hasochoice_unit_bool
  : Trunc_functor (-1) (fun g : Unit -> Bool => g tt)
      ((fst (iff_isoprojective_hasochoice purely Unit) isprojective_unit)
        (fun _ => Bool) _ (fun _ => tr true))
    = tr true.
Proof. reflexivity. Qed.
