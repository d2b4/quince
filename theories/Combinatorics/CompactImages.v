(** Compact and searchable types under Univalence: the type of
    propositions is searchable; a type whose set truncation has a section
    is compact exactly when its set truncation is; the image of a
    searchable or compact type under a surjection is searchable or
    compact; so pointed connected types and suspensions are searchable.

    Re-proved from Coq-HoTT Misc.CompactTypes ([issearchable_hprop] to
    [issearchable_suspension]); contributors thchatzidiamantis and Dan
    Christensen. The surjection lemmas take an [IsSurjection] instance
    rather than an explicit argument.

    Contents:
    1. The type of propositions
    2. Set truncation and images

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Misc.CompactTypes (issearchable_hprop to
    issearchable_suspension); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    434 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Universes.TruncType Universes.HProp Pointed.Core.
From Quince.Hierarchy Require Import Suspension.
From Quince Require Import Combinatorics.CompactTypes Combinatorics.CompactClosure.

(** * 1. The type of propositions *)

(** The witness is [False] when [P] holds of [True], and [True]
    otherwise: a decidable family of propositions on [HProp] holding at
    [True] and at [False] is not not constant. *)
Definition issearchable_hprop `{Univalence} : IsSearchable HProp.
Proof.
  apply issearchable_issearchableprops.
  intros P dP.
  destruct (dP Unit_hp) as [t | f].
  - exists False_hp; intros p a.
    apply (stable_decidable (P a)).
    exact (not_not_constant_family_hprop P t p a).
  - exact (Unit_hp; fun h => Empty_rec (f h)).
Defined. (* data: a witness, computed with *)

Example issearchable_hprop_unit `{Univalence}
  : (issearchable_hprop (fun _ => Empty) _).1 = Unit_hp
  := idpath.

(** * 2. Set truncation and images *)

(** When the set truncation map has a section, a type is compact exactly
    when its set truncation is. *)
Definition issigmacompact_iff_issigmacompact_set_trunc `{Univalence} {A : Type}
  (f : Tr 0 A -> A) (s : tr o f == idmap)
  : IsSigmaCompact A <-> IsSigmaCompact (Tr 0 A).
Proof.
  split.
  1: exact (issigmacompact_retract s).
  intro cpt; apply issigmacompact_issigmacompactprops.
  intros P dP.
  destruct (cpt (Trunc_rec P)) as [l | r].
  - intro a; strip_truncations.
    exact (dP a).
  - left; exists (f l.1).
    exact ((ap (Trunc_rec P) (s l.1))^ # l.2).
  - right; exact (fun a => r (tr a.1; a.2)).
Defined. (* data: a witness, computed with *)

Definition issearchableprops_image `{Univalence} {A B : Type}
  (s : IsSearchableProps A) (f : A -> B) `{IsSurjection f}
  : IsSearchableProps B.
Proof.
  intros P dP.
  destruct (s (P o f) _) as [w hw].
  exact (f w; fun t => conn_map_elim _ f _ (hw t)).
Defined. (* data: a witness, computed with *)

Definition issearchable_image `{Univalence} {A B : Type}
  (s : IsSearchable A) (f : A -> B) `{IsSurjection f}
  : IsSearchable B
  := issearchable_issearchableprops
       (issearchableprops_image (fun P => s P) f).

Definition issigmacompact_image `{Univalence} {A B : Type}
  (c : IsSigmaCompact A) (f : A -> B) `{IsSurjection f}
  : IsSigmaCompact B.
Proof.
  apply issigmacompact_iff_not_or_issearchable.
  destruct (fst (issigmacompact_iff_not_or_issearchable A) c) as [n | s].
  - left; intro b.
    exact (conn_map_elim (-1) f (fun _ => Build_HProp Empty) n b).
  - right; exact (issearchable_image s f).
Defined. (* data: a witness, computed with *)

(** A pointed connected type is the image of [Unit]. *)
Definition issearchable_isconnected_ptype `{Univalence} (A : pType)
  `{IsConnected 0 A}
  : IsSearchable A
  := issearchable_image (issearchable_contr (A := Unit)) (fun _ : Unit => point A).

(** A suspension is the image of [Bool], at its two poles. *)
Definition issearchable_suspension `{Univalence} (A : Type)
  : IsSearchable (Susp A).
Proof.
  snrefine (issearchable_image issearchable_bool (Bool_rec _ North South)).
  snapply Susp_ind; cbn.
  1,2: rapply contr_inhabited_hprop; apply tr.
  1: exact (true; idpath).
  1: exact (false; idpath).
  intro x; by apply path_ishprop.
Defined. (* data: a witness, computed with *)

Example issearchable_suspension_south `{Univalence} (A : Type)
  : (issearchable_suspension A (fun _ => Empty) _).1 = South
  := idpath.
