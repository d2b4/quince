(** Compact and searchable types. A type is Σ-compact when every
    decidable family over it has a decidable Σ-type, and searchable when
    every decidable family has a universal witness, a point at which the
    family holding means it holds everywhere. The equivalent forms of
    compactness, closure under retracts and equivalences, a compact type
    decidable, and searchable as compact and inhabited;
    [CompactClosure] has the compact types and the closure under
    Σ-types, sums and products.

    Re-proved from Coq-HoTT Misc.CompactTypes ([IsSigmaCompact] to
    [issigmacompact_iff_not_or_issearchable]); contributors
    thchatzidiamantis and Dan Christensen. Coq-HoTT's [IsCompact] and
    [IsCompact'] are [IsCounterCompact] and [IsWitnessCompact] here,
    since [Topology/Compact] has [IsCompact].

    Contents:
    1. Σ-compact and Π-compact types
    2. Equivalent forms
    3. Searchable types

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Misc.CompactTypes (IsSigmaCompact to
    issigmacompact_iff_not_or_issearchable); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 434 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.

(** * 1. Σ-compact and Π-compact types *)

(** Every decidable family over [A] has a decidable Σ-type. *)
Definition IsSigmaCompact (A : Type) : Type
  := forall P : A -> Type, (forall a, Decidable (P a)) -> Decidable (sig P).

(** It is enough to ask it of families of propositions. *)
Definition IsSigmaCompactProps (A : Type) : Type
  := forall P : A -> HProp, (forall a, Decidable (P a)) -> Decidable (sig P).

Definition issigmacompactprops_issigmacompact {A : Type} (h : IsSigmaCompact A)
  : IsSigmaCompactProps A
  := fun P => h P.

Definition issigmacompact_issigmacompactprops {A : Type} (h : IsSigmaCompactProps A)
  : IsSigmaCompact A.
Proof.
  intros P dP.
  refine (decidable_iff _ (h (fun a => merely (P a)) _)).
  apply iff_functor_sigma; intro a.
  exact merely_inhabited_iff_inhabited_stable.
Defined. (* data: a decision procedure or a witness, computed with *)

(** Every decidable family over [A] has a decidable Π-type. *)
Definition IsPiCompact (A : Type) : Type
  := forall P : A -> Type, (forall a, Decidable (P a)) -> Decidable (forall a, P a).

Definition ispicompact_issigmacompact {A : Type} (c : IsSigmaCompact A)
  : IsPiCompact A.
Proof.
  intros P dP.
  destruct (c (fun a => ~ P a) _) as [l | r].
  - right; exact (fun f => l.2 (f l.1)).
  - left; intro a.
    apply (stable_decidable (P a)).
    exact (fun u => r (a; u)).
Defined. (* data: a decision procedure or a witness, computed with *)

(** A retract of a compact type is compact. *)
Definition issigmacompact_retract {A R : Type} {f : A -> R} {g : R -> A}
  (s : f o g == idmap) (c : IsSigmaCompact A)
  : IsSigmaCompact R.
Proof.
  intros P dP; destruct (c (P o f) _) as [u | v].
  - left; exact (f u.1; u.2).
  - right; intros [r pr].
    apply v.
    exists (g r).
    exact ((s r)^ # pr).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition issigmacompact_equiv {A B : Type} (f : A -> B) `{!IsEquiv f}
  (c : IsSigmaCompact B)
  : IsSigmaCompact A
  := issigmacompact_retract (eissect f) c.

(** A compact type is decidable. *)
Definition decidable_issigmacompact {A : Type} (c : IsSigmaCompact A)
  : Decidable A.
Proof.
  destruct (c (fun _ => Unit) _) as [c1 | c2].
  - exact (inl c1.1).
  - right; intro a.
    exact (c2 (a; tt)).
Defined. (* data: a decision procedure or a witness, computed with *)

(** * 2. Equivalent forms *)

(** Every decidable family over [A] fails somewhere or holds everywhere. *)
Definition IsCounterCompact (A : Type) : Type
  := forall P : A -> Type, (forall a, Decidable (P a)) ->
       {a : A & ~ P a} + (forall a, P a).

Definition IsCounterCompactProps (A : Type) : Type
  := forall P : A -> HProp, (forall a, Decidable (P a)) ->
       {a : A & ~ P a} + (forall a, P a).

Definition iscountercompact_iscountercompactprops {A : Type}
  (c : IsCounterCompactProps A)
  : IsCounterCompact A.
Proof.
  intros P dP.
  destruct (c (fun a => merely (P a)) _) as [l | r].
  - exact (inl (l.1; fun p => l.2 (tr p))).
  - right; intro a.
    apply merely_inhabited_iff_inhabited_stable, r.
Defined. (* data: a decision procedure or a witness, computed with *)

(** Every decidable family over [A] holds somewhere or fails everywhere;
    [search_fin] has this form. *)
Definition IsWitnessCompact (A : Type) : Type
  := forall P : A -> Type, (forall a, Decidable (P a)) ->
       {a : A & P a} + (forall a, ~ P a).

Definition iff_iscountercompact_iswitnesscompact (A : Type)
  : IsCounterCompact A <-> IsWitnessCompact A.
Proof.
  split; intros c P dP.
  - destruct (c (fun a => ~ P a) _) as [[a n] | r].
    + left; exact (a; stable_decidable _ n).
    + right; exact r.
  - destruct (c (fun a => ~ P a) _) as [l | r].
    + left; exact l.
    + right; intro a; exact (stable_decidable _ (r a)).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition iff_iswitnesscompact_issigmacompact (A : Type)
  : IsWitnessCompact A <-> IsSigmaCompact A.
Proof.
  split; intros c P dP; destruct (c P dP) as [l | r].
  - exact (inl l).
  - right; intros [a p]; exact (r a p).
  - exact (inl l).
  - right; intros a p; exact (r (a; p)).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition iff_iscountercompact_issigmacompact (A : Type)
  : IsCounterCompact A <-> IsSigmaCompact A
  := iff_compose (iff_iscountercompact_iswitnesscompact A)
       (iff_iswitnesscompact_issigmacompact A).

(** * 3. Searchable types *)

(** Every decidable family over [A] has a universal witness. *)
Definition IsSearchable (A : Type) : Type
  := forall P : A -> Type, (forall a, Decidable (P a)) ->
       {x : A & P x -> forall a, P a}.

Definition IsSearchableProps (A : Type) : Type
  := forall P : A -> HProp, (forall a, Decidable (P a)) ->
       {x : A & P x -> forall a, P a}.

Definition issearchable_issearchableprops {A : Type} (s : IsSearchableProps A)
  : IsSearchable A.
Proof.
  intros P dP.
  destruct (s (fun a => merely (P a)) _) as [x hx].
  exists x.
  intros h a.
  apply merely_inhabited_iff_inhabited_stable, hx, tr, h.
Defined. (* data: a decision procedure or a witness, computed with *)

Definition issearchable_issigmacompact_inhabited {A : Type}
  (c : IsSigmaCompact A) (a : A)
  : IsSearchable A.
Proof.
  intros P dP.
  destruct (c (fun x => ~ P x) _) as [l | r].
  - exists l.1.
    intro h; contradiction (l.2 h).
  - exists a; intros _ x.
    apply (stable_decidable (P x)).
    exact (fun u => r (x; u)).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition issigmacompact_issearchable {A : Type} (s : IsSearchable A)
  : IsSigmaCompact A.
Proof.
  intros P dP.
  destruct (s (fun x => ~ P x) _) as [w hw].
  destruct (dP w) as [x | y].
  - exact (inl (w; x)).
  - exact (inr (fun u => hw y u.1 u.2)).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition inhabited_issearchable {A : Type} (s : IsSearchable A) : A
  := (s (fun _ => Unit) _).1.

(** Searchable is compact and inhabited. *)
Definition issearchable_iff (A : Type)
  : IsSearchable A <-> A * IsSigmaCompact A
  := (fun s => (inhabited_issearchable s, issigmacompact_issearchable s),
      fun c => issearchable_issigmacompact_inhabited (snd c) (fst c)).

(** Since a compact type is decidable, it is empty or searchable. *)
Definition issigmacompact_iff_not_or_issearchable (A : Type)
  : IsSigmaCompact A <-> (~ A) + IsSearchable A.
Proof.
  split.
  - intro c.
    destruct (decidable_issigmacompact c) as [a | n].
    + exact (inr (issearchable_issigmacompact_inhabited c a)).
    + exact (inl n).
  - intros [n | s].
    + exact (fun P dP => inr (n o pr1)).
    + exact (issigmacompact_issearchable s).
Defined. (* data: a decision procedure or a witness, computed with *)
