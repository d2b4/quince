(** Compact types and closure properties: [Empty], [Bool], the
    contractible types, the decidable propositions and [Fin n] are
    compact, and compact types are closed under Σ-types, sums, products
    and decidable subtypes. For a [Finite] type, which carries no chosen
    enumeration, the quantifiers over a decidable family of propositions
    are decidable.

    Re-proved from Coq-HoTT Misc.CompactTypes ([issigmacompact_contr] to
    [issigmacompact_detachable_subtype], without the results under
    Univalence, which are in [CompactImages], and the section
    [Uniform_Search]); contributors thchatzidiamantis and Dan
    Christensen. The products, [Fin n] through [FinSearch]'s
    [search_fin], and the [Finite] section are original.

    Contents:
    1. Compact types and closure properties
    2. Finite types

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Misc.CompactTypes (issigmacompact_contr
    to issigmacompact_decidable_hprop, issigmacompact_sigma to
    issigmacompact_detachable_subtype); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 434 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince Require Import Combinatorics.CompactTypes Combinatorics.FinSearch.

(** * 1. Compact types and closure properties *)

Definition issigmacompact_contr {A : Type} `{Contr A} : IsSigmaCompact A.
Proof.
  intros P dP.
  exact (decidable_equiv _ (equiv_contr_sigma P)^-1 _).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition issearchable_contr {A : Type} `{Contr A} : IsSearchable A.
Proof.
  intros P dP.
  exists (center A).
  intros p a.
  by induction (contr a).
Defined. (* data: a decision procedure or a witness, computed with *)

(** [Bool] is searchable: [P false] holding or failing picks the witness. *)
Definition issearchable_bool : IsSearchable Bool.
Proof.
  intros P dP.
  destruct (dP false) as [p | np]; [exists true | exists false].
  all: by intros p' [].
Defined. (* data: a decision procedure or a witness, computed with *)

Example issearchable_bool_witness
  : (issearchable_bool (fun b => b = true) _).1 = false
  := idpath.

Definition issigmacompact_bool : IsSigmaCompact Bool
  := issigmacompact_issearchable issearchable_bool.

Example issigmacompact_bool_true
  : match issigmacompact_bool (fun b => b = true) _ with
    | inl s => s.1 | inr _ => false end = true
  := idpath.

Definition issigmacompact_empty : IsSigmaCompact Empty
  := fun P dP => inr pr1.

Definition issigmacompact_decidable_hprop {A : Type} `{IsHProp A} (dA : Decidable A)
  : IsSigmaCompact A.
Proof.
  destruct dA as [a | n].
  - pose (contr_inhabited_hprop A a).
    exact issigmacompact_contr.
  - exact (issigmacompact_equiv n issigmacompact_empty).
Defined. (* data: a decision procedure or a witness, computed with *)

(** A Σ-type of compact types over a compact type is compact. *)
Definition issigmacompact_sigma {A : Type} {P : A -> Type}
  (cA : IsSigmaCompact A) (cP : forall a, IsSigmaCompact (P a))
  : IsSigmaCompact (sig P).
Proof.
  intros Q dQ.
  apply (decidable_equiv _ (equiv_sigma_assoc P Q)).
  apply cA; intro a.
  apply cP; intro p.
  exact (dQ (a; p)).
Defined. (* data: a decision procedure or a witness, computed with *)

Definition issigmacompact_prod {A B : Type}
  (cA : IsSigmaCompact A) (cB : IsSigmaCompact B)
  : IsSigmaCompact (A * B)
  := issigmacompact_equiv (equiv_sigma_prod0 A B)^-1
       (issigmacompact_sigma cA (fun _ => cB)).

Definition issigmacompact_sum {A B : Type}
  (cA : IsSigmaCompact A) (cB : IsSigmaCompact B)
  : IsSigmaCompact (A + B).
Proof.
  apply (issigmacompact_equiv (sig_of_sum A B)).
  apply (issigmacompact_sigma issigmacompact_bool).
  intros [|]; assumption.
Defined. (* data: a decision procedure or a witness, computed with *)

(** [Fin n] is compact; the search is [search_fin]'s. *)
Definition issigmacompact_fin (n : nat) : IsSigmaCompact (Fin n)
  := fst (iff_iswitnesscompact_issigmacompact (Fin n)) (@search_fin n).

Example issigmacompact_fin_three
  : match issigmacompact_fin 3 (fun i => fin_to_nat i = 2%nat) _ with
    | inl s => fin_to_nat s.1 | inr _ => 0%nat end = 2%nat
  := idpath.

(** A decidable subtype of a compact type is compact. *)
Definition issigmacompact_detachable_subtype {A : Type} {P : A -> HProp}
  (cA : IsSigmaCompact A) (dP : forall a, Decidable (P a))
  : IsSigmaCompact (sig P)
  := issigmacompact_sigma cA (fun a => issigmacompact_decidable_hprop (dP a)).

(** * 2. Finite types *)

(** A [Finite] type is only merely equivalent to some [Fin n], so it need
    not be compact: a compact type is decidable, which picks a point. For
    a family of propositions, the quantifiers are propositions and so
    are decided through the mere equivalence. *)

Definition decidable_forall_finite `{Funext} {X : Type} `{Finite X}
  (P : X -> Type) `{forall x, IsHProp (P x)} (dP : forall x, Decidable (P x))
  : Decidable (forall x, P x).
Proof.
  pose (fun x => finite_decidable_hprop (P x)).
  exact _.
Defined. (* data: a decision procedure or a witness, computed with *)

Definition decidable_merely_sigma_finite {X : Type} `{Finite X}
  (P : X -> Type) (dP : forall x, Decidable (P x))
  : Decidable (merely (sig P)).
Proof.
  pose (fun x => finite_decidable_hprop (merely (P x))).
  refine (decidable_iff _ (decidable_finite_hprop (merely {x : X & merely (P x)}))).
  split.
  - intro m; strip_truncations; destruct m as [x p].
    strip_truncations; exact (tr (x; p)).
  - apply Trunc_functor; intros [x p]; exact (x; tr p).
Defined. (* data: a decision procedure or a witness, computed with *)

Example decidable_forall_fin_two `{Funext}
  : decidable_forall_finite (X := Fin 2) (fun i => i = i) _ = inl (fun _ => idpath)
  := path_ishprop _ _.
