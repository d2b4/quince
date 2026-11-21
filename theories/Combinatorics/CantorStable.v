(** Cantor's theorem for double-negation-stable and for De Morgan
    subtypes. A proposition [P] is double-negation stable when
    [~ ~ P -> P], and De Morgan when [~ P] is decidable, [~ P + ~ ~ P].
    Both kinds are closed under negation, and negation has no fixed
    point among them, as among all propositions. So by Lawvere's fixed
    point theorem no map from a type [A] onto [A → DNStableProp], nor
    onto [A → DeMorganProp], is double-negation dense, and none is
    onto: the subtypes of [A] of either kind are not the image of [A].

    Adapted from agda-unimath (commit 75518656), module
    foundation.cantors-theorem, section "Alternative statements"
    ([map-theorem-double-negation-stable-Cantor],
    [theorem-double-negation-dense-double-negation-stable-Cantor],
    [theorem-double-negation-stable-Cantor],
    [map-theorem-de-morgan-Cantor],
    [theorem-double-negation-dense-de-morgan-Cantor],
    [theorem-de-morgan-Cantor]), with negation of each kind of
    proposition from foundation.double-negation-stable-propositions
    ([neg-Double-Negation-Stable-Prop]) and logic.de-morgan-propositions
    ([neg-De-Morgan-Prop]; agda-unimath's [is-de-morgan A] is
    [is-decidable (¬ A)]); Egbert Rijke, Fredrik Bakke and the
    agda-unimath contributors. A subtype of [A] is here a map from [A]
    to the propositions of the kind, and the proofs go through
    [Combinatorics/Cantor]'s [not_dense_fixed_point_free].

    Contents:
    1. Double-negation-stable propositions
    2. De Morgan propositions

    Layer: Combinatorics.

    Provenance: agda-unimath; module foundation.cantors-theorem (lines
    131–198), foundation.double-negation-stable-propositions,
    logic.de-morgan-propositions; commit
    75518656f287c203b41cb7f71df46e02b987a084; 223, 466, 354 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Universes.HProp Spaces.Nat.Core.
From Quince.Combinatorics Require Import Cantor.

Section CantorStable.
  Context `{Funext}.

  (** * 1. Double-negation-stable propositions *)

  Definition DNStableProp : Type := {P : HProp & Stable P}.

  (** The negation of a proposition is double-negation stable. *)
  Definition stable_not (P : Type) : Stable (~ P)
    := fun nnnp p => nnnp (fun np => np p).

  Example stable_not_example : stable_not Empty (fun k => k idmap) = idmap := idpath.

  Definition dnprop_not (P : DNStableProp) : DNStableProp
    := (hprop_not P.1; stable_not P.1).

  Example dnprop_not_example
    : ((dnprop_not (Build_HProp Unit; fun _ => tt)).1 : Type) = ~ Unit
    := idpath.

  Lemma dnprop_not_no_fixed_point (P : DNStableProp) : dnprop_not P <> P.
  Proof.
    intro e. exact (hprop_not_no_fixed_point P.1 (ap pr1 e)).
  Qed.

  (** The subtype [{x | x ∉ f x}]. *)
  Definition cantor_diagonal_dn {A : Type} (f : A -> A -> DNStableProp)
    : A -> DNStableProp
    := fun x => dnprop_not (f x x).

  Example cantor_diagonal_dn_example
    : ((cantor_diagonal_dn (fun _ _ : nat => (Build_HProp Unit; fun _ => tt)) O).1 : Type)
      = ~ Unit
    := idpath.

  Lemma cantor_diagonal_dn_not_in_image {A : Type} (f : A -> A -> DNStableProp) (x : A)
    : f x <> cantor_diagonal_dn f.
  Proof.
    intro e. exact (dnprop_not_no_fixed_point (f x x) (ap10 e x)^).
  Qed.

  Theorem cantor_dn_stable_not_dense {A : Type} (f : A -> A -> DNStableProp)
    : ~ IsNotNotDense f.
  Proof.
    exact (not_dense_fixed_point_free dnprop_not dnprop_not_no_fixed_point f).
  Qed.

  Theorem cantor_dn_stable {A : Type} (f : A -> A -> DNStableProp) : ~ IsSurjection f.
  Proof.
    exact (not_surjection_fixed_point_free dnprop_not dnprop_not_no_fixed_point f).
  Qed.

  (** * 2. De Morgan propositions *)

  Definition DeMorganProp : Type := {P : HProp & Decidable (~ P)}.

  (** The negation of a De Morgan proposition is De Morgan. *)
  Definition demorgan_not_dec (P : Type) : Decidable (~ P) -> Decidable (~ ~ P)
    := fun d => match d with
                | inl np => inr (fun nnp => nnp np)
                | inr nnp => inl nnp
                end.

  Example demorgan_not_dec_example
    : demorgan_not_dec Empty (inl idmap) = inr (fun nnp => nnp idmap) := idpath.

  Definition demorgan_not (P : DeMorganProp) : DeMorganProp
    := (hprop_not P.1; demorgan_not_dec P.1 P.2).

  Example demorgan_not_example
    : ((demorgan_not (Build_HProp Empty; inl idmap)).1 : Type) = ~ Empty
    := idpath.

  Lemma demorgan_not_no_fixed_point (P : DeMorganProp) : demorgan_not P <> P.
  Proof.
    intro e. exact (hprop_not_no_fixed_point P.1 (ap pr1 e)).
  Qed.

  (** The subtype [{x | x ∉ f x}]. *)
  Definition cantor_diagonal_demorgan {A : Type} (f : A -> A -> DeMorganProp)
    : A -> DeMorganProp
    := fun x => demorgan_not (f x x).

  Example cantor_diagonal_demorgan_example
    : ((cantor_diagonal_demorgan (fun _ _ : nat => (Build_HProp Empty; inl idmap)) O).1 : Type)
      = ~ Empty
    := idpath.

  Lemma cantor_diagonal_demorgan_not_in_image {A : Type} (f : A -> A -> DeMorganProp) (x : A)
    : f x <> cantor_diagonal_demorgan f.
  Proof.
    intro e. exact (demorgan_not_no_fixed_point (f x x) (ap10 e x)^).
  Qed.

  Theorem cantor_demorgan_not_dense {A : Type} (f : A -> A -> DeMorganProp)
    : ~ IsNotNotDense f.
  Proof.
    exact (not_dense_fixed_point_free demorgan_not demorgan_not_no_fixed_point f).
  Qed.

  Theorem cantor_demorgan {A : Type} (f : A -> A -> DeMorganProp) : ~ IsSurjection f.
  Proof.
    exact (not_surjection_fixed_point_free demorgan_not demorgan_not_no_fixed_point f).
  Qed.
End CantorStable.
