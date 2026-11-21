(** Coequalizers as pushouts. The coequalizer of [f g : A -> B] is the
    pushout of the span [A <- A + A -> B] whose left leg is the
    codiagonal [A + A -> A] and whose right leg sends [inl a] to [f a]
    and [inr a] to [g a]: the pushout is [B] with a copy of [A], each
    [a] joined to [f a] and to [g a], so that [f a] and [g a] are
    joined through [a]. The kernel's [Coeq] is equivalent to it
    ([equiv_coeq_pushout]), with [coeq b] going to [pushr b] and the
    glue [cglue a] to the composite of the two glues at [a].

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.coequalizers ([standard-coequalizer],
    built there as this pushout); Fredrik Bakke, Egbert Rijke,
    Vojtěch Štěpančík and the agda-unimath contributors. Here the
    coequalizer is the kernel's [Coeq], with its universal property, so
    the statement is the equivalence of the two types rather than a
    construction of a coequalizer from pushouts; the equivalence is
    built by maps both ways and their homotopies by [Coeq_ind] and
    [Pushout_ind].

    Contents:
    1. The span of a parallel pair
    2. The maps between the coequalizer and the pushout
    3. The equivalence

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.coequalizers
    (`standard-coequalizer`); commit 75518656f287c203b41cb7f71df46e02b987a084;
    111 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Colimits.Coeq Colimits.Pushout.

(** * 1. The span of a parallel pair *)

Definition codiagonal {A : Type} : A + A -> A := sum_ind (fun _ => A) idmap idmap.

Example codiagonal_inr {A : Type} (a : A) : codiagonal (inr a) = a := idpath.

Section CoeqPushout.
  Context {A B : Type} (f g : A -> B).

  (** The right leg, [f] on the left summand and [g] on the right. *)
  Definition coeq_span_map : A + A -> B := sum_ind (fun _ => B) f g.

  Local Notation P := (Pushout (@codiagonal A) coeq_span_map).

  Example coeq_span_map_inr (a : A) : coeq_span_map (inr a) = g a := idpath.

  (** * 2. The maps between the coequalizer and the pushout *)

  (** [f a] and [g a] are joined in the pushout through [pushl a]. *)
  Definition coeq_pushout_glue (a : A)
    : pushr (f a) = pushr (g a) :> P
    := (pglue' codiagonal coeq_span_map (inl a))^ @ pglue' codiagonal coeq_span_map (inr a).

  Definition coeq_to_pushout : Coeq f g -> P
    := Coeq_rec P pushr coeq_pushout_glue.

  Example coeq_to_pushout_coeq (b : B) : coeq_to_pushout (coeq b) = pushr b := idpath.

  (** [pushl a] goes to [coeq (f a)], the glue on the left to the
      identity and the glue on the right to [cglue a]. *)
  Definition pushout_to_coeq : P -> Coeq f g.
  Proof.
    srapply (Pushout_rec _ (fun a => coeq (f a)) coeq).
    intros [a | a].
    - exact idpath.
    - exact (cglue a).
  Defined. (* computes: [pushout_to_coeq_pushl] *)

  Example pushout_to_coeq_pushl (a : A) : pushout_to_coeq (pushl a) = coeq (f a) := idpath.

  (** * 3. The equivalence *)

  Definition pushout_to_coeq_to_pushout : pushout_to_coeq o coeq_to_pushout == idmap.
  Proof.
    srapply Coeq_ind.
    1: intro b; reflexivity.
    intro a. cbn beta.
    rewrite transport_paths_FlFr, concat_p1, ap_idmap, (ap_compose coeq_to_pushout pushout_to_coeq).
    unfold coeq_to_pushout. rewrite Coeq_rec_beta_cglue. unfold coeq_pushout_glue.
    rewrite ap_pp, ap_V, (Pushout_rec_beta_pglue _ _ _ _ (inl a)),
      (Pushout_rec_beta_pglue _ _ _ _ (inr a)).
    cbn. rewrite concat_1p. apply concat_Vp.
  Qed.

  (** [pushl a] goes back to [pushr (f a)], joined to it by the glue on the left. *)
  Definition coeq_to_pushout_to_coeq : coeq_to_pushout o pushout_to_coeq == idmap.
  Proof.
    srapply Pushout_ind.
    1: intro a; exact (pglue' codiagonal coeq_span_map (inl a))^.
    1: intro b; reflexivity.
    intros [a | a]; cbn beta;
      rewrite transport_paths_FlFr, ap_idmap, (ap_compose pushout_to_coeq coeq_to_pushout).
    - rewrite (Pushout_rec_beta_pglue _ _ _ _ (inl a)). cbn. rewrite concat_1p. apply concat_Vp.
    - rewrite (Pushout_rec_beta_pglue _ _ _ _ (inr a)). cbn.
      unfold coeq_to_pushout. rewrite Coeq_rec_beta_cglue. unfold coeq_pushout_glue.
      rewrite inv_pp, inv_V, concat_pp_V. apply concat_Vp.
  Qed.

  Definition equiv_coeq_pushout : Coeq f g <~> P
    := equiv_adjointify coeq_to_pushout pushout_to_coeq
         coeq_to_pushout_to_coeq pushout_to_coeq_to_pushout.

  Example equiv_coeq_pushout_coeq (b : B) : equiv_coeq_pushout (coeq b) = pushr b
    := idpath.

  (** The glue of the coequalizer goes to the two glues of the pushout. *)
  Definition equiv_coeq_pushout_cglue (a : A)
    : ap equiv_coeq_pushout (cglue a) = coeq_pushout_glue a
    := Coeq_rec_beta_cglue P pushr coeq_pushout_glue a.

End CoeqPushout.
