(** The images of the initial segments of an ordinal. For an
    ordinal [B] with an injection [f] into a set [A], the image of the
    initial segment below [b] is a subset of [A]; these subsets, a
    subset of [A -> HProp] ordered by proper inclusion, are order
    isomorphic to [B]. Under excluded middle, by trichotomy: a proper
    inclusion of the images of [b1] and [b2] excludes [b1 = b2] and
    [b2 < b1]. The Hartogs number ([Hartogs]) uses it to recover an
    ordinal from the subsets of [A -> HProp] order isomorphic to it.

    Re-proved from the proof of [hartogs_number'_injection] in Coq-HoTT
    Sets.Hartogs, with [proper_subtype_inclusion] and
    [subtype_as_type']; Dominik Kirst. Coq-HoTT builds the isomorphism
    inside that proof; here it is the definitions [seg_image],
    [seg_subsets] and [orderiso_seg_subsets], and the proof that a
    subset is the image of at most one segment is the instance
    [ishprop_seg_subset]. [proper_subtype_inclusion] is
    [proper_subset], over Hierarchy/Subsets' inclusion [subset], and
    [subtype_as_type'] is Subsets' [subset_carrier].

    Contents:
    1. Proper inclusion of subsets
    2. The images of the initial segments

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Hartogs (proper_subtype_inclusion,
    subtype_as_type', the isomorphism inside hartogs_number'_injection);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 273 upstream lines;
    reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets.
From Quince.OrderTheory Require Import Ordinal OrdinalTrichotomy.
Local Open Scope hierarchy_scope.

Section SubsetImages.
  Universe uA.
  Context `{Univalence} `{ExcludedMiddle} (A : HSet@{uA}).

  (** * 1. Proper inclusion of subsets *)

  (** [U] is properly contained in [V]. *)
  Definition proper_subset (U V : A -> HProp) : Type
    := (subset U V * merely {a : A & V a * ~ U a})%type.

  (** The empty subset is properly contained in the full one when [A]
      has an element. *)
  Example proper_subset_empty_full (a : A)
    : proper_subset (fun _ => False_hp) (fun _ => Unit_hp)
    := (fun _ => Empty_rec, tr (a; (tt, idmap))).

  Global Instance lt_subset_carrier (X : (A -> HProp) -> HProp)
    : Lt (subset_carrier X)
    := fun U V => proper_subset U.1 V.1.

  (** * 2. The images of the initial segments *)

  (** The subsets of [A] that are images of the initial segments of an
      ordinal [B] injecting into [A], ordered by proper inclusion, are
      order isomorphic to [B]. *)
  Section SegmentImages.
    Context (B : Ordinal@{uA uA}) (f : B -> A) `{!IsInjective f}.

    (** The image of the initial segment below [b]. *)
    Definition seg_image (b : B) (a : A) : Type
      := {b' : B & ((b' < b) * (a = f b'))%type}.

    Global Instance ishprop_seg_image (b : B) (a : A) : IsHProp (seg_image b a).
    Proof.
      apply hprop_allpath. intros [b1 [r1 p]] [b2 [r2 q]].
      apply path_sigma_hprop; cbn. apply (injective f). exact (p^ @ q).
    Qed.

    (** A subset is the image of at most one initial segment. *)
    Global Instance ishprop_seg_subset (U : A -> HProp)
      : IsHProp {b : B & forall a, U a <-> seg_image b a}.
    Proof.
      apply hprop_allpath. intros [b1 h1] [b2 h2].
      apply path_sigma_hprop; cbn. apply extensional. intros b'.
      split; intros r.
      - destruct (fst (h2 (f b')) (snd (h1 (f b')) (b'; (r, idpath)))) as [b'' [r'' p]].
        destruct (injective f _ _ p)^. exact r''.
      - destruct (fst (h1 (f b')) (snd (h2 (f b')) (b'; (r, idpath)))) as [b'' [r'' p]].
        destruct (injective f _ _ p)^. exact r''.
    Qed.

    Definition seg_subsets : (A -> HProp) -> HProp
      := fun U => Build_HProp {b : B & forall a, U a <-> seg_image b a}.

    Definition equiv_seg_subsets : subset_carrier seg_subsets <~> B.
    Proof.
      srapply equiv_adjointify.
      - intros [U [b _]]. exact b.
      - intros b. exists (fun a => Build_HProp (seg_image b a)).
        exists b. intros a. split; exact idmap.
      - intros b. reflexivity.
      - intros [U [b h]]. apply path_sigma_hprop. cbn.
        apply path_forall; intros a. apply path_iff_hprop; apply (h a).
    Defined. (* data: the order isomorphism below is built on it *)

    (** The image of the segment at [b] is computed by [equiv_seg_subsets]. *)
    Example equiv_seg_subsets_inv (b : B)
      : (equiv_seg_subsets^-1 b).2.1 = b
      := idpath.

    Lemma lt_equiv_seg_subsets (x y : subset_carrier seg_subsets)
      : x < y -> equiv_seg_subsets x < equiv_seg_subsets y.
    Proof.
      destruct x as [U1 [b1 h1]], y as [U2 [b2 h2]]. cbn. intros [incl ex].
      refine (Trunc_rec _ (trichotomy_ordinal b1 b2)). intros [r | [p | r]].
      - exact r.
      - destruct p. refine (Empty_rec (Trunc_rec _ ex)). intros [a [U2a nU1a]].
        exact (nU1a (snd (h1 a) (fst (h2 a) U2a))).
      - refine (Empty_rec (Trunc_rec _ ex)). intros [a [U2a nU1a]].
        apply nU1a, (snd (h1 a)).
        destruct (fst (h2 a) U2a) as [b' [r' p]].
        exact (b'; (transitivity r' r, p)).
    Qed.

    Lemma lt_equiv_seg_subsets_inv (x y : subset_carrier seg_subsets)
      : equiv_seg_subsets x < equiv_seg_subsets y -> x < y.
    Proof.
      destruct x as [U1 [b1 h1]], y as [U2 [b2 h2]]. cbn. intros r. split.
      - intros a U1a. apply (snd (h2 a)).
        destruct (fst (h1 a) U1a) as [b' [r' p]].
        exact (b'; (transitivity r' r, p)).
      - apply tr. exists (f b1). split.
        + apply (snd (h2 (f b1))). exact (b1; (r, idpath)).
        + intros U1a. destruct (fst (h1 (f b1)) U1a) as [b' [r' p]].
          destruct (injective f _ _ p)^. exact (irreflexivity (R := lt) b' r').
    Qed.

    Definition orderiso_seg_subsets : OrderIso (subset_carrier seg_subsets) B
      := (equiv_seg_subsets; fun x y => (lt_equiv_seg_subsets x y,
                                          lt_equiv_seg_subsets_inv x y)).
  End SegmentImages.
End SubsetImages.
