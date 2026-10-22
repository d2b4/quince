(** The Hartogs number of a set [A]: an ordinal in the universe of [A]
    that does not inject into [A] but injects into its threefold power
    set. The ordinals that inject into [A] form an ordinal [hartogs']
    one universe up, under the order of ordinals. Sending such an
    ordinal [B] to the subsets of [power_type A] order isomorphic to it
    injects [hartogs'] into the threefold power set, since the images
    of the initial segments of [B] are one of them ([SegmentImages]).
    Propositional resizing brings that power set, and so a copy of
    [hartogs'], into the universe of [A] ([PowerResizing]). If that
    copy injected into [A] it would be an element of [hartogs']
    isomorphic to its own initial segment.

    Re-proved from Coq-HoTT Sets.Hartogs ([hartogs_number'],
    [hartogs_number'_injection], [uni_fix], [injective_uni_fix],
    [hartogs_number_carrier], [hartogs_equiv], [hartogs_number],
    [hartogs_number_injection], [hartogs_number_no_injection]); Dominik
    Kirst. The map of [hartogs_number'_injection] is the definition
    [hartogs_map]; its [Isomorphism] is [OrderIso], and the injectivity
    of [hartogs_map] needs no ordinal structure on the subsets of
    [power_type A], only the order isomorphism. The equivalence
    [hartogs_equiv] is built from its inverse, which unique existence
    gives, in place of Coq-HoTT's surjective embedding.

    Contents:
    1. The ordinal of ordinals that inject into [A]
    2. Its injection into the threefold power set
    3. The Hartogs number

    Layer: OrderTheory.
    Dependencies: PowerResizing, SegmentImages, Ordinal, Simulation,
    InitialSegment, OrdinalOfOrdinals, PowerSets, Hierarchy
    Operations, Notations, Orders; HoTT Basics, Types,
    Universes.TruncType, Universes.Smallness, Truncations.Core,
    ExcludedMiddle, Spaces.Card.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Universes.Smallness
  Truncations.Core ExcludedMiddle Spaces.Card.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import Ordinal Simulation InitialSegment
  OrdinalOfOrdinals PowerSets PowerResizing SegmentImages.
Local Open Scope hierarchy_scope.

Section Hartogs.
  Universe uA.
  Context `{Univalence} `{PropResizing} `{ExcludedMiddle} (A : HSet@{uA}).

  (** * 1. The ordinal of ordinals that inject into [A] *)

  Definition hartogs_carrier' : Type := {B : Ordinal@{uA uA} & InjectsInto B A}.

  Local Instance lt_hartogs' : Lt hartogs_carrier' := fun B C => B.1 < C.1.

  Local Instance isordinal_hartogs' : IsOrdinal hartogs_carrier'.
  Proof.
    srapply (@isordinal_simulation hartogs_carrier' Ordinal _ _ _ _ _ pr1).
    1: exact lt_Ordinal. 1: exact _.
    - intros B C e. exact (path_sigma_hprop B C e).
    - constructor.
      + intros B C r. exact r.
      + intros [B hB] C r. apply tr.
        exists (C; InjectsInto_trans C B A (injects_lt_ordinal C B r) hB).
        exact (r, idpath).
  Defined. (* data: an instance whose fields are computed with *)

  (** The ordinals that inject into [A], one universe above [A]. *)
  Definition hartogs' : Ordinal := Build_Ordinal hartogs_carrier' _ _.

  (** The empty ordinal injects into [A]. *)
  Example hartogs'_empty : hartogs'
    := (ordinal_empty; tr (Empty_rec; fun x => Empty_rec x)).

  (** * 2. Its injection into the threefold power set *)

  (** An ordinal goes to the sets of subsets of [A] isomorphic to it. *)
  Definition hartogs_map (B : hartogs_carrier')
    : power_type (power_type (power_type A))
    := fun X => Build_HProp (merely (OrderIso (subset_type X) B.1)).

  Example hartogs_map_unfold (B : hartogs_carrier') (X : power_type (power_type A))
    : hartogs_map B X = Build_HProp (merely (OrderIso (subset_type X) B.1))
    := idpath.

  (** If [B] injects into [A], the subsets of [A] isomorphic to [B]
      include the images of its segments, which are isomorphic to [B];
      two ordinals with the same such subsets are isomorphic. *)
  Lemma isinjective_hartogs_map : IsInjective hartogs_map.
  Proof.
    intros [B hB] [C hC] e. apply path_sigma_hprop; cbn.
    refine (Trunc_rec _ hB). intros [f hf].
    pose (iso := orderiso_seg_subsets A B f).
    refine (Trunc_rec _ (transport (fun P : HProp => trunctype_type P)
                           (ap10 e (seg_subsets A B f)) (tr iso))).
    intros iso'.
    exact ((equiv_path_ordinal B C)^-1 (orderiso_compose iso' (orderiso_inverse iso))).
  Qed.
  (** * 3. The Hartogs number *)

  Definition power3_small : Type@{uA} := power_type (power_type (power_type A)).

  (** Resizing all three levels brings the threefold power set into the
      universe of [A]. *)
  Definition uni_fix : power_type (power_type (power_type A)) -> power3_small
    := power_morph (power_morph power_inj).

  Example uni_fix_unfold (X : power_type (power_type (power_type A)))
    (q : power_type (power_type A))
    : uni_fix X q
      = Build_HProp (smalltype (forall p, power_morph power_inj p = q -> X p))
    := idpath.

  Lemma isinjective_uni_fix : IsInjective uni_fix.
  Proof.
    apply injective_power_morph. apply injective_power_morph.
    apply injective_power_inj.
  Qed.

  Definition hartogs_carrier : Type@{uA}
    := {X : power3_small & smalltype (merely {a : hartogs_carrier'
                                         & uni_fix (hartogs_map a) = X})}.

  Lemma hartogs_equiv : hartogs_carrier <~> hartogs_carrier'.
  Proof.
    assert (hinj : forall a b, uni_fix (hartogs_map a) = uni_fix (hartogs_map b) -> a = b).
    { intros a b e. exact (isinjective_hartogs_map _ _ (isinjective_uni_fix _ _ e)). }
    assert (hfib : forall X, IsHProp {a : hartogs_carrier' & uni_fix (hartogs_map a) = X}).
    { intros X. apply hprop_allpath. intros [a p] [b q].
      apply path_sigma_hprop; cbn. exact (hinj a b (p @ q^)). }
    (* The preimage is unique, so it exists without truncation. *)
    pose (pick (Y : hartogs_carrier) := Trunc_rec idmap (equiv_smalltype _ Y.2)
                                        : {a : hartogs_carrier' & uni_fix (hartogs_map a) = Y.1}).
    srapply equiv_adjointify.
    - exact (fun Y => (pick Y).1).
    - intros a. exact (uni_fix (hartogs_map a); (equiv_smalltype _)^-1 (tr (a; idpath))).
    - intros a. apply hinj. exact (pick _).2.
    - intros Y. apply path_sigma_hprop. exact (pick Y).2.
  Qed.

  (** The Hartogs number of [A], in the universe of [A]. *)
  Definition hartogs_number : Ordinal@{uA uA}
    := resize_ordinal hartogs' hartogs_carrier hartogs_equiv.

  Example hartogs_number_carrier
    : ordinal_carrier hartogs_number = hartogs_carrier
    := idpath.

  Theorem hartogs_number_injection : Injection hartogs_number power3_small.
  Proof.
    exists pr1. intros X Y e. exact (path_sigma_hprop X Y e).
  Qed.

  (** An injection into [A] would make the Hartogs number an element
      of [hartogs'] whose initial segment is [hartogs'] itself. *)
  Theorem hartogs_number_no_injection : ~ Injection hartogs_number A.
  Proof.
    intros hf.
    pose (HN := (hartogs_number; tr hf) : hartogs').
    apply (ordinal_initial hartogs' HN).
    refine (orderiso_compose _ (orderiso_compose
              (orderiso_initial_segment_self hartogs_number)
              (orderiso_inverse (orderiso_resize_ordinal _ _ _)))).
    srapply exist.
    - srapply equiv_adjointify.
      + intros [C r]. exact ((C; InjectsInto_trans C hartogs_number A
                                 (injects_lt_ordinal C hartogs_number r) (tr hf)); r).
      + intros [[C hC] r]. exact (C; r).
      + intros [[C hC] r]. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity.
      + intros [C r]. reflexivity.
    - intros x y. split; exact idmap.
  Qed.
End Hartogs.
