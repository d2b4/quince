(** The abelian group [Ext B A] of extensions. [Ext B A] is the set
    truncation of the type [AbSES B A] of short exact sequences
    [A -> E -> B]; the Baer sum makes it an abelian group, with the
    class of the split sequence as zero and the pullback along negation
    as inverse. The class of [E] is zero exactly when [E] merely
    splits. Pushing out along [A -> A'] and pulling back along
    [B' -> B] are homomorphisms of [Ext], functorial and commuting with
    each other, and pushing a fixed sequence out along a varying map is
    a homomorphism from [Hom(A, G)]. [Ext P A] is trivial for every [A]
    exactly when [P] is projective.

    Re-proved from Coq-HoTT Algebra.AbSES.Ext ([Ext], [grp_ext],
    [ab_ext], [iff_ab_ext_trivial_split], [abses_pushout_ext],
    [abext_trivial_projective], [contr_abext_projective],
    [abext_projective_trivial]). Differences: [Ext B A] is the group's
    carrier [abext], not a pointed type; the group is one [AbGroup],
    where Coq-HoTT builds a [Group] first; the four functor instances
    and two bifunctor instances on [AbGroup^op] ([is0functor_abext01]
    to [is1bifunctor_abext], [is0bifunctor_ext] to [is1bifunctor_ext'])
    are stated instead as the homomorphisms [ab_ext_pushout] and
    [ab_ext_pullback] with their identity, composition and interchange
    laws, for want of a wild category of abelian groups, as in
    [AbSESPullbackFiber]; [Ext'], the unpointed copy, is left out.

    Contents:
    1. The group of extensions
    2. Trivial extensions
    3. Pushouts and pullbacks
    4. Projective groups

    Layer: Algebra.
    Dependencies: GroupHom, AbHom, AbProjective, AbSES, AbSESSplit,
    AbSESKernel, AbSESPullback, AbSESPullbackLaws, AbSESPushout,
    AbSESPushoutLaws, AbSESBaerSum, AbSESBaerAssoc; Hierarchy
    Operations, Notations, Monoid, Group, AlgebraStructures; HoTT
    Basics, Types, Truncations.Core, Truncations.SeparatedTrunc.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.SeparatedTrunc.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom AbHom AbProjective AbSES AbSESSplit AbSESKernel
  AbSESPullback AbSESPullbackLaws AbSESPushout AbSESPushoutLaws AbSESBaerSum AbSESBaerAssoc.

Local Existing Instance isgrouphom_abgroup_neg.

(** * 1. The group of extensions *)

Section Ext.

  Context `{Univalence} (B A : AbGroup).

  (** Sequences up to paths. *)
  Definition abext : Type := Tr 0 (AbSES B A).

  Definition abext_op : abext -> abext -> abext
    := fun x y => Trunc_rec (fun E => Trunc_rec (fun F => tr (abses_baer_sum E F)) y) x.

  Definition abext_zero : abext := tr (abses_split B A).

  Definition abext_neg : abext -> abext := Trunc_functor 0 (abses_pullback (abgroup_inv B)).

  Global Instance isabgroup_abext : IsAbGroup abext_op abext_zero abext_neg.
  Proof.
    snrefine (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
               (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _).
    - exact _.
    - intros x y z; strip_truncations.
      exact (ap tr (baer_sum_associative x y z)^).
    - intro x; strip_truncations. exact (ap tr (baer_sum_unit_l x)).
    - intro x; strip_truncations. exact (ap tr (baer_sum_unit_r x)).
    - intro x; strip_truncations. exact (ap tr (baer_sum_inverse_r x)).
    - intro x; strip_truncations. exact (ap tr (baer_sum_inverse_l x)).
    - intros x y; strip_truncations. exact (ap tr (baer_sum_commutative x y)).
  Qed.

  Definition ab_ext : AbGroup := Build_AbGroup abext abext_op abext_zero abext_neg isabgroup_abext.

End Ext.

Arguments abext_op {_ B A} _ _.
Arguments abext_neg {B A}.

Example abext_op_tr `{Univalence} {B A : AbGroup} (E F : AbSES B A)
  : abext_op (tr E) (tr F) = tr (abses_baer_sum E F)
  := idpath.

Example abext_neg_tr `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : abext_neg (tr E) = tr (abses_pullback (abgroup_inv B) E)
  := idpath.

(** * 2. Trivial extensions *)

(** The class of [E] is zero exactly when [E] merely has a homomorphic
    section. *)
Proposition iff_ab_ext_trivial_split `{Univalence} {B A : AbGroup} (E : AbSES B A)
  : merely {s : B -> E & IsGroupHom (abgroup_op B) (abgroup_op E) s
             * (forall b, abses_projection E (s b) = b)}
    <~> (tr E = abext_zero B A).
Proof.
  refine (equiv_path_Tr _ _ oE _).
  srapply equiv_iff_hprop; apply Trunc_functor; apply iff_abses_trivial_split.
Defined. (* data: an equivalence, read by abext_trivial_projective *)

(** * 3. Pushouts and pullbacks *)

Section Functor.

  Context `{Univalence}.

  Definition ab_ext_pushout {A A' B : AbGroup} (f : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
    : abext B A -> abext B A'
    := Trunc_functor 0 (abses_pushout f).

  Global Instance isgrouphom_ab_ext_pushout {A A' B : AbGroup} (f : A -> A')
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
    : IsGroupHom (abext_op (B := B)) abext_op (ab_ext_pushout f).
  Proof.
    constructor; intros x y; strip_truncations.
    exact (ap tr (baer_sum_pushout f x y)).
  Qed.

  Definition ab_ext_pullback {A B B' : AbGroup} (g : B' -> B)
    `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
    : abext B A -> abext B' A
    := Trunc_functor 0 (abses_pullback g).

  Global Instance isgrouphom_ab_ext_pullback {A B B' : AbGroup} (g : B' -> B)
    `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
    : IsGroupHom (abext_op (A := A)) abext_op (ab_ext_pullback g).
  Proof.
    constructor; intros x y; strip_truncations.
    exact (ap tr (baer_sum_pullback g x y)).
  Qed.

  Definition ab_ext_pushout_id {A B : AbGroup} : ab_ext_pushout (B := B) (idmap : A -> A) == idmap.
  Proof. intro x; strip_truncations. exact (ap tr (abses_pushout_id x)). Qed.

  Definition ab_ext_pushout_compose {A0 A1 A2 B : AbGroup} (f : A0 -> A1) (g : A1 -> A2)
    `{!IsGroupHom (abgroup_op A0) (abgroup_op A1) f}
    `{!IsGroupHom (abgroup_op A1) (abgroup_op A2) g}
    : ab_ext_pushout (B := B) (g o f) == ab_ext_pushout g o ab_ext_pushout f.
  Proof. intro x; strip_truncations. exact (ap tr (abses_pushout_compose f g x)). Qed.

  Definition ab_ext_pullback_id {A B : AbGroup}
    : ab_ext_pullback (A := A) (idmap : B -> B) == idmap.
  Proof. intro x; strip_truncations. exact (ap tr (abses_pullback_id x)). Qed.

  Definition ab_ext_pullback_compose {A B0 B1 B2 : AbGroup} (f : B0 -> B1) (g : B1 -> B2)
    `{!IsGroupHom (abgroup_op B0) (abgroup_op B1) f}
    `{!IsGroupHom (abgroup_op B1) (abgroup_op B2) g}
    : ab_ext_pullback (A := A) f o ab_ext_pullback g == ab_ext_pullback (g o f).
  Proof. intro x; strip_truncations. exact (ap tr (abses_pullback_compose f g x)). Qed.

  (** Pushing out and pulling back commute on classes. *)
  Definition ab_ext_pushout_pullback {A A' B B' : AbGroup} (f : A -> A') (g : B' -> B)
    `{!IsGroupHom (abgroup_op A) (abgroup_op A') f}
    `{!IsGroupHom (abgroup_op B') (abgroup_op B) g}
    : ab_ext_pushout f o ab_ext_pullback g == ab_ext_pullback g o ab_ext_pushout f.
  Proof. intro x; strip_truncations. exact (ap tr (abses_pushout_pullback_reorder x f g)). Qed.

  (** Pushing a fixed [E] out along [g : A -> G] is a homomorphism of
      [g]. *)
  Definition abses_pushout_ext {B A G : AbGroup} (E : AbSES B A)
    : hom_carrier (opA := abgroup_op A) (opB := abgroup_op G) -> abext B G
    := fun g => tr (abses_pushout g.1 (IsGroupHom0 := g.2) E).

  Global Instance isgrouphom_abses_pushout_ext {B A G : AbGroup} (E : AbSES B A)
    : IsGroupHom (abgroup_op (ab_hom (opA := abgroup_op A) (opB := abgroup_op G)
                   (eB := abgroup_unit G) (invB := abgroup_inv G)))
        abext_op (abses_pushout_ext E).
  Proof.
    constructor; intros g h.
    exact (ap tr (baer_sum_distributive_pushouts (IsGroupHom0 := g.2) (IsGroupHom1 := h.2)
                    E g.1 h.1)).
  Qed.

End Functor.

Example ab_ext_pushout_tr `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (E : AbSES B A)
  : ab_ext_pushout f (tr E) = tr (abses_pushout f E)
  := idpath.

Example ab_ext_pullback_tr `{Univalence} {A B B' : AbGroup} (g : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) g} (E : AbSES B A)
  : ab_ext_pullback g (tr E) = tr (abses_pullback g E)
  := idpath.

(** * 4. Projective groups *)

Section Projective.

  Context `{Univalence} (P : AbGroup).

  (** An extension ending in a projective group is trivial. *)
  Proposition abext_trivial_projective `{!IsAbProjective (abgroup_op P)}
    : forall A (E : AbSES P A), tr E = abext_zero P A.
  Proof.
    intros A E.
    apply iff_ab_ext_trivial_split.
    pose proof (fst iff_isabprojective_surjections_split _ E (abgroup_op E) (abgroup_unit E)
                  (abgroup_inv E) _ (abses_projection E) _ _) as s.
    strip_truncations; destruct s as [s h].
    exact (tr (s.1; (s.2, h))).
  Defined. (* data: a path of classes, read by contr_abext_projective *)

  Global Instance contr_abext_projective `{!IsAbProjective (abgroup_op P)} {A : AbGroup}
    : Contr (abext P A).
  Proof.
    apply (Build_Contr _ (abext_zero P A)); intro x.
    strip_truncations.
    exact (abext_trivial_projective A x)^.
  Defined. (* data: the centre is the split sequence, computed with *)

  (** Conversely, if every extension ending in [P] is trivial, [P] is
      projective. *)
  Proposition abext_projective_trivial
    (ext_triv : forall A (E : AbSES P A), tr E = abext_zero P A)
    : IsAbProjective (abgroup_op P).
  Proof.
    apply (snd iff_isabprojective_surjections_split).
    intros X opX eX invX isab p hp sp.
    pose (Xg := Build_AbGroup X opX eX invX isab).
    pose proof ((iff_ab_ext_trivial_split (abses_from_surjection (E := Xg) p))^-1
                  (ext_triv _ _)) as s.
    strip_truncations; destruct s as [s [hs h]].
    exact (tr ((s; hs); h)).
  Qed.

End Projective.
