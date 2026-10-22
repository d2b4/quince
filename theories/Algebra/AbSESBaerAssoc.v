(** Associativity of the Baer sum, and its naturality. The trinary Baer
    sum of [E], [F] and [G] pushes [(E ⊕ F) ⊕ G] out along the sum
    [(A × A) × A -> A] and pulls it back along the triagonal
    [B -> (B × B) × B]; the Baer sum of [E + F] and [G] is the trinary
    sum, and the trinary sum is unchanged when [E] and [G] trade
    places, so with commutativity the Baer sum is associative. Pushing
    out along a map, and pulling back along one, sends a Baer sum to
    the Baer sum of the images.

    Re-proved from Coq-HoTT Algebra.AbSES.BaerSum
    ([abses_trinary_baer_sum] to [baer_sum_pullback]), without
    [ishspace_abses], since Coq-HoTT's [IsHSpace] is stated with the
    [SgOp] and [LeftIdentity] classes of Coq-HoTT's Classes, above the
    kernel line ([AbExt] has the group structure on classes instead),
    and without the bifunctor instances on [AbGroup^op]
    ([is0bifunctor_abses], [is1bifunctor_abses]), as in
    [AbSESBaerSum]. [ab_triagonal] and [ab_cotriagonal] are composites
    of [Biproduct]'s diagonal and codiagonal.

    Contents:
    1. The triagonal and the cotriagonal
    2. The trinary Baer sum
    3. Associativity
    4. Pushouts and pullbacks of a Baer sum

    Layer: Algebra.
    Dependencies: GroupHom, Biproduct, BiprodFunctor, AbSES,
    AbSESPath, AbSESMorphism, AbSESDirectSum, AbSESPullback,
    AbSESPullbackLaws, AbSESPullbackComplex, AbSESPushout,
    AbSESPushoutLaws, AbSESBaerSum; Hierarchy Operations, Notations,
    Monoid, Group, AlgebraStructures; HoTT Basics, Types.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group AlgebraStructures.
From Quince.Algebra Require Import GroupHom Biproduct BiprodFunctor AbSES AbSESPath AbSESMorphism
  AbSESDirectSum AbSESPullback AbSESPullbackLaws AbSESPullbackComplex AbSESPushout
  AbSESPushoutLaws AbSESBaerSum.

(** * 1. The triagonal and the cotriagonal *)

Section Triagonal.

  Context {A : AbGroup}.

  (** [a ↦ ((a, a), a)]. *)
  Definition ab_triagonal : A -> abgroup_biprod (abgroup_biprod A A) A
    := functor_prod ab_diagonal idmap o ab_diagonal.

  Global Instance isgrouphom_ab_triagonal
    : IsGroupHom (abgroup_op A) (abgroup_op (abgroup_biprod (abgroup_biprod A A) A)) ab_triagonal
    := ltac:(unfold ab_triagonal; exact _).

  (** [((a, b), c) ↦ (a + b) + c]. *)
  Definition ab_cotriagonal : abgroup_biprod (abgroup_biprod A A) A -> A
    := ab_codiagonal (op := abgroup_op A) o functor_prod (ab_codiagonal (op := abgroup_op A)) idmap.

  Global Instance isgrouphom_ab_cotriagonal
    : IsGroupHom (abgroup_op (abgroup_biprod (abgroup_biprod A A) A)) (abgroup_op A) ab_cotriagonal
    := ltac:(unfold ab_cotriagonal; exact _).

End Triagonal.

Example ab_triagonal_apply {A : AbGroup} (a : A) : ab_triagonal a = ((a, a), a) := idpath.

Example ab_cotriagonal_apply {A : AbGroup} (a b c : A)
  : ab_cotriagonal ((a, b), c) = abgroup_op A (abgroup_op A a b) c
  := idpath.

(** * 2. The trinary Baer sum *)

Definition abses_trinary_baer_sum `{Univalence} {A B : AbGroup} (E F G : AbSES B A)
  : AbSES B A
  := abses_pullback ab_triagonal
       (abses_pushout ab_cotriagonal (abses_direct_sum (abses_direct_sum E F) G)).

Lemma baer_sum_is_trinary `{Univalence} {A B : AbGroup} (E F G : AbSES B A)
  : abses_baer_sum (abses_baer_sum E F) G = abses_trinary_baer_sum E F G.
Proof.
  unfold abses_baer_sum at 1, abses_trinary_baer_sum.
  (** [(E + F) ⊕ G] is [(E ⊕ F) ⊕ G] pushed out along [∇ × id] and
      pulled back along [Δ × id]. *)
  refine (ap (fun X => abses_pullback (B := abgroup_biprod B B) ab_diagonal
                         (abses_pushout (A := abgroup_biprod A A) ab_codiagonal X))
            (_ : abses_direct_sum (abses_baer_sum E F) G
                 = abses_pullback (B := abgroup_biprod (abgroup_biprod B B) B)
                     (B' := abgroup_biprod B B) (functor_prod ab_diagonal idmap)
                     (abses_pushout (A := abgroup_biprod (abgroup_biprod A A) A)
                        (A' := abgroup_biprod A A) (functor_prod ab_codiagonal idmap)
                        (abses_direct_sum (abses_direct_sum E F) G))) @ _).
  { symmetry.
    refine (ap (abses_pullback _) (abses_directsum_distributive_pushouts _ _) @ _).
    refine (ap (fun X => abses_pullback (B := abgroup_biprod (abgroup_biprod B B) B)
                           (B' := abgroup_biprod B B) (functor_prod ab_diagonal idmap)
                           (abses_direct_sum _ X))
              (abses_pushout_id G) @ _).
    refine (abses_directsum_distributive_pullbacks _ _ @ _).
    exact (ap (abses_direct_sum _) (abses_pullback_id G)). }
  refine (ap (abses_pullback (B := abgroup_biprod B B) ab_diagonal)
            (abses_pushout_pullback_reorder _ _ _) @ _).
  refine (abses_pullback_compose (B1 := abgroup_biprod B B)
            (B2 := abgroup_biprod (abgroup_biprod B B) B) ab_diagonal
            (functor_prod ab_diagonal idmap) _
          @ abses_pullback_homotopic _ _ (fun _ => idpath) _ @ _).
  refine (ap (abses_pullback ab_triagonal) _).
  exact ((abses_pushout_compose (A0 := abgroup_biprod (abgroup_biprod A A) A)
            (A1 := abgroup_biprod A A) (functor_prod ab_codiagonal idmap) ab_codiagonal _)^
         @ abses_pushout_homotopic _ _ (fun _ => idpath) _).
Defined. (* data: a path of sequences, read by baer_sum_twist *)

Lemma twist_trinary_baer_sum `{Univalence} {A B : AbGroup} (E F G : AbSES B A)
  : abses_trinary_baer_sum E F G = abses_trinary_baer_sum G F E.
Proof.
  unfold abses_trinary_baer_sum.
  (** The triagonal is the twist after the triagonal. *)
  refine (ap (abses_pullback ab_triagonal) _
          @ abses_pullback_compose (B1 := abgroup_biprod (abgroup_biprod B B) B)
              (B2 := abgroup_biprod (abgroup_biprod B B) B) ab_triagonal biprod_twist _
          @ abses_pullback_homotopic _ _ (fun _ => idpath) _).
  (** The cotriagonal is the cotriagonal after the twist, as [A] is
      abelian. *)
  refine (abses_pushout_homotopic _ _ _ _
          @ abses_pushout_compose (A0 := abgroup_biprod (abgroup_biprod A A) A)
              (A1 := abgroup_biprod (abgroup_biprod A A) A) (A2 := A)
              biprod_twist ab_cotriagonal _ @ _).
  1: intros [[a b] c];
     exact (abgroup_comm _ c @ ap (abgroup_op A c) (abgroup_comm a b) @ sg_assoc c b a).
  refine (ap (abses_pushout (A := abgroup_biprod (abgroup_biprod A A) A) ab_cotriagonal)
            (abses_pushout_is_pullback (abses_twist_directsum E F G)) @ _).
  exact (abses_pushout_pullback_reorder _ _ _).
Defined. (* data: a path of sequences, read by baer_sum_twist *)

(** * 3. Associativity *)

Definition baer_sum_twist `{Univalence} {A B : AbGroup} (E F G : AbSES B A)
  : abses_baer_sum (abses_baer_sum E F) G = abses_baer_sum (abses_baer_sum G F) E
  := baer_sum_is_trinary E F G @ twist_trinary_baer_sum E F G @ (baer_sum_is_trinary G F E)^.

Definition baer_sum_associative `{Univalence} {A B : AbGroup} (E F G : AbSES B A)
  : abses_baer_sum (abses_baer_sum E F) G = abses_baer_sum E (abses_baer_sum F G)
  := (baer_sum_twist G F E)^ @ baer_sum_commutative _ _
     @ ap (abses_baer_sum E) (baer_sum_commutative G F).

(** * 4. Pushouts and pullbacks of a Baer sum *)

Lemma baer_sum_pushout `{Univalence} {A A' B : AbGroup} (f : A -> A')
  `{!IsGroupHom (abgroup_op A) (abgroup_op A') f} (E F : AbSES B A)
  : abses_pushout f (abses_baer_sum E F)
    = abses_baer_sum (abses_pushout f E) (abses_pushout f F).
Proof.
  unfold abses_baer_sum.
  refine (abses_pushout_pullback_reorder _ _ _
          @ ap (abses_pullback (B := abgroup_biprod B B) ab_diagonal) _).
  (** [f] after the codiagonal is the codiagonal after [f × f]. *)
  refine ((abses_pushout_compose (A0 := abgroup_biprod A A) (A1 := A) ab_codiagonal f _)^ @ _).
  refine (abses_pushout_homotopic _ _ _ _
          @ abses_pushout_compose (A0 := abgroup_biprod A A) (A1 := abgroup_biprod A' A')
              (A2 := A') (functor_prod f f) ab_codiagonal _ @ _).
  1: intros [a a']; exact (grouphom_op f a a').
  exact (ap (abses_pushout (A := abgroup_biprod A' A') ab_codiagonal)
           (abses_directsum_distributive_pushouts f f)).
Defined. (* data: a path of sequences, read by AbExt.ab_ext_pushout *)

Lemma baer_sum_pullback `{Univalence} {A B B' : AbGroup} (f : B' -> B)
  `{!IsGroupHom (abgroup_op B') (abgroup_op B) f} (E F : AbSES B A)
  : abses_pullback f (abses_baer_sum E F)
    = abses_baer_sum (abses_pullback f E) (abses_pullback f F).
Proof.
  unfold abses_baer_sum.
  (** The diagonal after [f] is [f × f] after the diagonal. *)
  refine (abses_pullback_compose (B1 := B) (B2 := abgroup_biprod B B) f ab_diagonal _
          @ abses_pullback_homotopic _ _ (fun _ => idpath) _
          @ (abses_pullback_compose (B1 := abgroup_biprod B' B') (B2 := abgroup_biprod B B)
               ab_diagonal (functor_prod f f) _)^ @ _).
  refine (ap (abses_pullback (B := abgroup_biprod B' B') ab_diagonal) _).
  refine ((abses_pushout_pullback_reorder _ _ _)^ @ _).
  exact (ap (abses_pushout (A := abgroup_biprod A A) ab_codiagonal)
           (abses_directsum_distributive_pullbacks f f)).
Defined. (* data: a path of sequences, read by AbExt.ab_ext_pullback *)
