(** The baby dragon lemmas in an abelian epi-stable wild category. A
    baby dragon with [n + 1] squares is a zigzag diagram

<<
        top 0     top 1    top 2
        /   \     /  \     /  \
       v     v   v    v   v    v
     mid 0   mid 1    mid 2    mid 3
       \     /   \     /  \     /
        v   v     v   v    v   v
        bot 0     bot 1    bot 2
>>

    (here [n = 2]) whose squares commute and whose diagonal sequences
    [top (k) -> mid (k + 1) -> bot (k + 1)] and
    [top (k + 1) -> mid (k + 1) -> bot (k)] are exact. If every map
    [mid -> bot] pointing right is epic and the first map
    [top 0 -> mid 0] is epic, the composite through the last square is
    epic; if every map [top -> mid] pointing right is monic and the
    last map [mid -> bot] is monic, the composite through the first
    square is monic. Cancelling gives the two lemmas: the last map
    [top -> mid] is epic, and the first map [mid -> bot] is monic.

    The diagram is the record [BabyDragon] over the kernel's [Fin];
    its fields are named [dragon_*], since [top] and [bot] name the
    lattice operations of [Hierarchy.Operations]. [dragon_bot_l k] is
    the map into [bot k] from the left, which points down and to the
    right. Each auxiliary lemma is an induction on [n], through the
    diagram with its last or its first square dropped.

    Composition is diagrammatic, as in [WildCore]: [cat_comp f g] is
    [f] then [g], where Coq-HoTT writes [g $o f].

    Re-proved from Coq-HoTT WildCat.HomologicalAlgebra, section
    Baby_Dragon ([BabyDragon], [baby_dragon_trunc_left],
    [baby_dragon_trunc_right], [baby_dragon_aux_left],
    [baby_dragon_aux_right], [baby_dragon_epi], [baby_dragon_mono];
    the module names no author). Coq-HoTT chases with its [fix_lift]
    tactic, which rewrites with [WildCat.SetoidRewrite]; here each
    chase composes its 2-cells by hand.

    Contents:
    1. Baby dragons and their truncations
    2. The epi lemma
    3. The mono lemma

    Layer: Categories.
    Dependencies: Hierarchy Operations, Notations; Categories Category,
    WildCore, WildGroupoid, WildBifunctor, WildEpiStable, WildAbGroup0Gpd,
    WildAbEnriched, WildAbEpiStable, WildFourLemma; HoTT Basics,
    Spaces.Nat.Core, Spaces.Finite.Fin.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category WildCore WildGroupoid WildBifunctor WildEpiStable
  WildAbGroup0Gpd WildAbEnriched WildAbEpiStable WildFourLemma.

Local Open Scope nat_scope.
Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

(** * 1. Baby dragons and their truncations *)

Section BabyDragon.

  Context {A : Type} `{IsAbEpiStable A}.

  (** A baby dragon with [n + 1] squares. *)
  Record BabyDragon {n : nat} := {
    dragon_top : Fin n.+1 -> A ;
    dragon_mid : Fin n.+2 -> A ;
    dragon_bot : Fin n.+1 -> A ;
    dragon_top_l (k : Fin n.+1) : hom (dragon_top k) (dragon_mid (fin_incl k)) ;
    dragon_top_r (k : Fin n.+1) : hom (dragon_top k) (dragon_mid (fsucc k)) ;
    dragon_bot_l (k : Fin n.+1) : hom (dragon_mid (fin_incl k)) (dragon_bot k) ;
    dragon_bot_r (k : Fin n.+1) : hom (dragon_mid (fsucc k)) (dragon_bot k) ;
    dragon_sq (k : Fin n.+1)
      : cat_comp (dragon_top_l k) (dragon_bot_l k) $== cat_comp (dragon_top_r k) (dragon_bot_r k) ;
    dragon_exact_r (k : Fin n)
      :: CatIsAbExact (dragon_top_r (fin_incl k)) (dragon_bot_l (fsucc k)) ;
    dragon_exact_l (k : Fin n)
      :: CatIsAbExact (dragon_top_l (fsucc k)) (dragon_bot_r (fin_incl k)) }.

  Arguments BabyDragon : clear implicits.

  (** The diagram with its last square dropped. *)
  Definition baby_dragon_trunc_left (n : nat) (D : BabyDragon n.+1) : BabyDragon n
    := {| dragon_top k := dragon_top D (fin_incl k) ;
          dragon_mid k := dragon_mid D (fin_incl k) ;
          dragon_bot k := dragon_bot D (fin_incl k) ;
          dragon_top_l k := dragon_top_l D (fin_incl k) ;
          dragon_top_r k := dragon_top_r D (fin_incl k) ;
          dragon_bot_l k := dragon_bot_l D (fin_incl k) ;
          dragon_bot_r k := dragon_bot_r D (fin_incl k) ;
          dragon_sq k := dragon_sq D (fin_incl k) ;
          dragon_exact_r k := dragon_exact_r D (fin_incl k) ;
          dragon_exact_l k := dragon_exact_l D (fin_incl k) |}.

  (** The diagram with its first square dropped. *)
  Definition baby_dragon_trunc_right (n : nat) (D : BabyDragon n.+1) : BabyDragon n
    := {| dragon_top k := dragon_top D (fsucc k) ;
          dragon_mid k := dragon_mid D (fsucc k) ;
          dragon_bot k := dragon_bot D (fsucc k) ;
          dragon_top_l k := dragon_top_l D (fsucc k) ;
          dragon_top_r k := dragon_top_r D (fsucc k) ;
          dragon_bot_l k := dragon_bot_l D (fsucc k) ;
          dragon_bot_r k := dragon_bot_r D (fsucc k) ;
          dragon_sq k := dragon_sq D (fsucc k) ;
          dragon_exact_r k := dragon_exact_r D (fsucc k) ;
          dragon_exact_l k := dragon_exact_l D (fsucc k) |}.

  Example baby_dragon_trunc_left_top (n : nat) (D : BabyDragon n.+1) (k : Fin n.+1)
    : dragon_top (baby_dragon_trunc_left n D) k = dragon_top D (fin_incl k)
    := idpath.

  Example baby_dragon_trunc_right_last (n : nat) (D : BabyDragon n.+1)
    : dragon_bot_r (baby_dragon_trunc_right n D) fin_last = dragon_bot_r D fin_last
    := idpath.

  (** * 2. The epi lemma *)

  (** If every [dragon_bot_l] and the first [dragon_top_l] are epic,
      so is the composite through the last square on the right. *)
  Local Instance baby_dragon_aux_left (n : nat) (D : BabyDragon n)
    `{!forall k : Fin n.+1, Epic (dragon_bot_l D k)} `{!Epic (dragon_top_l D fin_zero)}
    : Epic (cat_comp (dragon_top_r D fin_last) (dragon_bot_r D fin_last)).
  Proof.
    induction n as [|n IHn].
    - exact (epic_homotopic _ _ (dragon_sq D fin_zero)).
    - apply epic_elt_lift; intros P b_last.
      (** Lift [b_last] through the last [dragon_bot_l] to [m_last]. *)
      destruct (elt_lift_epic (dragon_bot_l D fin_last) b_last) as [P1 [e1 [m_last lm_last]]].
      (** By induction, [m_last] then the penultimate [dragon_bot_r]
          lifts to [t_penult] through the penultimate square. *)
      pose (D' := baby_dragon_trunc_left n D).
      destruct (elt_lift_epic
        (cat_comp (dragon_top_r D' fin_last) (dragon_bot_r D' fin_last))
        (cat_comp m_last (dragon_bot_r D' fin_last))) as [P2 [e2 [t_penult lt_penult]]].
      unfold D' in t_penult, lt_penult; clear D'.
      (** The error [m_last - t_penult (dragon_top_r)] goes to zero
          under the penultimate [dragon_bot_r], so it lifts to [t_last]. *)
      assert (pz : cat_comp (cat_comp t_penult (dragon_top_r D (fin_incl fin_last)))
          (dragon_bot_r D (fin_incl fin_last))
        $== cat_comp (cat_comp (hom_epi e2) m_last) (dragon_bot_r D (fin_incl fin_last))).
      { exact (cat_assoc_opp _ _ _ $@ lt_penult $@ cat_assoc _ _ _). }
      destruct (isabexact (CatIsAbExact := dragon_exact_l D fin_last) P2
        (cat_comp (hom_epi e2) m_last - cat_comp t_penult (dragon_top_r D (fin_incl fin_last)))
        (postcomp_op_inv _ _ _ $@ inverse_r_homotopy_0gpd pz^$)) as [P3 [e3 [t_last lt_last]]].
      (** [t_last] lifts [b_last], round the last square. *)
      apply (lift_helper e1), (lift_helper e2).
      refine (P3; (e3; (t_last; _))).
      refine ((t_last $@L (dragon_sq D fin_last)^$) $@ cat_assoc _ _ _
        $@ (lt_last $@R _) $@ cat_assoc_opp _ _ _ $@ (_ $@L postcomp_op_inv _ _ _) $@ _).
      refine (_ $@L (fmap01 plus _ (fmap neg (cat_assoc_opp _ _ _
        $@ (_ $@L isabcomplex (CatIsAbExact := dragon_exact_r D fin_last))
        $@ precomp_zero _)) $@ mon_unit_l_inv_0gpd) $@ _).
      exact (_ $@L (cat_assoc_opp _ _ _ $@ (_ $@L lm_last))).
  Defined. (* data: a cancellation map, computed with *)

  (** The epi form of the baby dragon lemma: if moreover the last
      [dragon_bot_r] is monic, the last [dragon_top_r] is epic. *)
  Definition baby_dragon_epi (n : nat) (D : BabyDragon n)
    `{!forall k : Fin n.+1, Epic (dragon_bot_l D k)}
    `{!Epic (dragon_top_l D fin_zero)} `{!Monic (dragon_bot_r D fin_last)}
    : Epic (dragon_top_r D fin_last)
    := epic_cancel_monic _ _.

  (** * 3. The mono lemma *)

  (** If every [dragon_top_r] and the last [dragon_bot_r] are monic, so
      is the composite through the first square on the left. *)
  Local Instance baby_dragon_aux_right (n : nat) (D : BabyDragon n)
    `{!forall k : Fin n.+1, Monic (dragon_top_r D k)} `{!Monic (dragon_bot_r D fin_last)}
    : Monic (cat_comp (dragon_top_l D fin_zero) (dragon_bot_l D fin_zero)).
  Proof.
    induction n as [|n IHn].
    - exact (monic_homotopic _ _ (dragon_sq D fin_zero)^$).
    - apply monic_via_elt_isemb_ab; intros P t zero_t.
      (** [t] then the first [dragon_top_r] goes to zero under the first
          [dragon_bot_r], so it lifts to [t'] in the second [dragon_top]. *)
      assert (pz : cat_comp (cat_comp t (dragon_top_r D fin_zero))
          (dragon_bot_r D (fin_incl fin_zero)) $== 0).
      { exact (cat_assoc_opp _ _ _ $@ (t $@L (dragon_sq D fin_zero)^$) $@ zero_t). }
      destruct (isabexact (CatIsAbExact := dragon_exact_l D fin_zero) P
        (cat_comp t (dragon_top_r D fin_zero)) pz) as [P1 [e1 [t' lt']]].
      (** By induction, [t'] is zero, as it goes to zero through the
          second square; so [t] is zero, as the first [dragon_top_r] is
          monic. *)
      pose (D' := baby_dragon_trunc_right n D).
      assert (pt' : t' $== 0).
      { apply (ismonic' (cat_comp (dragon_top_l D' fin_zero) (dragon_bot_l D' fin_zero))).
        unfold D'; clear D'.
        exact (cat_assoc _ _ _ $@ (lt' $@R _) $@ cat_assoc_opp _ _ _
          $@ (_ $@L cat_assoc_opp _ _ _)
          $@ (_ $@L (t $@L isabcomplex (CatIsAbExact := dragon_exact_r D fin_zero)))
          $@ (_ $@L precomp_zero t) $@ precomp_zero _). }
      apply (ismonic' (dragon_top_r D fin_zero)), (epic_zero (hom_epi e1)).
      exact (lt'^$ $@ (pt' $@R _) $@ postcomp_zero _).
  Defined. (* data: a cancellation map, computed with *)

  (** The mono form of the baby dragon lemma: if moreover the first
      [dragon_top_l] is epic, the first [dragon_bot_l] is monic. *)
  Definition baby_dragon_mono (n : nat) (D : BabyDragon n)
    `{!forall k : Fin n.+1, Monic (dragon_top_r D k)}
    `{!Monic (dragon_bot_r D fin_last)} `{!Epic (dragon_top_l D fin_zero)}
    : Monic (dragon_bot_l D fin_zero)
    := monic_cancel_epic _ _.

End BabyDragon.
