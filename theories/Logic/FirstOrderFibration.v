(** Regular, coherent and first-order fibrations, after Jacobs. Over a
    base with a terminal object and binary products, a cloven fibration
    [p : E -> B] with preordered fibres is regular
    ([IsRegularFibration]) when it has fibred finite meets, equality
    [Eq ⊣ δ^*] and simple coproducts [∃ ⊣ π^*], each stable under
    reindexing along [s × 1] (Beck-Chevalley) and each satisfying
    Frobenius; coherent ([IsCoherentFibration]) when it also has fibred
    finite joins, distributive in each fibre; and first order
    ([IsFirstOrderFibration]) when it also has fibred implication and
    simple products [π^* ⊣ ∀] with Beck-Chevalley. The fibre preorders
    of a first-order fibration, reindexed along its cleaving, form a
    first-order hyperdoctrine ([fo_fibration_hyperdoctrine]), and a
    cloven fibration with preordered fibres whose fibres form one is a
    first-order fibration, Frobenius coming from
    [Logic/HyperdoctrineLaws] ([fo_fibration_of_hyperdoctrine]). Over
    the identity functor each fibre has one element up to the order,
    and the identity fibration is first order
    ([identity_first_order]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.2.1 (i)-(iii), p. 233: a regular
    fibration is a fibred preorder over a base with finite products,
    with fibred finite products, fibred equality satisfying Frobenius
    and simple coproducts satisfying Frobenius; a coherent fibration
    adds fibred finite coproducts, distributive in each fibre; a first
    order fibration is a coherent fibration that is a fibred CCC with
    simple products. Simple products and coproducts with their
    Beck-Chevalley condition are Definition 1.9.1, pp. 94-95, and
    equality with Beck-Chevalley and Frobenius Definition 3.4.1 (i),
    (ii), pp. 190-191. Each adjunction is stated as the equivalence of
    the two orders, and each Beck-Chevalley and Frobenius map as the
    half that does not hold always: in a preorder the other half and
    the isomorphism follow. Jacobs's reindexing functors are those of
    a cleaving, which the definitions take as given; fibred structure
    is structure in each fibre that reindexing preserves. Jacobs's
    Definition 3.5.1 includes preordered fibres in an Eq-fibration,
    here [IsFibredPreorder]. [Logic/Hyperdoctrine] has the indexed
    form over chosen binary products alone, with Frobenius derived.

    Contents:
    1. Regular fibrations
    2. Coherent fibrations
    3. First-order fibrations
    4. First-order fibrations and first-order hyperdoctrines
    5. The identity fibration
    6. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor BinProduct Terminal Fibration.
From Quince.Logic Require Import HeytingPreorder Hyperdoctrine HyperdoctrineLaws FibredPreorder.

Local Open Scope hierarchy_scope.

(** A Heyting preorder is distributive, by [hpo_imp_adj]. *)
Lemma hpo_meet_join_distrib {A : Type} {imp : A -> A -> A} `{IsHeytingPreorder A imp}
  (x y w : A)
  : x ⊓ (y ⊔ w) ≤ (x ⊓ y) ⊔ (x ⊓ w).
Proof.
  refine (hpo_trans (hpo_meet_swap x _) _). apply (hpo_imp_adj (imp := imp)).
  apply hpo_join_elim; apply (hpo_imp_adj (imp := imp)).
  - exact (hpo_trans (hpo_meet_swap _ _) (hpo_join_l _ _)).
  - exact (hpo_trans (hpo_meet_swap _ _) (hpo_join_r _ _)).
Qed.

Section Fibrations.

  Context {E B : PreCategory} {p : Functor E B} (cl : Cleaving p)
    (BP : forall a b : B, BinProduct a b) (z : B).

  Local Notation F := (FibreOver p).
  Local Notation rx := (fpo_rx cl).
  Local Notation pr1 := (hd_pr1 BP).
  Local Notation prod := (hd_prod BP).

  (** * 1. Regular fibrations *)

  Record IsRegularFibration (top : forall a : B, F a) (meet : forall {a : B}, F a -> F a -> F a)
    (eq : forall {a b : B}, F (prod a b) -> F (prod (prod a b) b))
    (ex : forall {a b : B}, F (prod a b) -> F a) := {
    regf_preorder : IsFibredPreorder p ;
    regf_terminal : IsTerminal z ;
    regf_top : forall {a : B} (x : F a), x ≤ top a ;
    regf_rx_top : forall {a b : B} (f : hom a b), top a ≤ rx f (top b) ;
    regf_meet_l : forall {a : B} (x y : F a), meet x y ≤ x ;
    regf_meet_r : forall {a : B} (x y : F a), meet x y ≤ y ;
    regf_meet_intro : forall {a : B} (x y w : F a), w ≤ x -> w ≤ y -> w ≤ meet x y ;
    regf_rx_meet : forall {a b : B} (f : hom a b) (x y : F b),
      meet (rx f x) (rx f y) ≤ rx f (meet x y) ;
    regf_eq_adj : forall {a b : B} (x : F (prod a b)) (y : F (prod (prod a b) b)),
      eq x ≤ y <-> x ≤ rx (hd_diag BP a b) y ;
    regf_eq_bc : forall {c a b : B} (s : hom c a) (x : F (prod a b)),
      rx (hd_times BP b (hd_times BP b s)) (eq x) ≤ eq (rx (hd_times BP b s) x) ;
    regf_eq_frob : forall {a b : B} (x : F (prod a b)) (y : F (prod (prod a b) b)),
      meet y (eq x) ≤ eq (meet (rx (hd_diag BP a b) y) x) ;
    regf_ex_adj : forall {a b : B} (x : F (prod a b)) (y : F a),
      ex x ≤ y <-> x ≤ rx pr1 y ;
    regf_ex_bc : forall {c a b : B} (s : hom c a) (x : F (prod a b)),
      rx s (ex x) ≤ ex (rx (hd_times BP b s) x) ;
    regf_ex_frob : forall {a b : B} (x : F (prod a b)) (y : F a),
      meet y (ex x) ≤ ex (meet (rx pr1 y) x) }.

  (** * 2. Coherent fibrations *)

  Record IsCoherentFibration (top : forall a : B, F a) (meet : forall {a : B}, F a -> F a -> F a)
    (bot : forall a : B, F a) (join : forall {a : B}, F a -> F a -> F a)
    (eq : forall {a b : B}, F (prod a b) -> F (prod (prod a b) b))
    (ex : forall {a b : B}, F (prod a b) -> F a) := {
    cohf_regular : IsRegularFibration top (@meet) (@eq) (@ex) ;
    cohf_bot : forall {a : B} (x : F a), bot a ≤ x ;
    cohf_rx_bot : forall {a b : B} (f : hom a b), rx f (bot b) ≤ bot a ;
    cohf_join_l : forall {a : B} (x y : F a), x ≤ join x y ;
    cohf_join_r : forall {a : B} (x y : F a), y ≤ join x y ;
    cohf_join_elim : forall {a : B} (x y w : F a), x ≤ w -> y ≤ w -> join x y ≤ w ;
    cohf_rx_join : forall {a b : B} (f : hom a b) (x y : F b),
      rx f (join x y) ≤ join (rx f x) (rx f y) ;
    cohf_distrib : forall {a : B} (x y w : F a),
      meet x (join y w) ≤ join (meet x y) (meet x w) }.

  (** * 3. First-order fibrations *)

  Record IsFirstOrderFibration (top : forall a : B, F a)
    (meet : forall {a : B}, F a -> F a -> F a)
    (bot : forall a : B, F a) (join : forall {a : B}, F a -> F a -> F a)
    (imp : forall {a : B}, F a -> F a -> F a)
    (eq : forall {a b : B}, F (prod a b) -> F (prod (prod a b) b))
    (ex all : forall {a b : B}, F (prod a b) -> F a) := {
    fof_coherent : IsCoherentFibration top (@meet) bot (@join) (@eq) (@ex) ;
    fof_imp_intro : forall {a : B} (x y w : F a), meet w x ≤ y -> w ≤ imp x y ;
    fof_imp_elim : forall {a : B} (x y : F a), meet (imp x y) x ≤ y ;
    fof_rx_imp : forall {a b : B} (f : hom a b) (x y : F b),
      imp (rx f x) (rx f y) ≤ rx f (imp x y) ;
    fof_all_adj : forall {a b : B} (x : F (prod a b)) (y : F a),
      y ≤ all x <-> rx pr1 y ≤ x ;
    fof_all_bc : forall {c a b : B} (s : hom c a) (x : F (prod a b)),
      all (rx (hd_times BP b s) x) ≤ rx s (all x) }.

  (** * 4. First-order fibrations and first-order hyperdoctrines *)

  Section Hyperdoctrine.

    Context (top : forall a : B, F a) (meet : forall {a : B}, F a -> F a -> F a)
      (bot : forall a : B, F a) (join : forall {a : B}, F a -> F a -> F a)
      (imp : forall {a : B}, F a -> F a -> F a)
      (eq : forall {a b : B}, F (prod a b) -> F (prod (prod a b) b))
      (ex all : forall {a b : B}, F (prod a b) -> F a).

    Local Instance fof_top_op (a : B) : Top (F a) := top a.
    Local Instance fof_meet_op (a : B) : Meet (F a) := @meet a.
    Local Instance fof_bot_op (a : B) : Bot (F a) := bot a.
    Local Instance fof_join_op (a : B) : Join (F a) := @join a.

    Theorem fo_fibration_hyperdoctrine
      (D : IsFirstOrderFibration top (@meet) bot (@join) (@imp) (@eq) (@ex) (@all))
      : IsFoHyperdoctrine BP F (@fpo_rx _ _ _ cl) (@imp) (@ex) (@all) (@eq).
    Proof.
      destruct D as [[[Hpre Hz Htop Hrxtop Hml Hmr Hmi Hrxm Heqa Heqbc Heqf Hexa Hexbc Hexf]
        Hbot Hrxbot Hjl Hjr Hje Hrxj Hdist] Hii Hie Hrxi Halla Hallbc].
      split; try assumption.
      - exact (fpo_indexed cl).
      - intros c. split; [exact _ | exact (Htop c) | exact (Hml c) | exact (Hmr c)
          | exact (Hmi c) | exact (Hbot c) | exact (Hjl c) | exact (Hjr c) | exact (Hje c)
          | exact (Hii c) | exact (Hie c)].
    Qed.

    Theorem fo_fibration_of_hyperdoctrine (Hp : IsFibredPreorder p) (Hz : IsTerminal z)
      (D : IsFoHyperdoctrine BP F (@fpo_rx _ _ _ cl) (@imp) (@ex) (@all) (@eq))
      : IsFirstOrderFibration top (@meet) bot (@join) (@imp) (@eq) (@ex) (@all).
    Proof.
      pose proof (hd_heyting D) as Hh.
      unshelve refine {| fof_coherent := {| cohf_regular := {| regf_preorder := Hp;
        regf_terminal := Hz; regf_rx_top := fun a b f => hd_rx_top D f;
        regf_rx_meet := fun a b f => hd_rx_meet D f; regf_eq_adj := fun a b => hd_eq_adj D;
        regf_eq_bc := fun c a b => hd_eq_bc D; regf_eq_frob := fun a b => hd_eq_frobenius D;
        regf_ex_adj := fun a b => hd_ex_adj D; regf_ex_bc := fun c a b => hd_ex_bc D;
        regf_ex_frob := fun a b => hd_ex_frobenius D |};
        cohf_rx_bot := fun a b f => hd_rx_bot D f;
        cohf_rx_join := fun a b f => hd_rx_join D f |};
        fof_rx_imp := fun a b f => hd_rx_imp D f; fof_all_adj := fun a b => hd_all_adj D;
        fof_all_bc := fun c a b => hd_all_bc D |}.
      all: intros a.
      - exact (hpo_top (imp := imp a)).
      - exact (hpo_meet_l (imp := imp a)).
      - exact (hpo_meet_r (imp := imp a)).
      - exact (hpo_meet_intro (imp := imp a)).
      - exact (hpo_bot (imp := imp a)).
      - exact (hpo_join_l (imp := imp a)).
      - exact (hpo_join_r (imp := imp a)).
      - exact (hpo_join_elim (imp := imp a)).
      - exact (hpo_meet_join_distrib (imp := imp a)).
      - exact (hpo_imp_intro (imp := imp a)).
      - exact (hpo_imp_elim (imp := imp a)).
    Qed.

  End Hyperdoctrine.

End Fibrations.

(** * 5. The identity fibration *)

Section Identity.

  Context {B : PreCategory}.

  Local Notation I := (functor_identity B).

  (** The object [a] over itself. *)
  Definition id_fibre_pt (a : B) : FibreOver I a := (a; idpath).

  (** Over the identity functor, [x] lies below [y] over every map. *)
  Lemma id_fibre_le_over {a b : B} (u : hom a b) (x : FibreOver I a) (y : FibreOver I b)
    : fpo_le_over I u x y.
  Proof. exact (tr (fpo_base I x y u; idpath)). Qed.

  Lemma id_fibred_preorder : IsFibredPreorder I.
  Proof. intros e e' u. exact _. Qed.

  Theorem identity_first_order (BP : forall a b : B, BinProduct a b) {z : B} (Hz : IsTerminal z)
    : IsFirstOrderFibration (cleaving_identity B) BP z id_fibre_pt (fun a _ _ => id_fibre_pt a)
        id_fibre_pt (fun a _ _ => id_fibre_pt a) (fun a _ _ => id_fibre_pt a)
        (fun a b _ => id_fibre_pt _) (fun a b _ => id_fibre_pt a) (fun a b _ => id_fibre_pt a).
  Proof.
    split; [split; [split | ..] | ..]; try exact id_fibred_preorder; try exact Hz;
      intros; try split; intros; apply id_fibre_le_over.
  Qed.

End Identity.

(** * 6. Examples *)

Example id_fibre_pt_ob (B : PreCategory) (a : B) : (id_fibre_pt a).1 = a := idpath.

(** The regular part of the identity fibration. *)
Example identity_regular (B : PreCategory) (BP : forall a b : B, BinProduct a b) {z : B}
  (Hz : IsTerminal z)
  : IsRegularFibration (cleaving_identity B) BP z id_fibre_pt (fun a _ _ => id_fibre_pt a)
      (fun a b _ => id_fibre_pt _) (fun a b _ => id_fibre_pt a)
  := cohf_regular _ _ _ _ _ _ _ _ _ (fof_coherent _ _ _ _ _ _ _ _ _ _ _
       (identity_first_order BP Hz)).
