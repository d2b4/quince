(** Cardinals as in Chapter 10 of the HoTT Book: [Card] is the set
    truncation of the type of sets. Sums, products and exponentials of
    sets give the operations; with univalence the cardinals are a
    commutative semiring, exponentiation satisfies the laws of powers,
    and the order "merely injects into" is a preorder. Injections, the
    mere relation [InjectsInto] and infinite sets (those [nat] injects
    into) are also stated on sets directly, without truncating to
    cardinals.

    Re-proved from Coq-HoTT (commit fd312335), module Spaces.Card; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md). Differences: the operations
    are Hierarchy/Operations' classes and the structure is
    Hierarchy/Ring's [IsSemiRing] with commutative multiplication
    [card_mult_comm] beside it, where upstream instantiates Classes'
    [IsSemiCRing], so both distributive and absorption laws are proved;
    the order is Hierarchy/Orders' [IsPreOrder]; [InjectsInto_trans]
    strips the truncations and uses [Injection_trans], where upstream
    destructs them with Classes' [merely_destruct]. The other proofs
    are upstream's, an algebraic law of cardinals being an equivalence
    of sets.

    Contents:
    1. Cardinals and their operations
    2. The semiring of cardinals
    3. Exponentiation
    4. The order
    5. Injections and infinite sets
    6. Examples

    Layer: OrderTheory.
    Dependencies: HoTT Basics, Types, Truncations.Core,
    Universes.TruncType; Hierarchy Operations, Notations, Monoid, Ring,
    Orders.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Orders.

Local Open Scope hierarchy_scope.

(** Faster, as upstream. *)
Local Opaque equiv_isequiv istrunc_isequiv_istrunc.

(** * 1. Cardinals and their operations *)

Definition Card := Trunc 0 HSet.

Definition card A `{IsHSet A} : Card
  := tr (Build_HSet A).

Definition sum_card (a b : Card) : Card.
Proof.
  strip_truncations.
  exact (tr (Build_HSet (a + b)%type)).
Defined. (* data: the cardinal, which Examples compute *)

Definition prod_card (a b : Card) : Card.
Proof.
  strip_truncations.
  exact (tr (Build_HSet (a * b)%type)).
Defined. (* data: the cardinal, which Examples compute *)

Definition exp_card `{Funext} (b a : Card) : Card.
Proof.
  strip_truncations.
  exact (tr (Build_HSet (b -> a))).
Defined. (* data: the cardinal, which Examples compute *)

Definition leq_card `{Univalence} : Card -> Card -> HProp.
Proof.
  refine (Trunc_rec (fun a => _)).
  refine (Trunc_rec (fun b => _)).
  exact (hexists (fun (i : a -> b) => IsInjective i)).
Defined. (* data: the relation *)

#[export] Instance plus_card : Plus Card := sum_card.
#[export] Instance mult_card : Mult Card := prod_card.
#[export] Instance zero_card : Zero Card := tr (Build_HSet Empty).
#[export] Instance one_card : One Card := tr (Build_HSet Unit).
#[export] Instance le_card `{Univalence} : Le Card := leq_card.

(** * 2. The semiring of cardinals *)

Section CardSemiRing.
  Context `{Univalence}.

  (** An equation of cardinals reduces to an equivalence of sets. *)
  Local Ltac reduce :=
    repeat (intros ?); strip_truncations;
    unfold plus, mult, zero, one, plus_card, mult_card, zero_card, one_card;
    cbn; f_ap; apply path_hset.

  Lemma card_plus_assoc (a b c : Card) : a + (b + c) = a + b + c.
  Proof. reduce. symmetry. apply equiv_sum_assoc. Qed.

  Lemma card_plus_0_r (a : Card) : a + 0 = a.
  Proof. reduce. apply sum_empty_r. Qed.

  Lemma card_plus_comm (a b : Card) : a + b = b + a.
  Proof. reduce. apply equiv_sum_symm. Qed.

  Lemma card_mult_assoc (a b c : Card) : a * (b * c) = a * b * c.
  Proof. reduce. apply equiv_prod_assoc. Qed.

  Lemma card_mult_1_r (a : Card) : a * 1 = a.
  Proof. reduce. apply prod_unit_r. Qed.

  Lemma card_mult_comm (a b : Card) : a * b = b * a.
  Proof. reduce. apply equiv_prod_symm. Qed.

  Lemma card_distr_l (a b c : Card) : a * (b + c) = a * b + a * c.
  Proof. reduce. apply sum_distrib_l. Qed.

  Lemma card_mult_0_l (a : Card) : 0 * a = 0.
  Proof. reduce. apply prod_empty_l. Qed.

  #[export] Instance iscommutativemonoid_card_plus
    : IsCommutativeMonoid (A := Card) plus zero.
  Proof.
    repeat split.
    - exact _.
    - exact card_plus_assoc.
    - intros a. exact (card_plus_comm _ _ @ card_plus_0_r a).
    - exact card_plus_0_r.
    - exact card_plus_comm.
  Qed.

  #[export] Instance ismonoid_card_mult : IsMonoid (A := Card) mult one.
  Proof.
    repeat split.
    - exact _.
    - exact card_mult_assoc.
    - intros a. exact (card_mult_comm _ _ @ card_mult_1_r a).
    - exact card_mult_1_r.
  Qed.

  #[export] Instance issemiring_card : IsSemiRing Card.
  Proof.
    split.
    - exact _.
    - exact _.
    - exact card_distr_l.
    - intros a b c.
      refine (card_mult_comm _ _ @ card_distr_l _ _ _ @ _).
      exact (ap011 plus (card_mult_comm _ _) (card_mult_comm _ _)).
    - exact card_mult_0_l.
    - intros a. exact (card_mult_comm _ _ @ card_mult_0_l a).
  Qed.

  (** * 3. Exponentiation *)

  Lemma exp_zero_card (a : Card) : exp_card 0 a = 1.
  Proof. reduce. symmetry. apply equiv_empty_rec. Qed.

  Lemma exp_card_one (a : Card) : exp_card a 1 = 1.
  Proof. reduce. symmetry. apply equiv_unit_coind. Qed.

  Lemma exp_one_card (a : Card) : exp_card 1 a = a.
  Proof. reduce. symmetry. apply equiv_unit_rec. Qed.

  Lemma exp_card_sum_mult (a b c : Card)
    : exp_card (b + c) a = (exp_card b a) * (exp_card c a).
  Proof. reduce. symmetry. apply equiv_sum_distributive. Qed.

  Lemma exp_mult_card_exp (a b c : Card)
    : exp_card (b * c) a = exp_card c (exp_card b a).
  Proof.
    rewrite (card_mult_comm b c).
    reduce. symmetry. apply equiv_uncurry.
  Qed.

  Lemma exp_card_mult_mult (a b c : Card)
    : exp_card c (a * b) = (exp_card c a) * (exp_card c b).
  Proof. reduce. symmetry. apply equiv_prod_coind. Qed.

  (** * 4. The order *)

  Lemma leq_card_refl (a : Card) : leq_card a a.
  Proof.
    strip_truncations.
    apply tr. exists idmap. exact (fun _ _ => idmap).
  Qed.

  Lemma leq_card_trans (a b c : Card)
    : leq_card a b -> leq_card b c -> leq_card a c.
  Proof.
    strip_truncations.
    intros Hab Hbc. strip_truncations.
    destruct Hab as [iab Hab].
    destruct Hbc as [ibc Hbc].
    apply tr. exists (ibc o iab).
    intros x y Hxy.
    apply Hab. apply Hbc. exact Hxy.
  Qed.

  #[export] Instance ispreorder_card : IsPreOrder Card.
  Proof.
    split.
    - intros a b. exact (_ : IsHProp (leq_card a b)).
    - exact leq_card_refl.
    - exact leq_card_trans.
  Qed.
End CardSemiRing.

(** * 5. Injections and infinite sets *)

(** Comparisons of sets directly, without truncating to cardinals. *)
Definition Injection X Y :=
  { f : X -> Y | IsInjective f }.

Instance Injection_refl : Reflexive Injection.
Proof.
  intros X. exists (fun x => x). intros x x'. exact idmap.
Qed.

Lemma Injection_trans X Y Z
  : Injection X Y -> Injection Y Z -> Injection X Z.
Proof.
  intros [f Hf] [g Hg]. exists (fun x => g (f x)).
  intros x x' H. by apply Hf, Hg.
Qed.

Definition InjectsInto X Y :=
  merely (Injection X Y).

Instance InjectsInto_refl : Reflexive InjectsInto.
Proof.
  intros X. apply tr. reflexivity.
Qed.

Lemma InjectsInto_trans X Y Z
  : InjectsInto X Y -> InjectsInto Y Z -> InjectsInto X Z.
Proof.
  intros H1 H2.
  strip_truncations.
  exact (tr (Injection_trans X Y Z H1 H2)).
Qed.

(** A set is infinite when [nat] injects into it. *)
Definition infinite X :=
  Injection nat X.

(** * 6. Examples *)

Example card_plus_example
  : card Bool + card Unit = tr (Build_HSet (Bool + Unit)%type).
Proof. reflexivity. Qed.

Example card_mult_example
  : card Bool * 1 = tr (Build_HSet (Bool * Unit)%type).
Proof. reflexivity. Qed.

Example exp_card_example `{Funext}
  : exp_card (card Bool) (card Unit) = tr (Build_HSet (Bool -> Unit)).
Proof. reflexivity. Qed.

Example infinite_nat_example : infinite nat.
Proof. exists idmap. exact (fun _ _ => idmap). Qed.
