(** Counting a finite type class by class. Three laws of FiniteTypes'
    [finadd]: it splits along a decidable predicate, a sum of ones is a
    cardinality, and a sum of multiples of [d] is a multiple of [d].
    For a decidable equivalence relation [R] on a finite type, a point
    is solitary when [R] relates it to itself alone; the solitary
    points are the classes with one element, so the cardinality of the
    type is the number of solitary points plus the sizes of the other
    classes. When every class of more than one element has a size
    divisible by [d], the type and its solitary points have
    cardinalities congruent modulo [d]. A finite type with a point has
    positive cardinality, and one of more than one point has a point
    other than any given one. A decidable subset with as many points as
    a decidable superset is all of it.

    Original. The statement shapes are Mathlib's [Finset.sum_filter_add_sum_filter_not],
    [Finset.card_eq_sum_ones] and the counting step of
    [MulAction.card_modEq_card_fixedPoints] (GroupTheory.PGroup);
    nothing is copied. FiniteTypes' [fcard_quotient] sums the classes.

    Contents:
    1. Laws of [finadd]
    2. Solitary points
    3. Counting by classes
    4. Positive cardinalities
    5. A subset as large as its superset

    Layer: Combinatorics.
    Dependencies: FinArith, FiniteTypes; Hierarchy FinSets; HoTT Basics,
    Types, Truncations, Universes, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Combinatorics Require Import FinArith.

Local Open Scope nat_scope.

(** * 1. Laws of [finadd] *)

Section Finadd.
  Context `{Funext} {X : Type} `{Finite X}.

  Lemma finadd_ext (f g : X -> nat) (h : forall x, f x = g x) : finadd f = finadd g.
  Proof. exact (ap finadd (path_forall f g h)). Qed.

  Lemma finadd_one : finadd (fun _ : X => 1) = fcard X.
  Proof. exact (finadd_const X 1 @ nat_mul_one_r _). Qed.

  (** A sum splits into the terms where [P] holds and those where it fails. *)
  Lemma finadd_split (P : X -> Type) `{forall x, IsHProp (P x)} `{forall x, Decidable (P x)}
    (f : X -> nat)
    : finadd f = finadd (fun u : {x : X & P x} => f u.1)
                 + finadd (fun u : {x : X & ~ P x} => f u.1).
  Proof.
    unfold finadd.
    refine (_ @ fcard_sum _ _).
    apply fcard_equiv'.
    refine (equiv_sigma_sum _ _ (fun s => Fin (f ((equiv_decidable_sum P)^-1 s))) oE _).
    exact (equiv_inverse
             (equiv_functor_sigma_pb (Q := fun x => Fin (f x)) (equiv_decidable_sum P)^-1)).
  Qed.

  Lemma divides_finadd (d : nat) (f : X -> nat) (h : forall x, (d | f x)) : (d | finadd f).
  Proof.
    exists (finadd (fun x => (h x).1)).
    refine (_ @ finadd_ext _ _ (fun x => (h x).2)).
    unfold finadd.
    refine (_ @ fcard_equiv' (equiv_functor_sigma_id (fun x => equiv_fin_mul (h x).1 d))).
    refine ((fcard_prod {x : X & Fin (h x).1} (Fin d))^ @ _).
    apply fcard_equiv'. make_equiv.
  Qed.
End Finadd.

(** * 2. Solitary points *)

Section Classes.
  Context `{Univalence} {X : Type} `{Finite X} (R : Relation X) `{is_mere_relation X R}
    `{!Reflexive R} `{!Symmetric R} `{!Transitive R} `{forall x y, Decidable (R x y)}.

  (** The number of points in a class. *)
  Definition class_card (z : Quotient R) : nat := fcard {x : X & in_class R z x}.

  Example class_card_class_of (x : X) : class_card (class_of R x) = fcard {y : X & R x y}
    := idpath.

  (** [x] is solitary when [R] relates it to itself alone. *)
  Definition solitary (x : X) : Type := forall y, R x y -> x = y.

  Global Instance ishprop_solitary (x : X) : IsHProp (solitary x) := _.

  Global Instance decidable_solitary (x : X) : Decidable (solitary x).
  Proof. exact (decidable_finite_hprop _). Defined. (* computes: the decision *)

  Lemma solitary_class_card (x : X) : solitary x <-> class_card (class_of R x) = 1.
  Proof.
    split.
    - intro s. refine (fcard_equiv' (equiv_contr_unit (A := {y : X & R x y}))).
      apply (Build_Contr _ (x; reflexivity x)). intros [y r].
      exact (path_sigma_hprop (x; reflexivity x) (y; r) (s y r)).
    - intros c y r.
      assert (IsHProp {y : X & R x y}).
      { pose proof (merely_equiv_fin {y : X & R x y}) as m.
        unfold class_card in c. cbn in c. rewrite c in m.
        clear c. strip_truncations. exact (istrunc_equiv_istrunc _ m^-1). }
      exact (ap pr1 (path_ishprop (x; reflexivity x) (y; r))).
  Qed.

  (** The solitary points are the classes with one point. *)
  Definition solitary_to_class (u : {x : X & solitary x}) : {z : Quotient R & class_card z = 1}
    := (class_of R u.1; fst (solitary_class_card u.1) u.2).

  Theorem isequiv_solitary_to_class : IsEquiv solitary_to_class.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [z c]. revert z c.
      srapply Quotient_ind_hprop. intros x c.
      apply tr. exists (x; snd (solitary_class_card x) c). by apply path_sigma_hprop.
    - apply isembedding_isinj_hset. intros [x s] [y t] p.
      apply path_sigma_hprop. cbn in *.
      exact (s y (related_quotient_paths R x y (ap pr1 p))).
  Qed.

  Definition equiv_solitary_class : {x : X & solitary x} <~> {z : Quotient R & class_card z = 1}
    := Build_Equiv _ _ solitary_to_class isequiv_solitary_to_class.

  (** * 3. Counting by classes *)

  (** The class equation of a decidable equivalence relation. *)
  Theorem fcard_classes
    : fcard X = fcard {x : X & solitary x}
                + finadd (fun u : {z : Quotient R & class_card z <> 1} => class_card u.1).
  Proof.
    refine (fcard_quotient R @ finadd_split (fun z => class_card z = 1%nat) class_card
            @ ap011 nat_add _ _).
    - refine (finadd_ext _ _ pr2 @ finadd_one @ _).
      exact (fcard_equiv' equiv_solitary_class)^.
    - exact (ap (fun fY => @finadd _ fY _) (path_ishprop _ _)).
  Qed.

  (** When every class of more than one point has a size divisible by
      [d], the type and its solitary points differ by a multiple of [d]. *)
  Corollary classes_divides (d : nat)
    (h : forall z, class_card z <> 1 -> (d | class_card z))
    : (d | finadd (fun u : {z : Quotient R & class_card z <> 1} => class_card u.1)).
  Proof. apply divides_finadd. intros [z c]. exact (h z c). Qed.

  Corollary divides_solitary_iff (d : nat)
    (h : forall z, class_card z <> 1 -> (d | class_card z))
    : (d | fcard X) <-> (d | fcard {x : X & solitary x}).
  Proof.
    pose proof (classes_divides d h) as k. rewrite fcard_classes.
    split.
    - intro m. exact (nat_divides_add_l _ _ _ k m).
    - intro m. exact (nat_divides_add _ _ _ m k).
  Qed.
End Classes.

(** * 4. Positive cardinalities *)

Lemma fcard_pos {X : Type} `{Finite X} (x : X) : 0 < fcard X.
Proof.
  pose proof (merely_equiv_fin X) as m. strip_truncations.
  destruct (fcard X) as [|n].
  - exact (Empty_rec (m x)).
  - exact _.
Qed.

Lemma merely_fcard_pos {X : Type} `{Finite X} : 0 < fcard X -> merely X.
Proof.
  intro l. pose proof (merely_equiv_fin X) as m. strip_truncations. apply tr.
  destruct (fcard X) as [|n].
  - exact (Empty_rec (not_lt_zero_r _ l)).
  - exact (m^-1 (inr tt)).
Qed.

(** A finite type with more than one point has a point other than [x]. *)
Lemma merely_other `{Funext} {X : Type} `{Finite X} (x : X) (l : 1 < fcard X)
  : merely {y : X & y <> x}.
Proof.
  apply merely_fcard_pos.
  pose proof (fcard_equiv' (equiv_decidable_sum (fun y : X => y = x)) @ fcard_sum _ _) as c.
  assert (u : fcard {y : X & y = x} = 1).
  { refine (fcard_equiv' (equiv_contr_unit (A := {y : X & y = x}))). }
  rewrite u in c. rewrite c in l. exact (leq_pred' l).
Qed.

(** * 5. A subset as large as its superset *)

Lemma fcard_zero_empty {X : Type} `{Finite X} (c : fcard X = 0) (x : X) : Empty.
Proof. pose proof (fcard_pos x) as l. rewrite c in l. exact (not_lt_zero_r _ l). Qed.

(** A decidable subset [Q] of [P] with as many points as [P] is all of [P]. *)
Lemma subset_fcard_eq `{Funext} {X : Type} `{Finite X} (P Q : X -> Type)
  `{forall x, IsHProp (P x)} `{forall x, IsHProp (Q x)}
  `{forall x, Decidable (P x)} `{forall x, Decidable (Q x)}
  (sub : forall x, Q x -> P x) (c : fcard {x : X & P x} = fcard {x : X & Q x})
  : forall x, P x -> Q x.
Proof.
  intros x px.
  destruct (dec (Q x)) as [q|nq]. 1: exact q.
  pose proof (fcard_equiv' (equiv_decidable_sum (fun u : {x : X & P x} => Q u.1)) @ fcard_sum _ _) as d.
  assert (r : fcard {u : {x : X & P x} & Q u.1} = fcard {x : X & Q x}).
  { apply fcard_equiv'. srapply equiv_adjointify.
    - intro u. exact (u.1.1; u.2).
    - intro v. exact ((v.1; sub v.1 v.2); v.2).
    - intro v. reflexivity.
    - intro u. apply path_sigma_hprop. apply path_sigma_hprop. reflexivity. }
  rewrite r, c in d.
  assert (z : fcard {u : {x : X & P x} & ~ Q u.1} = 0).
  { exact (isinj_nat_add_l _ _ _ (d^ @ (nat_add_zero_r _)^)). }
  exact (Empty_rec (fcard_zero_empty z ((x; px); nq))).
Qed.

(** In the discrete relation on [Bool] every point is solitary. *)
Example solitary_bool `{Univalence} : solitary (fun x y : Bool => x = y) true
  := fun y r => r.
