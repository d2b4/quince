(** The real numbers as the Dedekind cuts, under the names of
    Reals/Axioms and Reals/Completeness. [R] is the type [Cut] of
    Numbers/Cuts, a definition, not an axiom; its zero, one, sum,
    product and negation are the cuts', and need nothing. Its strict
    order [Rlt] is the cuts' order wrapped in a record (section 1), so
    that [x < y] is not a truncation that [strip_truncations] strips.
    The inverse, the structure [R_archimedean_field] and [completeness]
    are the cuts' under excluded middle and univalence, which each of
    them takes as instance arguments, with no global instance of either:
    a theorem that uses them states both as hypotheses, and a theorem
    that does not, does not. [Rle] is "[<] or [=]", as in Reals/Axioms,
    so the structure is [Numbers/CutsModel]'s [cuts_model] read at [R].

    This file is the first step of the foundation gap "The Dedekind
    cuts as the reals" of the concept map: it gives every name that
    Reals/Axioms and Reals/Completeness declare or define, with the same
    statements up to the two hypotheses, so a file moves onto the cuts
    by changing its import and stating the hypotheses
    (Experiments/SpecEquiv is the first). Differences from Reals/Axioms:
    [R] is monomorphic as there, but its universe is the one just
    above [Set], not a fresh universe (section 1); [R_ishset] needs
    only univalence; [Rlt_ishprop] needs nothing. [R] is opaque to
    instance search, so the cuts' own order [le_cut] is not found at
    [R]. The structure [R_structure] is opaque, as the axiom was: a
    failed unification over [R] does not reduce its decisions.

    Original. The construction is the HoTT Book's (first edition,
    section 11.2), cited for its statements by Numbers/Cuts and
    Numbers/CutsModel; nothing here is ported.

    Contents:
    1. The type and its operations
    2. The structure, its parts, and the [Hint Cut] list
    3. The laws of Raxioms.v, projected
    4. Completeness

    Layer: Reals.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field
  OrderedRing OrderedField CompleteField.
From Quince.Numbers Require Import Cuts CutsRing CutsField CutsModel.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms are. A universe parameter of an operation would be
    fixed by a section [Context] over [R] above [Set], where a lemma
    proved with the structure asks for [Set]. *)
Local Unset Universe Polymorphism.

(** * 1. The type, the structure, and the operations *)

(** One type, not one per universe instance: the instance of [Cut] at
    which every universe is [Set]. Its predicates are propositions in
    [Set], which excluded middle allows (a proposition is equivalent to
    one of [Unit] and [Empty]), and which [cuts_model] requires, so [R]
    lives in the universe just above [Set]. *)
Definition R : Type
  := Cut@{Set Set Set Set Set Set Set Set Set Set Set Set Set
          Set Set Set Set Set Set Set Set Set Set Set Set Set}.

Bind Scope hierarchy_scope with R.

(** The structure comes first, at one instance of each operation of the
    cuts, and the operations are read off its type, so that they are
    that instance: an operation elaborated apart gets universes of its
    own, which the structure does not accept. *)
Definition R_cut_structure `{ExcludedMiddle} `{Univalence}
  : @IsArchimedeanField R _ _ _ _ _ _ lt_or_eq _
  := isarchimedeanfield_cut_lt_or_eq.

(** The operation in position [n] of [IsArchimedeanField]'s
    parameters (carrier, sum, product, zero, one, negation, inverse,
    order, strict order). *)
Local Ltac structure_operation n :=
  let t := type of @R_cut_structure in
  lazymatch n with
  | 1 => lazymatch t with context [@IsArchimedeanField _ ?x1] => exact x1 end
  | 2 => lazymatch t with context [@IsArchimedeanField _ _ ?x2] => exact x2 end
  | 3 => lazymatch t with context [@IsArchimedeanField _ _ _ ?x3] => exact x3 end
  | 4 => lazymatch t with context [@IsArchimedeanField _ _ _ _ ?x4] => exact x4 end
  | 5 => lazymatch t with context [@IsArchimedeanField _ _ _ _ _ ?x5] => exact x5 end
  | 8 => lazymatch t with context [@IsArchimedeanField _ _ _ _ _ _ _ _ ?x8] => exact x8 end
  end.

Definition R_cut0 : R := ltac:(structure_operation 3).
Definition R_cut1 : R := ltac:(structure_operation 4).
Definition R_cut_plus : R -> R -> R := ltac:(structure_operation 1).
Definition R_cut_mult : R -> R -> R := ltac:(structure_operation 2).
Definition R_cut_opp : R -> R := ltac:(structure_operation 5).

(** The cuts' operations, in the order of [IsArchimedeanField]'s
    parameters. *)
Definition R_operations_type : Type
  := (R -> R -> R) * (R -> R -> R) * R * R * (R -> R).

Definition R_cut_operations : R_operations_type
  := (R_cut_plus, R_cut_mult, R_cut0, R_cut1, R_cut_opp).

(** The operations of [R] are opaque constants, each with a path to the
    cuts' operation it stands for (the owner's decision of 2026-11-18,
    docs/process/decisions.md): they are read off this opaque pair, so
    they do not unfold, and an elaboration over [R] whose first
    unification fails fails at once, as it did on the axioms of
    Reals/Axioms, instead of reducing a cut. No axiom is declared, and
    nothing here takes excluded middle. A proof that needs the cuts'
    definition rewrites along [path_R0] ... [path_Ropp]. *)
Lemma R_operations : sig (fun ops : R_operations_type => ops = R_cut_operations).
Proof. exact (R_cut_operations; idpath). Qed.

Definition Rplus : R -> R -> R := fst (fst (fst (fst R_operations.1))).
Definition Rmult : R -> R -> R := snd (fst (fst (fst R_operations.1))).
Definition R0 : R := snd (fst (fst R_operations.1)).
Definition R1 : R := snd (fst R_operations.1).
Definition Ropp : R -> R := snd R_operations.1.

Definition path_Rplus : Rplus = R_cut_plus
  := ap (fun ops : R_operations_type => fst (fst (fst (fst ops)))) R_operations.2.
Definition path_Rmult : Rmult = R_cut_mult
  := ap (fun ops : R_operations_type => snd (fst (fst (fst ops)))) R_operations.2.
Definition path_R0 : R0 = R_cut0
  := ap (fun ops : R_operations_type => snd (fst (fst ops))) R_operations.2.
Definition path_R1 : R1 = R_cut1
  := ap (fun ops : R_operations_type => snd (fst ops)) R_operations.2.
Definition path_Ropp : Ropp = R_cut_opp
  := ap (fun ops : R_operations_type => snd ops) R_operations.2.

(** The strict order of [R] is the cuts' order [R_cut_lt] wrapped in a
    record, and the structure is carried to it along univalence. The
    cuts' order is a truncation, [merely {q & ...}], which unification
    reaches through any definition: [strip_truncations] would strip a
    hypothesis [0 < e], as it never could strip one of the axioms of
    Reals/Axioms. A record is not unfolded; with primitive projections
    it is the cuts' order up to definitional eta. *)
Definition R_cut_lt : R -> R -> Type := ltac:(structure_operation 8).

#[local] Set Primitive Projections.
Record Rlt (x y : R) : Type := Build_Rlt { Rlt_cut : R_cut_lt x y }.
#[local] Unset Primitive Projections.

Arguments Build_Rlt {x y} _.
Arguments Rlt_cut {x y} _.

Definition equiv_Rlt (x y : R) : R_cut_lt x y <~> Rlt x y
  := Build_Equiv _ _ Build_Rlt
       (Build_IsEquiv _ _ Build_Rlt Rlt_cut (fun _ => idpath) (fun _ => idpath)
          (fun _ => idpath)).

Definition path_Rlt `{Univalence} : R_cut_lt = Rlt
  := path_forall _ _ (fun x => path_forall _ _ (fun y =>
       path_universe_uncurried (equiv_Rlt x y))).

(** The cuts' structure carried along the path of the operations, then
    along [path_Rlt]; the inverse stays the cuts', which takes excluded
    middle. *)
Definition R_structure_operations `{ExcludedMiddle} `{Univalence}
  : @IsArchimedeanField R Rplus Rmult R0 R1 Ropp _ lt_or_eq R_cut_lt
  := transport (fun ops : R_operations_type =>
                  @IsArchimedeanField R (fst (fst (fst (fst ops)))) (snd (fst (fst (fst ops))))
                    (snd (fst (fst ops))) (snd (fst ops)) (snd ops) _ lt_or_eq R_cut_lt)
       R_operations.2^ R_cut_structure.

Definition R_structure_open `{ExcludedMiddle} `{Univalence}
  : @IsArchimedeanField R Rplus Rmult R0 R1 Ropp _ (@lt_or_eq R Rlt) Rlt
  := transport (fun L : R -> R -> Type =>
                  @IsArchimedeanField R Rplus Rmult R0 R1 Ropp _ (@lt_or_eq R L) L)
       path_Rlt R_structure_operations.

(** The same structure, opaque, as the axiom it replaces was: the
    operations are read off its type and compute, while its proofs and
    decisions do not unfold, so a unification that fails over [R] fails
    at once instead of reducing a decision of the order through the
    cuts. *)
Lemma R_structure `{lem : ExcludedMiddle} `{ua : Univalence}
  : ltac:(let t := type of (@R_structure_open lem ua) in exact t).
Proof. exact R_structure_open. Qed.


(** The inverse, with [Rinv 0 = 0], decides the order: it takes
    excluded middle. *)
Definition Rinv `{lem : ExcludedMiddle} `{ua : Univalence} : R -> R
  := ltac:(let t := type of (@R_structure lem ua) in
           lazymatch t with @IsArchimedeanField _ _ _ _ _ _ ?i _ _ => exact i end).

(** The cuts' own instances, among them the order [le_cut], are not
    instances at [R]. *)
#[export] Typeclasses Opaque R.

#[export] Instance R_zero : Zero R := R0.
#[export] Instance R_one : One R := R1.
#[export] Instance R_plus : Plus R := Rplus.
#[export] Instance R_mult : Mult R := Rmult.
#[export] Instance R_neg : Neg R := Ropp.
#[export] Instance R_inv `{ExcludedMiddle} `{Univalence} : Inv R := Rinv.
#[export] Instance R_lt : Lt R := Rlt.

Definition Rle (x y : R) : Type := (Rlt x y) + (x = y).

#[export] Instance R_le : Le R := Rle.

(** The sum of [R] is the cuts' sum, along its path, not by unfolding. *)
Example Rplus_cut (x y : R) : x + y = plus (A := Cut) x y
  := ap10 (ap10 path_Rplus x) y.

Example Rle_refl_zero : (0 : R) ≤ 0 := inr idpath.

(** * 2. The structure, its parts, and the [Hint Cut] list *)

#[export] Instance R_archimedean_field `{ExcludedMiddle} `{Univalence}
  : IsArchimedeanField R
  := R_structure.

(** The substructures, as in Reals/Axioms: named once, at low priority,
    and reached by search only directly, not through a projection of
    the hierarchy. *)
#[export] Instance R_ordered_field `{ExcludedMiddle} `{Univalence}
  : IsOrderedField R | 100 := _.
#[export] Instance R_strict_ordered_ring `{ExcludedMiddle} `{Univalence}
  : IsStrictOrderedRing R | 100 := _.
#[export] Instance R_ordered_ring `{ExcludedMiddle} `{Univalence}
  : IsOrderedRing R | 100 := _.
#[export] Instance R_strict_order `{ExcludedMiddle} `{Univalence}
  : IsStrictOrder R | 100 := _.
#[export] Instance R_partial_order `{ExcludedMiddle} `{Univalence}
  : IsPartialOrder R | 100 := _.
#[export] Instance R_decfield `{ExcludedMiddle} `{Univalence}
  : IsDecField R | 100 := _.
#[export] Instance R_ring `{ExcludedMiddle} `{Univalence}
  : IsRing R | 100 := ordered_ring_ring.
#[export] Instance R_cring `{ExcludedMiddle} `{Univalence}
  : IsCommutativeRing R | 100
  := Build_IsCommutativeRing R _ _ _ _ _ R_ring cring_mult_comm.
#[export] Hint Cut [ _* (ordered_field_decfield | ordered_field_strict_ordered_ring
  | strict_ordered_ring_ordered_ring | strict_ordered_ring_strict_order
  | ordered_ring_ring | ordered_ring_partial_order | strict_order_mere
  | strict_order_irreflexive | strict_order_transitive | partial_order_preorder
  | partial_order_antisymmetric | decfield_cring | cring_ring | ring_plus_group
  | ring_mult_monoid)
  (R_ordered_field | R_strict_ordered_ring | R_ordered_ring | R_strict_order
  | R_partial_order | R_decfield | R_cring | R_ring) ] : typeclass_instances.

Section Parts.

  Context `{ExcludedMiddle} `{Univalence}.

  Definition R_plus_group : IsAbGroup (A := R) plus zero neg := ring_plus_group.
  Definition R_plus_monoid : IsMonoid (A := R) plus zero
    := group_monoid (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).
  Definition R_mult_monoid : IsMonoid (A := R) mult one := ring_mult_monoid.

End Parts.

(** The reals as a semiring, as in Reals/Axioms. *)
#[export] Instance issemiring_R `{ExcludedMiddle} `{Univalence} : IsSemiRing R
  := issemiring_isring.
#[export] Hint Cut [ _* semiring_plus_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Cut [ _* semiring_mult_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Extern 0 (IsCommutativeMonoid (A := R) plus zero) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 3. The laws of Raxioms.v *)

#[export] Instance R_ishset `{Univalence} : IsHSet R := ishset_cut.

#[export] Instance Rlt_ishprop : forall x y, IsHProp (Rlt x y)
  := fun x y => istrunc_equiv_istrunc _ (equiv_Rlt x y).

Section Laws.

  Context `{ExcludedMiddle} `{Univalence}.

  Definition Rplus_comm : forall x y : R, x + y = y + x
    := abgroup_comm (IsAbGroup := R_plus_group).
  Definition Rplus_assoc : forall x y z : R, x + (y + z) = (x + y) + z
    := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).
  Definition Rplus_0_l : forall x : R, 0 + x = x
    := monoid_unit_l (IsMonoid := R_plus_monoid).
  Definition Rplus_opp_l : forall x : R, - x + x = 0
    := group_inv_l (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).

  Definition Rmult_comm : forall x y : R, x * y = y * x
    := cring_mult_comm (IsCommutativeRing := R_cring).
  Definition Rmult_assoc : forall x y z : R, x * (y * z) = (x * y) * z
    := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_mult_monoid)).
  Definition Rmult_1_l : forall x : R, 1 * x = x
    := monoid_unit_l (IsMonoid := R_mult_monoid).

  Definition Rmult_plus_distr_l : forall x y z : R, x * (y + z) = x * y + x * z
    := ring_distr_l (IsRing := R_ring).

  Definition R1_neq_R0 : ~ ((1 : R) = 0)
    := decfield_nontrivial (IsDecField := R_decfield).
  Definition Rinv_0 : / (0 : R) = 0
    := decfield_inv_0 (IsDecField := R_decfield).
  Definition Rinv_l : forall x : R, x <> 0 -> x / x = 1
    := decfield_mult_inv (IsDecField := R_decfield).

  Definition Rlt_trans : Transitive (A:=R) (<)
    := strict_order_transitive (IsStrictOrder := R_strict_order).
  Definition Rlt_irrefl : Irreflexive (A:=R) (<)
    := strict_order_irreflexive (IsStrictOrder := R_strict_order).
  Definition Rlt_trichotomy : forall x y : R, (x < y) + (x = y) + (y < x)
    := ordered_field_trichotomy (IsOrderedField := R_ordered_field).

  Definition Rplus_lt_compat_l : forall x y z : R, y < z -> x + y < x + z
    := strict_ordered_ring_plus_lt_l.
  Definition Rmult_lt_compat_l : forall x y z : R, 0 < x -> y < z -> x * y < x * z
    := strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := R_strict_ordered_ring).

End Laws.

Fixpoint INR (n : nat) : R :=
  match n with
  | O => 0
  | S n' => 1 + INR n'
  end.

Example INR_two : INR 2 = 1 + (1 + 0) := idpath.

Lemma INR_of_nat (n : nat) : INR n = of_nat n.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap (plus 1) IH).
Qed.

Lemma INR_add `{ExcludedMiddle} `{Univalence} (n m : nat)
  : INR (n + m) = INR n + INR m.
Proof.
  induction n as [| n IH].
  - exact (Rplus_0_l _)^.
  - change (1 + INR (n + m) = (1 + INR n) + INR m). rewrite IH. exact (Rplus_assoc _ _ _).
Qed.

Lemma archimedes `{ExcludedMiddle} `{Univalence}
  : forall x : R, merely (sig (fun n : nat => x < INR n)).
Proof.
  intro x.
  refine (Trunc_rec _ (archimedean_field_archimedean x)). intros [n p].
  apply tr. exists n.
  exact (transport (fun w => x < w) (INR_of_nat n)^ p).
Qed.

(** * 4. Completeness *)

(** The predicates of Reals/Completeness, at [R]. *)
Notation is_upper_bound := (@is_upper_bound_pred R R_le).

Notation is_lub := (@is_lub_pred R R_le).

(** [bound] and [completeness] are universe polymorphic, as the axiom and
    the definition of Reals/Completeness were: monomorphic, they fixed the
    universe of every predicate given to them at one global level, and
    two statements that reached it by different routes, such as
    Measure/ContinuousDense's [tent_near] and [step_dense_lp], could not
    be used together. *)
#[universes(polymorphic)]
Definition bound (E : R -> HProp) : Type := merely {m : R & is_upper_bound E m}.

(** The tenth axiom of Reals/Completeness, a theorem here: the least
    upper bound of [cuts_model]. Opaque, so that the universes of its
    proof stay private: transparent, it took more than 300. *)
#[universes(polymorphic)]
Lemma completeness `{ExcludedMiddle} `{Univalence}
  : forall E : R -> HProp, bound E -> merely {x : R & E x} -> {m : R & is_lub E m}.
Proof.
  exact (transport (fun L : R -> R -> Type =>
                  forall E : R -> HProp,
                  merely {m : R & @is_upper_bound_pred R (@lt_or_eq R L) E m}
                  -> merely {x : R & E x} -> {m : R & @is_lub_pred R (@lt_or_eq R L) E m})
       path_Rlt (complete_field_lub (IsCompleteField := reals_complete cuts_model))).
Qed.

(** The predicate of being [0], and its least upper bound. *)
Definition is_zero `{Univalence} (x : R) : HProp := Build_HProp (x = 0).

Example is_lub_is_zero `{Univalence} : is_lub is_zero 0.
Proof.
  split.
  - intros x p. exact (inr p).
  - intros b Hb. exact (Hb 0 idpath).
Qed.

(** [cbn] and [simpl] do not unfold the operations to the cuts, as
    they could not unfold the axioms of Reals/Axioms: [half_pow n / 2]
    stays a quotient, which [linarith] reads. Not [Opaque], which would
    let unification expand [1] to its cut where [cfield_paths] matches
    [one]. *)
Arguments R0 : simpl never.
Arguments R1 : simpl never.
Arguments Rplus : simpl never.
Arguments Rmult : simpl never.
Arguments Ropp : simpl never.
Arguments Rinv {lem ua} _ : simpl never.

(** The kernel unfolds them last, as it could not unfold the axioms: in
    [1 + INR j] against [INR (S j)] it unfolds [INR], where unfolding
    [Rplus] first ran a [Qed] of Analysis/GeometricInterpolation out of
    memory. Unification keeps unfolding them when it must. *)
Strategy 1000 [R0 R1 Rplus Rmult Ropp Rinv].
