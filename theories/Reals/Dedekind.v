(** The real numbers as the Dedekind cuts, under the names of
    Reals/Axioms and Reals/Completeness, which re-export this file. [R]
    is the type [Cut] of Numbers/Cuts, a definition, not an axiom; its
    zero, one, sum, product and negation are the cuts', opaque constants
    each with a path to the cut operation it stands for, and need
    nothing. Its strict order [Rlt] is the cuts' order wrapped in a
    record (section 1), so that [x < y] is not a truncation that
    [strip_truncations] strips. [Rle] is "[<] or [=]", as in
    Reals/Axioms.

    The structure is in two layers (the owner's request of 2026-11-18,
    docs/process/decisions.md). Constructive: the commutative ring, the
    strict order, the ordered and strictly ordered ring (through
    Hierarchy/LtOrEqOrderedRing), [R1_neq_R0], the ring and strict-order
    laws, [INR_add], [archimedes], [Rmult_pos_apart] and [Rpos_inverse]
    take at most [Univalence], for the cuts' equality, and the strict
    order's laws nothing. Classical: the
    inverse with [Rinv 0 = 0], the decidable field, the ordered field
    with its trichotomy, the Archimedean field [R_archimedean_field] and
    [completeness] take [ExcludedMiddle] and [Univalence], as instance
    arguments, with no global instance of either. The classical
    instances are built over the constructive ones, so the ring reached
    through any of them is the same.

    This file was the first step of the foundation gap "The Dedekind
    cuts as the reals" of the concept map: it gives every name that
    Reals/Axioms and Reals/Completeness declared, with the same
    statements up to the two hypotheses. Differences from the axioms:
    [R] is monomorphic as there, but its universe is the one just
    above [Set], not a fresh universe (section 1); [R_ishset] needs
    only univalence; [Rlt_ishprop] needs nothing. [R] is opaque to
    instance search, so the cuts' own order [le_cut] is not found at
    [R]. The classical structure [R_structure] is opaque, as the axiom
    was: a failed unification over [R] does not reduce its decisions.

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
  OrderedRing OrderedField CompleteField LtOrEqOrderedRing.
From Quince.Numbers Require Import Rationals Cuts CutsOrder CutsOrderAlg CutsRing CutsApart
  CutsMinMax CutsApartRing CutsConstructiveField CutsField CutsModel.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms were. A universe parameter of an operation would be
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

(** ** The constructive structure *)

(** The cuts' commutative ring, read at the operations of [R]: it takes
    univalence, for the cuts' equality, and no excluded middle. *)
Definition R_cut_cring `{Univalence}
  : @IsCommutativeRing R R_cut_plus R_cut_mult R_cut0 R_cut1 R_cut_opp
  := iscommutativering_cut.

(** Carried along the path of the operations; opaque, as the structure
    below is, so the instances built on it share one ring. *)
Lemma R_cring_proof `{Univalence} : @IsCommutativeRing R Rplus Rmult R0 R1 Ropp.
Proof.
  exact (transport (fun ops : R_operations_type =>
           @IsCommutativeRing R (fst (fst (fst (fst ops)))) (snd (fst (fst (fst ops))))
             (snd (fst (fst ops))) (snd (fst ops)) (snd ops))
         R_operations.2^ R_cut_cring).
Qed.

(** The cuts' strictly ordered ring under "[<] or [=]", from their
    constructive ordered field (Hierarchy/LtOrEqOrderedRing), with no
    excluded middle. *)
Definition R_cut_strict_ordered_ring `{Univalence}
  : @IsStrictOrderedRing R R_cut_plus R_cut_mult R_cut0 R_cut1 R_cut_opp
      (@lt_or_eq R R_cut_lt) R_cut_lt
  := isstrictorderedring_lt_or_eq (A := Cut).

Lemma R_strict_ordered_ring_proof `{Univalence}
  : @IsStrictOrderedRing R Rplus Rmult R0 R1 Ropp (@lt_or_eq R Rlt) Rlt.
Proof.
  refine (transport (fun L : R -> R -> Type =>
            @IsStrictOrderedRing R Rplus Rmult R0 R1 Ropp (@lt_or_eq R L) L) path_Rlt _).
  exact (transport (fun ops : R_operations_type =>
           @IsStrictOrderedRing R (fst (fst (fst (fst ops)))) (snd (fst (fst (fst ops))))
             (snd (fst (fst ops))) (snd (fst ops)) (snd ops) (@lt_or_eq R R_cut_lt) R_cut_lt)
         R_operations.2^ R_cut_strict_ordered_ring).
Qed.

(** ** The classical structure *)

(** The cuts' structure carried along the path of the operations, then
    along [path_Rlt]; the inverse stays the cuts', which takes excluded
    middle. Only its inverse, its decisions and its trichotomy are used:
    the instances of section 2 take their ring and order from the
    constructive structure above. *)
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

(** The same structure, opaque, as the axiom it replaces was: its proofs
    and decisions do not unfold, so a unification that fails over [R]
    fails at once instead of reducing a decision of the order through
    the cuts. *)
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

#[export] Instance R_ishset `{Univalence} : IsHSet R := ishset_cut.

#[export] Instance Rlt_ishprop : forall x y, IsHProp (Rlt x y)
  := fun x y => istrunc_equiv_istrunc _ (equiv_Rlt x y).

(** [Rle] is a proposition, since [Rlt x y] and [x = y] are disjoint
    propositions; here rather than in Reals/Derived, so that every file
    finds this instance and none reaches it through the classical
    structure. *)
#[export] Instance Rle_ishprop `{Univalence} : forall x y, IsHProp (Rle x y).
Proof.
  intros x y.
  apply hprop_allpath. intros [p1 | e1] [p2 | e2].
  - apply ap. apply path_ishprop.
  - destruct e2. exact (Empty_rec (cut_lt_irrefl x (Rlt_cut p1))).
  - destruct e1. exact (Empty_rec (cut_lt_irrefl x (Rlt_cut p2))).
  - apply ap. apply path_ishprop.
Defined. (* data: an instance whose fields are computed with *)

(** * 2. The structure, its parts, and the [Hint Cut] list *)

(** The strict order of the cuts, which needs nothing. *)
Definition R_strict_order_cut : IsStrictOrder R.
Proof.
  snapply Build_IsStrictOrder.
  - exact Rlt_ishprop.
  - intros x [l]. exact (cut_lt_irrefl x l).
  - intros x y z [l] [m]. exact (Build_Rlt (cut_lt_trans x y z l m)).
Defined. (* data: an instance whose fields are computed with *)

(** The instances, each named once, at low priority, and reached by
    search only directly, not through a projection of the hierarchy.
    Each unfolds to a projection of the one above it, as on the axioms
    of Reals/Axioms, so that unification can solve an instance of a
    lemma stated over a larger structure: [R_ring] unfolds to
    [ordered_ring_ring R_ordered_ring], for instance. The chain is
    constructive up to [R_strict_ordered_ring], which takes univalence
    and no excluded middle, built from [R_cring_proof],
    [R_strict_order_cut] and [R_strict_ordered_ring_proof]; the
    classical [R_archimedean_field] is built over it, and
    [R_ordered_field] and [R_decfield] are its projections. *)
#[export] Instance R_strict_ordered_ring `{Univalence} : IsStrictOrderedRing R | 100.
Proof.
  pose (s := R_strict_ordered_ring_proof).
  snapply Build_IsStrictOrderedRing.
  - snapply Build_IsOrderedRing.
    + exact (cring_ring (IsCommutativeRing := R_cring_proof)).
    + exact (ispartialorder_lt_or_eq (A := R) (IsStrictOrder0 := R_strict_order_cut)).
    + exact (ordered_ring_plus_le_l (IsOrderedRing := strict_ordered_ring_ordered_ring)).
    + exact (ordered_ring_zero_le_one (IsOrderedRing := strict_ordered_ring_ordered_ring)).
    + exact (ordered_ring_mult_nonneg (IsOrderedRing := strict_ordered_ring_ordered_ring)).
  - exact R_strict_order_cut.
  - exact (strict_ordered_ring_lt_iff (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_zero_lt_one (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := s)).
  - exact (strict_ordered_ring_mult_lt_r (IsStrictOrderedRing := s)).
Defined. (* data: an instance whose fields are computed with *)
#[export] Instance R_ordered_ring `{Univalence} : IsOrderedRing R | 100
  := strict_ordered_ring_ordered_ring (IsStrictOrderedRing := R_strict_ordered_ring).
#[export] Instance R_strict_order `{Univalence} : IsStrictOrder R | 100
  := strict_ordered_ring_strict_order (IsStrictOrderedRing := R_strict_ordered_ring).
#[export] Instance R_partial_order `{Univalence} : IsPartialOrder R | 100
  := ordered_ring_partial_order (IsOrderedRing := R_ordered_ring).
#[export] Instance R_ring `{Univalence} : IsRing R | 100
  := ordered_ring_ring (IsOrderedRing := R_ordered_ring).
#[export] Instance R_cring `{Univalence} : IsCommutativeRing R | 100
  := Build_IsCommutativeRing R _ _ _ _ _ R_ring
       (cring_mult_comm (IsCommutativeRing := R_cring_proof)).

Definition R1_neq_R0 `{Univalence} : ~ ((1 : R) = 0)
  := fun p => irreflexivity (0 : R)
       (transport (fun w : R => 0 < w) p strict_ordered_ring_zero_lt_one).

(** The classical instances: the decidable field over [R_cring], the
    ordered field over it and [R_strict_ordered_ring], and the
    Archimedean field over that; the inverse's laws, the trichotomy and
    the Archimedean property are [R_structure]'s. *)
#[export] Instance R_archimedean_field `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsArchimedeanField R.
Proof.
  pose (f := archimedean_field_ordered_field (IsArchimedeanField := @R_structure lem ua)).
  pose (d := ordered_field_decfield (IsOrderedField := f)).
  snapply Build_IsArchimedeanField.
  - snapply Build_IsOrderedField.
    + snapply Build_IsDecField.
      * exact R_cring.
      * exact R1_neq_R0.
      * exact (decfield_inv_0 (IsDecField := d)).
      * exact (decfield_mult_inv (IsDecField := d)).
    + exact R_strict_ordered_ring.
    + exact (ordered_field_trichotomy (IsOrderedField := f)).
  - exact (archimedean_field_archimedean (IsArchimedeanField := @R_structure lem ua)).
Defined. (* data: an instance whose fields are computed with *)
#[export] Instance R_ordered_field `{ExcludedMiddle} `{Univalence}
  : IsOrderedField R | 100 := archimedean_field_ordered_field.
#[export] Instance R_decfield `{ExcludedMiddle} `{Univalence}
  : IsDecField R | 100 := ordered_field_decfield.

#[export] Hint Cut [ _* (ordered_field_decfield | ordered_field_strict_ordered_ring
  | strict_ordered_ring_ordered_ring | strict_ordered_ring_strict_order
  | ordered_ring_ring | ordered_ring_partial_order | strict_order_mere
  | strict_order_irreflexive | strict_order_transitive | partial_order_preorder
  | partial_order_antisymmetric | decfield_cring | cring_ring | ring_plus_group
  | ring_mult_monoid)
  (R_ordered_field | R_strict_ordered_ring | R_ordered_ring | R_strict_order
  | R_partial_order | R_decfield | R_cring | R_ring) ] : typeclass_instances.

(** The classical structure is reached only directly: through
    [archimedean_field_ordered_field], a search for the strictly ordered
    ring or one of its parts with an [ExcludedMiddle] in context found
    [R_archimedean_field] first, and the lemma took excluded middle
    without needing it (piece 1 of the constructive route, 2026-11-19). *)
#[export] Hint Cut [ _* archimedean_field_ordered_field R_archimedean_field ]
  : typeclass_instances.

(** Instances, so that a search for them does not reach the classical
    structure, which the [Hint Cut] above forbids. *)
#[export] Instance R_plus_group `{Univalence} : IsAbGroup (A := R) plus zero neg | 100
  := ring_plus_group.
#[export] Instance R_plus_group_group `{Univalence} : IsGroup (A := R) plus zero neg | 100
  := abgroup_group (IsAbGroup := R_plus_group).
#[export] Instance R_plus_monoid `{Univalence} : IsMonoid (A := R) plus zero | 100
  := group_monoid (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).
#[export] Instance R_mult_monoid `{Univalence} : IsMonoid (A := R) mult one | 100
  := ring_mult_monoid.
#[export] Instance R_le_reflexive `{Univalence} : Reflexive (A := R) le | 100
  := preorder_reflexive (IsPreOrder := partial_order_preorder (IsPartialOrder := R_partial_order)).
#[export] Instance R_le_transitive `{Univalence} : Transitive (A := R) le | 100
  := preorder_transitive (IsPreOrder := partial_order_preorder (IsPartialOrder := R_partial_order)).
#[export] Instance R_le_antisymmetric `{Univalence} : AntiSymmetric (A := R) le | 100
  := partial_order_antisymmetric (IsPartialOrder := R_partial_order).
#[export] Instance R_lt_transitive : Transitive (A := R) lt | 100
  := strict_order_transitive (IsStrictOrder := R_strict_order_cut).
#[export] Instance R_lt_irreflexive : Irreflexive (A := R) lt | 100
  := strict_order_irreflexive (IsStrictOrder := R_strict_order_cut).

(** The reals as a semiring. *)
#[export] Instance issemiring_R `{Univalence} : IsSemiRing R
  := issemiring_isring.
#[export] Hint Cut [ _* semiring_plus_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Cut [ _* semiring_mult_monoid issemiring_R ] : typeclass_instances.
#[export] Hint Extern 0 (IsCommutativeMonoid (A := R) plus zero) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 3. The laws of Raxioms.v *)

(** Each takes univalence where the cuts' equality needs it, and
    excluded middle only for the inverse and trichotomy. *)
Definition Rplus_comm `{Univalence} : forall x y : R, x + y = y + x
  := abgroup_comm (IsAbGroup := R_plus_group).
Definition Rplus_assoc `{Univalence} : forall x y z : R, x + (y + z) = (x + y) + z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_plus_monoid)).
Definition Rplus_0_l `{Univalence} : forall x : R, 0 + x = x
  := monoid_unit_l (IsMonoid := R_plus_monoid).
Definition Rplus_opp_l `{Univalence} : forall x : R, - x + x = 0
  := group_inv_l (IsGroup := abgroup_group (IsAbGroup := R_plus_group)).

Definition Rmult_comm `{Univalence} : forall x y : R, x * y = y * x
  := cring_mult_comm (IsCommutativeRing := R_cring).
Definition Rmult_assoc `{Univalence} : forall x y z : R, x * (y * z) = (x * y) * z
  := sg_assoc (IsSemiGroup := monoid_semigroup (IsMonoid := R_mult_monoid)).
Definition Rmult_1_l `{Univalence} : forall x : R, 1 * x = x
  := monoid_unit_l (IsMonoid := R_mult_monoid).

Definition Rmult_plus_distr_l `{Univalence} : forall x y z : R, x * (y + z) = x * y + x * z
  := ring_distr_l (IsRing := R_ring).

Definition Rinv_0 `{ExcludedMiddle} `{Univalence} : / (0 : R) = 0
  := decfield_inv_0 (IsDecField := R_decfield).
Definition Rinv_l `{ExcludedMiddle} `{Univalence} : forall x : R, x <> 0 -> x / x = 1
  := decfield_mult_inv (IsDecField := R_decfield).

Definition Rlt_trans : Transitive (A:=R) (<)
  := strict_order_transitive (IsStrictOrder := R_strict_order_cut).
Definition Rlt_irrefl : Irreflexive (A:=R) (<)
  := strict_order_irreflexive (IsStrictOrder := R_strict_order_cut).
Definition Rlt_trichotomy `{ExcludedMiddle} `{Univalence}
  : forall x y : R, (x < y) + (x = y) + (y < x)
  := ordered_field_trichotomy (IsOrderedField := R_ordered_field).

Definition Rplus_lt_compat_l `{Univalence} : forall x y z : R, y < z -> x + y < x + z
  := strict_ordered_ring_plus_lt_l.
Definition Rmult_lt_compat_l `{Univalence}
  : forall x y z : R, 0 < x -> y < z -> x * y < x * z
  := strict_ordered_ring_mult_lt_l (IsStrictOrderedRing := R_strict_ordered_ring).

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

Lemma INR_add `{Univalence} (n m : nat) : INR (n + m) = INR n + INR m.
Proof.
  induction n as [| n IH].
  - exact (Rplus_0_l _)^.
  - change (1 + INR (n + m) = (1 + INR n) + INR m). rewrite IH. exact (Rplus_assoc _ _ _).
Qed.

(** The Archimedean property is the cuts' (Numbers/CutsOrderAlg), with
    no excluded middle: [INR n] is [of_nat n] at [R], which is the cuts'
    [of_nat n] along the operations' path, which is the cut of the
    rational [n] (Numbers/CutsRing's [of_nat_cut]). *)
Lemma archimedes `{Univalence} : forall x : R, merely (sig (fun n : nat => x < INR n)).
Proof.
  intro x.
  refine (Trunc_functor (-1) _ (cut_archimedean x)). intros [n p].
  exists n. refine (transport (fun w => x < w) (INR_of_nat n)^ _).
  refine (transport (fun w : R => x < w)
            (ap (fun ops : R_operations_type =>
                   @of_nat R (fst (fst (fst (fst ops)))) (snd (fst (fst ops))) (snd (fst ops)) n)
                R_operations.2)^ _).
  refine (transport (fun w : R => x < w) (of_nat_cut n)^ _).
  exact (Build_Rlt p).
Qed.

(** A positive product puts its first factor on one side of zero: the
    cuts' [cut_mult_pos_apart] (Numbers/CutsApartRing, the first half of
    the HoTT Book's Theorem 11.2.4), with no excluded middle. *)
Lemma Rmult_pos_apart (x y : R) : 0 < x * y -> (x < 0) + (0 < x).
Proof.
  intro h. pose proof (Rlt_cut h) as h'.
  change (R_cut_lt R0 (Rmult x y)) in h'. rewrite path_R0, path_Rmult in h'.
  destruct (cut_mult_pos_apart x y h') as [n | p]; [left | right]; apply Build_Rlt;
    change (R_cut_lt x R0) || change (R_cut_lt R0 x); rewrite path_R0; [exact n | exact p].
Qed.

(** A positive real has an inverse: the cuts' reciprocal of an element
    apart from zero (Numbers/CutsConstructiveField), with no excluded
    middle, unlike [Rinv], which is total. *)
Lemma Rpos_inverse `{Univalence} (x : R) : 0 < x -> {w : R & x * w = 1}.
Proof.
  intro h. pose proof (Rlt_cut h) as h'. change (R_cut_lt R0 x) in h'. rewrite path_R0 in h'.
  exists (cut_recip x (inr h')).
  change (Rmult x (cut_recip x (inr h')) = R1). rewrite path_Rmult, path_R1.
  exact (cut_mult_recip x (inr h')).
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

(** Completeness, an axiom of Reals/Completeness until 2026-11-18, a
    theorem here: the least upper bound of [cuts_model]. Opaque, so that the universes of its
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
