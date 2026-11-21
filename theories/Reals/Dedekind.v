(** The real numbers as the Dedekind cuts: the type [R] and its
    operations, under the names of Reals/Axioms, which re-exports this
    file with Reals/Structure (the hierarchy's instances at [R]) and
    Reals/Laws (the laws of Raxioms.v); Reals/Completeness re-exports
    them all and proves [completeness]. [R] is the type [Cut] of
    Numbers/Cuts, a definition, not an axiom; its zero, one, sum,
    product and negation are the cuts', opaque constants each with a
    path to the cut operation it stands for, and need nothing. Its
    strict order [Rlt] is the cuts' order wrapped in a record, so that
    [x < y] is not a truncation that [strip_truncations] strips. [Rle]
    is "[<] or [=]", as in Reals/Axioms. The inverse [Rinv], with
    [Rinv 0 = 0], and the classical structure [R_structure] it is read
    from take [ExcludedMiddle] and [Univalence] as instance arguments,
    with no global instance of either; the rest takes at most
    [Univalence], for the cuts' equality.

    The structure is in two layers (the owner's request of 2026-11-18,
    docs/process/decisions.md): constructive and classical, as
    Reals/Structure describes. Until 2026-11-19 that file, Reals/Laws
    and the completeness of Reals/Completeness were sections 2 to 4 of
    this one (known defect S2-21).

    This file was the first step of the foundation gap "The Dedekind
    cuts as the reals" of the concept map. Differences from the axioms
    of Reals/Axioms: [R] is monomorphic as there, but its universe is
    the one just above [Set], not a fresh universe; [R_ishset] needs
    only univalence; [Rlt_ishprop] needs nothing. [R] is opaque to
    instance search, so the cuts' own order [le_cut] is not found at
    [R]. The classical structure [R_structure] is opaque, as the axiom
    was: a failed unification over [R] does not reduce its decisions.
    The operations do not simplify under [cbn] and [simpl], and the
    kernel unfolds them last (the end of the file).

    Original. The construction is the HoTT Book's (first edition,
    section 11.2), cited for its statements by Numbers/Cuts and
    Numbers/CutsModel; nothing here is ported.

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Ring
  OrderedRing CompleteField LtOrEqOrderedRing.
From Quince.Numbers Require Import Rationals Cuts CutsOrder CutsRing CutsApart
  CutsMinMax CutsConstructiveField CutsModel.
Local Open Scope hierarchy_scope.

(** Every constant of this file is monomorphic, as the axioms of
    Reals/Axioms were. A universe parameter of an operation would be
    fixed by a section [Context] over [R] above [Set], where a lemma
    proved with the structure asks for [Set]. *)
Local Unset Universe Polymorphism.

(** * The type, the structure, and the operations *)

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
    the instances of Reals/Structure take their ring and order from the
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
