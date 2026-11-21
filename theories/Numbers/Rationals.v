(** The rationals as a set quotient: fractions with a positive
    denominator, their equivalence by cross-multiplication, [Q] as the
    kernel's quotient of the fractions by it, and the field operations
    other than the inverse descended to [Q] by [Quotient_rec2] and [Quotient_rec]. The ring
    laws are RationalsRing.v, the inverse and the decidable field
    RationalsField.v.

    Re-proved from Coq-HoTT Classes.implementations.field_of_fractions
    (the Frac module: the fraction record, its equivalence, the
    operations and their respect proofs) onto the Quince tower over
    Numbers/Int. Differences: upstream builds the fraction field of an
    arbitrary integral domain with decidable paths and a denominator
    that is nonzero; here the ring is the integers and the denominator
    is positive, so the inverse of a fraction has a positive
    denominator by choosing a sign; the respect proofs are ring
    identities closed by [cring_paths] through [int_eq_of_diff], and
    transitivity takes one cancellation.

    Contents:
    1. Fractions [Frac], a set
    2. The equivalence [frac_eq] and its [IsEquivRel]
    3. Operations on fractions and their respect proofs
    4. [Q] and its operations as instances; examples

    Layer: Numbers.

    Provenance: Coq-HoTT; module
    HoTT.Classes.implementations.field_of_fractions (module Frac: the fraction
    record, its equivalence, the operations and their respect proofs); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 560 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Ring CRingTactic.
From Quince.Numbers Require Import Int.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Fractions *)

Record Frac : Type0 := Build_Frac {
  frac_num : Int ;
  frac_den : Int ;
  frac_den_pos : int_pos frac_den }.

Definition issig_frac : { n : Int & { d : Int & int_pos d } } <~> Frac := ltac:(issig).

Global Instance ishset_frac : IsHSet Frac := istrunc_equiv_istrunc _ issig_frac.

Definition frac_den_ne_zero (q : Frac) : frac_den q <> 0
  := int_pos_ne_zero _ (frac_den_pos q).

(** * 2. The equivalence *)

Definition frac_eq (q r : Frac) : Type0
  := frac_num q * frac_den r = frac_num r * frac_den q.

(** Two integers are equal when their difference is a multiple of a
    difference known to vanish. Used with [cring_paths] for the
    difference identity. *)
Lemma int_eq_of_diff (l r a b c : Int) (e : a = b) (h : l - r = c * (a - b)) : l = r.
Proof.
  destruct e.
  refine (_ @ ap (fun w => w + r) h @ _); cring_paths.
Qed.

Global Instance isequivrel_frac_eq : IsEquivRel frac_eq.
Proof.
  constructor.
  - intros q r; exact _.
  - intro q; reflexivity.
  - intros q r e; exact e^.
  - intros q r s e e'. unfold frac_eq in *.
    apply (intdom_mult_cancel_l (frac_den r) _ _ (frac_den_ne_zero r)).
    refine (_ @ ap (fun w => w * frac_den s) e @ _
              @ ap (fun w => frac_den q * w) e' @ _); cring_paths.
Qed.

(** * 3. Operations on fractions *)

Definition frac_plus (q r : Frac) : Frac
  := Build_Frac (frac_num q * frac_den r + frac_num r * frac_den q)
       (frac_den q * frac_den r)
       (int_pos_mul _ _ (frac_den_pos q) (frac_den_pos r)).

Definition frac_mult (q r : Frac) : Frac
  := Build_Frac (frac_num q * frac_num r) (frac_den q * frac_den r)
       (int_pos_mul _ _ (frac_den_pos q) (frac_den_pos r)).

Definition frac_neg (q : Frac) : Frac
  := Build_Frac (- frac_num q) (frac_den q) (frac_den_pos q).

Definition frac_zero : Frac := Build_Frac 0 1 tt.
Definition frac_one : Frac := Build_Frac 1 1 tt.

(** Reduce a goal about fractions to a path between integer ring
    expressions. *)
Ltac frac_simpl :=
  unfold frac_eq; cbn [frac_num frac_den frac_plus frac_mult frac_neg frac_zero frac_one].

Lemma frac_plus_respect_l (q q' r : Frac) (e : frac_eq q q')
  : frac_eq (frac_plus q r) (frac_plus q' r).
Proof.
  frac_simpl. refine (int_eq_of_diff _ _ _ _ (frac_den r * frac_den r) e _). cring_paths.
Qed.

Lemma frac_plus_respect_r (q r r' : Frac) (e : frac_eq r r')
  : frac_eq (frac_plus q r) (frac_plus q r').
Proof.
  frac_simpl. refine (int_eq_of_diff _ _ _ _ (frac_den q * frac_den q) e _). cring_paths.
Qed.

Lemma frac_mult_respect_l (q q' r : Frac) (e : frac_eq q q')
  : frac_eq (frac_mult q r) (frac_mult q' r).
Proof.
  frac_simpl. refine (int_eq_of_diff _ _ _ _ (frac_num r * frac_den r) e _). cring_paths.
Qed.

Lemma frac_mult_respect_r (q r r' : Frac) (e : frac_eq r r')
  : frac_eq (frac_mult q r) (frac_mult q r').
Proof.
  frac_simpl. refine (int_eq_of_diff _ _ _ _ (frac_num q * frac_den q) e _). cring_paths.
Qed.

Lemma frac_neg_respect (q q' : Frac) (e : frac_eq q q')
  : frac_eq (frac_neg q) (frac_neg q').
Proof.
  frac_simpl. refine (int_eq_of_diff _ _ _ _ (- (1 : Int)) e _). cring_paths.
Qed.

(** * 4. The rationals *)

Definition Q : Type0 := Quotient frac_eq.
Bind Scope hierarchy_scope with Q.

Global Instance ishset_Q : IsHSet Q := ishset_quotient frac_eq.

Definition of_frac : Frac -> Q := class_of frac_eq.

(** The rational [n / d] for a positive [d]. *)
Definition frac (n d : Int) (p : int_pos d) : Q := of_frac (Build_Frac n d p).

Global Instance plus_Q : Plus Q
  := Quotient_rec2 frac_eq Q (fun q r => of_frac (frac_plus q r))
       (fun q q' r e => qglue (frac_plus_respect_l q q' r e))
       (fun q r r' e => qglue (frac_plus_respect_r q r r' e)).

Global Instance mult_Q : Mult Q
  := Quotient_rec2 frac_eq Q (fun q r => of_frac (frac_mult q r))
       (fun q q' r e => qglue (frac_mult_respect_l q q' r e))
       (fun q r r' e => qglue (frac_mult_respect_r q r r' e)).

Global Instance neg_Q : Neg Q
  := Quotient_rec frac_eq Q (fun q => of_frac (frac_neg q))
       (fun q q' e => qglue (frac_neg_respect q q' e)).

Global Instance zero_Q : Zero Q := of_frac frac_zero.
Global Instance one_Q : One Q := of_frac frac_one.

(** The operations compute on classes; the paths are cross-multiplications
    that compute to the same integer. *)
Example Q_half_plus_third : frac 1 2 tt + frac 1 3 tt = frac 5%int 6%int tt
  := qglue (a := frac_plus (Build_Frac 1 2 tt) (Build_Frac 1 3 tt))
       (b := Build_Frac 5%int 6%int tt) idpath.
Example Q_half_times_third : frac 1 2 tt * frac 1 3 tt = frac 1 6%int tt
  := qglue (a := frac_mult (Build_Frac 1 2 tt) (Build_Frac 1 3 tt))
       (b := Build_Frac 1 6%int tt) idpath.
Example Q_neg_half : - frac 1 2 tt = frac (- (1 : Int)) 2 tt := idpath.
Example Q_two_quarters : frac 2 4 tt = frac 1 2 tt
  := qglue (a := Build_Frac 2 4 tt) (b := Build_Frac 1 2 tt) idpath.
