(** The rationals as a decidable field: decidable paths on [Q] through
    a Boolean equality test descended from the fractions, the inverse
    by the sign of the numerator, and the instance [isdecfield_Q]; under
    Funext, [Q] is a field and an integral domain by the hierarchy's
    general results.

    Re-proved from Coq-HoTT Classes.implementations.field_of_fractions
    (the FracField module: F_dec, Fdec_rec, F_field) onto the Quince
    tower over Numbers/RationalsRing. Differences: upstream decides
    paths on the quotient by univalence, through [classes_eq_related]
    of HoTT.HIT.quotient (FracField's [dec_class]); here a Boolean
    test descended by [Quotient_rec2] decides them with no axiom, and
    recovering the equivalence from a path uses only the test's
    reflexivity. The inverse keeps the denominator
    positive by negating both parts of a fraction with a negative
    numerator.

    Contents:
    1. The Boolean equality test and decidable paths
    2. The inverse
    3. The decidable field; a field and an integral domain under Funext

    Layer: Numbers.

    Provenance: Coq-HoTT; module
    HoTT.Classes.implementations.field_of_fractions (FracField); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 560 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Ring Field
  CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsRing.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** * 1. Decidable paths *)

Definition frac_eqb (q r : Frac) : Bool
  := match dec (frac_eq q r) with inl _ => true | inr _ => false end.

Lemma frac_eqb_iff {q r q' r' : Frac}
  (f : frac_eq q r -> frac_eq q' r') (g : frac_eq q' r' -> frac_eq q r)
  : frac_eqb q r = frac_eqb q' r'.
Proof.
  unfold frac_eqb.
  destruct (dec (frac_eq q r)) as [e | ne], (dec (frac_eq q' r')) as [e' | ne'].
  - reflexivity.
  - elim (ne' (f e)).
  - elim (ne (g e')).
  - reflexivity.
Qed.

Lemma frac_eqb_true (q r : Frac) (e : frac_eq q r) : frac_eqb q r = true.
Proof.
  unfold frac_eqb. destruct (dec (frac_eq q r)) as [_ | ne].
  - reflexivity.
  - elim (ne e).
Qed.

Definition Q_eqb : Q -> Q -> Bool
  := Quotient_rec2 frac_eq Bool frac_eqb
       (fun q q' r e => frac_eqb_iff (transitivity (symmetry _ _ e)) (transitivity e))
       (fun q r r' e => frac_eqb_iff (fun e' => transitivity e' e)
                          (fun e' => transitivity e' (symmetry _ _ e))).

Example Q_eqb_half : Q_eqb (frac 1 2 tt) (frac 2 4 tt) = true := idpath.
Example Q_eqb_third : Q_eqb (frac 1 2 tt) (frac 1 3 tt) = false := idpath.

Lemma Q_eqb_refl : forall x : Q, Q_eqb x x = true.
Proof.
  srapply Quotient_ind_hprop; intro q. change (frac_eqb q q = true).
  unfold frac_eqb. destruct (dec (frac_eq q q)) as [_ | ne].
  - reflexivity.
  - elim (ne (reflexivity q)).
Qed.

Definition Q_eqb_paths {x y : Q} (p : x = y) : Q_eqb x y = true
  := transport (fun z => Q_eqb x z = true) p (Q_eqb_refl x).

(** Equal classes come from equivalent fractions, with no univalence:
    the test is reflexive and computes on classes. *)
Lemma frac_eq_of_paths {q r : Frac} (p : of_frac q = of_frac r) : frac_eq q r.
Proof.
  assert (h : frac_eqb q r = true) by exact (Q_eqb_paths p).
  unfold frac_eqb in h. destruct (dec (frac_eq q r)) as [e | ne].
  - exact e.
  - elim (false_ne_true h).
Qed.

Local Instance ishprop_Q_eq_or_eqb_false (x y : Q)
  : IsHProp ((x = y) + (Q_eqb x y = false)).
Proof.
  apply ishprop_sum; try exact _.
  intros p h. exact (true_ne_false ((Q_eqb_paths p)^ @ h)).
Qed.

Lemma Q_eq_or_eqb_false : forall x y : Q, (x = y) + (Q_eqb x y = false).
Proof.
  srapply Quotient_ind2_hprop; intros q r.
  change ((of_frac q = of_frac r) + (frac_eqb q r = false)).
  unfold frac_eqb. destruct (dec (frac_eq q r)) as [e | ne].
  - exact (inl (qglue e)).
  - exact (inr idpath).
Qed.

Global Instance decidablepaths_Q : DecidablePaths Q.
Proof.
  intros x y. destruct (Q_eq_or_eqb_false x y) as [p | h].
  - exact (inl p).
  - exact (inr (fun p => true_ne_false ((Q_eqb_paths p)^ @ h))).
Defined. (* data: an instance whose fields are computed with *)

Lemma Q_paths_of_eqb (x y : Q) (e : Q_eqb x y = true) : x = y.
Proof.
  destruct (Q_eq_or_eqb_false x y) as [p | h].
  - exact p.
  - elim (true_ne_false (e^ @ h)).
Qed.

Lemma Q_one_ne_zero : (1 : Q) <> 0.
Proof.
  intro p.
  exact (int_pos_ne_zero one tt ((int_mul_1_l one)^ @ frac_eq_of_paths p @ int_mul_0_l one)).
Qed.

(** * 2. The inverse *)

Definition frac_inv (q : Frac) : Frac
  := match int_sign_cases (frac_num q) with
     | inl (inl p) => Build_Frac (frac_den q) (frac_num q) p
     | inl (inr _) => frac_zero
     | inr p => Build_Frac (- frac_den q) (- frac_num q) p
     end.

(** No integer is positive together with its negation. *)
Lemma int_pos_not_neg (x : Int) (p : int_pos x) (n : int_pos (- x)) : Empty.
Proof. destruct x; [exact p | exact p | exact n]. Qed.

(** Equivalent fractions have numerators of the same sign, so the
    inverse respects the equivalence; the six mixed cases are
    contradictions by positivity. *)
Lemma frac_inv_respect (q r : Frac) (e : frac_eq q r) : frac_eq (frac_inv q) (frac_inv r).
Proof.
  destruct q as [n d p], r as [m k pk]. unfold frac_eq in e; cbn [frac_num frac_den] in e.
  unfold frac_inv; cbn [frac_num frac_den].
  destruct (int_sign_cases n) as [[pn | zn] | nn], (int_sign_cases m) as [[pm | zm] | nm];
    frac_simpl.
  - refine (int_eq_of_diff _ _ _ _ (- (1 : Int)) e _); cring_paths.
  - elim (int_pos_ne_zero _ (int_pos_mul n k pn pk) (e @ ap (fun w => w * d) zm @ int_mul_0_l d)).
  - elim (int_pos_not_neg (n * k) (int_pos_mul n k pn pk)
            (transport int_pos (int_mul_neg_l m d @ ap neg e^) (int_pos_mul (- m) d nm p))).
  - elim (int_pos_ne_zero _ (int_pos_mul m d pm p) (e^ @ ap (fun w => w * k) zn @ int_mul_0_l k)).
  - reflexivity.
  - elim (int_neg_pos_ne_zero (m * d) (transport int_pos (int_mul_neg_l m d) (int_pos_mul (- m) d nm p))
            (e^ @ ap (fun w => w * k) zn @ int_mul_0_l k)).
  - elim (int_pos_not_neg (m * d) (int_pos_mul m d pm p)
            (transport int_pos (int_mul_neg_l n k @ ap neg e) (int_pos_mul (- n) k nn pk))).
  - elim (int_neg_pos_ne_zero (n * k) (transport int_pos (int_mul_neg_l n k) (int_pos_mul (- n) k nn pk))
            (e @ ap (fun w => w * d) zm @ int_mul_0_l d)).
  - refine (int_eq_of_diff _ _ _ _ (- (1 : Int)) e _); cring_paths.
Qed.

Global Instance inv_Q : Inv Q
  := Quotient_rec frac_eq Q (fun q => of_frac (frac_inv q))
       (fun q r e => qglue (frac_inv_respect q r e)).

Example Q_inv_two_thirds : / frac 2 3 tt = frac 3 2 tt := idpath.
Example Q_inv_neg_two_thirds : / frac (- (2 : Int)) 3 tt = frac (- (3 : Int)) 2 tt := idpath.
Example Q_inv_zero : / (0 : Q) = 0 := idpath.

(** * 3. The decidable field *)

Lemma frac_mult_inv (q : Frac)
  : frac_eq (frac_mult q (frac_inv q)) frac_one + frac_eq q frac_zero.
Proof.
  destruct q as [n d p]. unfold frac_inv; cbn [frac_num frac_den].
  destruct (int_sign_cases n) as [[pn | zn] | nn]; frac_simpl.
  - left. cring_paths.
  - right. refine (ap (fun w => w * one) zn @ _). cring_paths.
  - left. cring_paths.
Qed.

Lemma Q_mult_inv_cases : forall x : Q, merely ((x / x = 1) + (x = 0)).
Proof.
  srapply Quotient_ind_hprop; intro q. apply tr.
  destruct (frac_mult_inv q) as [e | e].
  - exact (inl (qglue e)).
  - exact (inr (qglue e)).
Qed.

Lemma Q_mult_inv (x : Q) (ne : x <> 0) : x / x = 1.
Proof.
  refine (Trunc_rec _ (Q_mult_inv_cases x)). intros [e | e].
  - exact e.
  - elim (ne e).
Qed.

Global Instance isdecfield_Q : IsDecField Q.
Proof.
  constructor.
  - exact _.
  - exact Q_one_ne_zero.
  - reflexivity.
  - exact Q_mult_inv.
Qed.

Example Q_two_thirds_inv : frac 2 3 tt / frac 2 3 tt = 1.
Proof. apply qglue. reflexivity. Qed.

(** Under Funext the general results of Hierarchy/Field apply: a
    decidable field with decidable paths is a field for the apartness
    [x <> y] and an integral domain. *)
Definition isfield_Q `{Funext} : @IsField Q _ _ _ _ _ apart_decidable recip_of_inv
  := isfield_isdecfield.

Definition isintegraldomain_Q `{Funext} : IsIntegralDomain Q
  := isintegraldomain_isdecfield.
