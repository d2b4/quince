(** The field of fractions of an integral domain with decidable paths,
    as its localisation at the nonzero elements: the nonzero elements
    form a multiplicative subset; two fractions are identified exactly
    when they cross-multiply to the same element; paths in the
    localisation are decidable; the inverse sends [a / s] to [s / a],
    and [0] to [0]; and the localisation is a decidable field.

    Re-proved from Coq-HoTT Classes.implementations.field_of_fractions
    (modules [Frac] and [FracField]: [equiv], [equiv_dec], [dec_rec],
    [dec_recip_respect], [classes_eq_related], [dec_recip_0],
    [dec_recip_nonzero], [F_field], [dec_class], [F_dec]; the module
    names no author) onto the Quince tower. Differences: upstream
    builds its own fractions with a denominator [d <> 0] and its own
    quotient by cross-multiplication; here the field of fractions is
    the localisation of [Algebra/Localization] at [fun x => x <> 0],
    whose identification of fractions carries a nonzero factor, which
    an integral domain cancels ([fraction_eq_cross]). Its ring laws are
    [Algebra/LocalizationRing]'s. Upstream decides paths in the
    quotient by univalence ([classes_eq_related] of HoTT.HIT.quotient);
    here a Boolean test descended by [Quotient_rec2] decides them with
    no axiom, as [Numbers/RationalsField] does for the rationals.

    Contents:
    1. The nonzero elements; cross-multiplication
    2. Decidable paths
    3. The inverse
    4. The decidable field

    Layer: Algebra.

    Provenance: Coq-HoTT; module
    HoTT.Classes.implementations.field_of_fractions (`Frac`: `equiv`,
    `equiv_dec`, `dec_rec`, `dec_recip_respect`; `FracField`:
    `classes_eq_related`, `dec_recip_0`, `dec_recip_nonzero`, `F_field`,
    `dec_class`, `F_dec`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    377 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Ring Field
  CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import Localization LocalizationRing.

Local Open Scope hierarchy_scope.

(** * 1. The nonzero elements; cross-multiplication *)

(** In an integral domain the nonzero elements contain one and are
    closed under products. *)
Global Instance ismultiplicative_nonzero {R : Type} `{IsIntegralDomain R}
  : IsMultiplicative (fun x : R => x <> 0).
Proof.
  constructor.
  - exact intdom_nontrivial.
  - intros x y nx ny e. exact (ny (intdom_zero_product_l x y nx e)).
Qed.

(** The field of fractions: the localisation at the nonzero elements. *)
Definition FracField (R : Type) `{Mult R, Zero R} : Type := loc_carrier (fun x : R => x <> 0).

Section FracField.

  Context {R : Type} `{IsIntegralDomain R} `{DecidablePaths R}.

  Local Notation S := (fun x : R => x <> 0).
  Local Notation F := (FracField R).

  (** Two fractions cross-multiply to the same element. *)
  Local Notation cross f g := (frac_num f * frac_den g = frac_num g * frac_den f).

  Global Instance ishset_fracfield : IsHSet F := ishset_quotient _.

  Global Instance iscommutativering_fracfield : IsCommutativeRing F
    := iscommutativering_loc S.

  (** The identification's nonzero factor cancels. *)
  Lemma fraction_eq_cross (f g : Fraction S) (e : fraction_eq S f g) : cross f g.
  Proof.
    destruct e as [x [nx e]].
    apply (intdom_mult_cancel_l x _ _ nx).
    refine (_ @ e @ _); cring_paths.
  Qed.

  Lemma cross_trans (f g h : Fraction S) (e : cross f g) (e' : cross g h) : cross f h.
  Proof.
    apply (intdom_mult_cancel_l (frac_den g) _ _ (frac_den_in g)).
    refine (_ @ ap (fun w => w * frac_den h) e @ _
              @ ap (fun w => frac_den f * w) e' @ _); cring_paths.
  Qed.

  (** * 2. Decidable paths *)

  Definition fraction_eqb (f g : Fraction S) : Bool
    := match dec (cross f g) with inl _ => true | inr _ => false end.

  Lemma fraction_eqb_iff {f g f' g' : Fraction S}
    (u : cross f g -> cross f' g') (v : cross f' g' -> cross f g)
    : fraction_eqb f g = fraction_eqb f' g'.
  Proof.
    unfold fraction_eqb.
    destruct (dec (cross f g)) as [e | ne], (dec (cross f' g')) as [e' | ne'].
    - reflexivity.
    - elim (ne' (u e)).
    - elim (ne (v e')).
    - reflexivity.
  Qed.

  (** The test on classes, by [Quotient_rec2]. *)
  Definition fracfield_eqb : F -> F -> Bool.
  Proof.
    srefine (Quotient_rec2 (fraction_eq S) Bool fraction_eqb _ _).
    - intros f f' g e. pose proof (fraction_eq_cross f f' e) as c.
      exact (fraction_eqb_iff (fun d => cross_trans _ _ _ c^ d) (cross_trans _ _ _ c)).
    - intros f g g' e. pose proof (fraction_eq_cross g g' e) as c.
      exact (fraction_eqb_iff (fun d => cross_trans _ _ _ d c) (fun d => cross_trans _ _ _ d c^)).
  Defined. (* data: the Examples below compute through it *)

  Lemma fracfield_eqb_refl : forall x : F, fracfield_eqb x x = true.
  Proof.
    srapply Quotient_ind_hprop; intro f. change (fraction_eqb f f = true).
    unfold fraction_eqb. destruct (dec (cross f f)) as [_ | ne].
    - reflexivity.
    - elim (ne idpath).
  Qed.

  Definition fracfield_eqb_paths {x y : F} (p : x = y) : fracfield_eqb x y = true
    := transport (fun z => fracfield_eqb x z = true) p (fracfield_eqb_refl x).

  (** Equal classes come from fractions that cross-multiply to the same
      element, with no univalence (upstream [classes_eq_related]). *)
  Theorem cross_of_paths {f g : Fraction S} (p : loc_class S f = loc_class S g) : cross f g.
  Proof.
    assert (h : fraction_eqb f g = true) by exact (fracfield_eqb_paths p).
    unfold fraction_eqb in h. destruct (dec (cross f g)) as [e | ne].
    - exact e.
    - elim (false_ne_true h).
  Qed.

  Local Instance ishprop_fracfield_eq_or_eqb_false (x y : F)
    : IsHProp ((x = y) + (fracfield_eqb x y = false)).
  Proof.
    apply ishprop_sum; try exact _.
    intros p h. exact (true_ne_false ((fracfield_eqb_paths p)^ @ h)).
  Qed.

  Lemma fracfield_eq_or_eqb_false : forall x y : F, (x = y) + (fracfield_eqb x y = false).
  Proof.
    srapply Quotient_ind2_hprop; intros f g.
    change ((loc_class S f = loc_class S g) + (fraction_eqb f g = false)).
    unfold fraction_eqb. destruct (dec (cross f g)) as [e | ne].
    - exact (inl (loc_path S f g e)).
    - exact (inr idpath).
  Qed.

  Global Instance decidablepaths_fracfield : DecidablePaths F.
  Proof.
    intros x y. destruct (fracfield_eq_or_eqb_false x y) as [p | h].
    - exact (inl p).
    - exact (inr (fun p => true_ne_false ((fracfield_eqb_paths p)^ @ h))).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 3. The inverse *)

  Definition fraction_inv (f : Fraction S) : Fraction S
    := match dec (frac_num f = 0) with
       | inl _ => frac_in S 0
       | inr nf => Build_Fraction S (frac_den f) (frac_num f) nf
       end.

  Lemma fraction_inv_respect (f g : Fraction S) (e : cross f g)
    : cross (fraction_inv f) (fraction_inv g).
  Proof.
    unfold fraction_inv.
    destruct (dec (frac_num f = 0)) as [zf | nf], (dec (frac_num g = 0)) as [zg | ng]; cbn.
    - reflexivity.
    - elim ng. apply (intdom_zero_product_r _ (frac_den f) (frac_den_in f)).
      exact (e^ @ ap (fun w => w * frac_den g) zf @ ring_mult_0_l _).
    - elim nf. apply (intdom_zero_product_r _ (frac_den g) (frac_den_in g)).
      exact (e @ ap (fun w => w * frac_den f) zg @ ring_mult_0_l _).
    - refine (_ @ e^ @ _); cring_paths.
  Qed.

  Global Instance inv_fracfield : Inv F
    := Quotient_rec (fraction_eq S) F (fun f => loc_class S (fraction_inv f))
         (fun f g e => loc_path S _ _ (fraction_inv_respect f g (fraction_eq_cross f g e))).

  (** On a fraction with a nonzero numerator the inverse swaps its parts
      (upstream [dec_recip_nonzero]). *)
  Lemma fracfield_inv_class (f : Fraction S) (nf : frac_num f <> 0)
    : / loc_class S f = loc_class S (Build_Fraction S (frac_den f) (frac_num f) nf).
  Proof.
    change (loc_class S (fraction_inv f) = loc_class S (Build_Fraction S (frac_den f) (frac_num f) nf)).
    unfold fraction_inv. destruct (dec (frac_num f = 0)) as [zf | nf'].
    - elim (nf zf).
    - refine (loc_path S _ _ _). reflexivity.
  Qed.

  (** * 4. The decidable field *)

  Lemma fracfield_one_ne_zero : (1 : F) <> 0.
  Proof.
    intro p. apply intdom_nontrivial.
    pose proof (cross_of_paths p) as c. cbn in c.
    refine (_ @ c @ _); cring_paths.
  Qed.

  Lemma fracfield_inv_zero : / (0 : F) = 0.
  Proof.
    change (loc_class S (fraction_inv (frac_in S 0)) = loc_class S (frac_in S 0)).
    unfold fraction_inv. destruct (dec (frac_num (frac_in S 0) = 0)) as [_ | n].
    - reflexivity.
    - elim (n idpath).
  Qed.

  Lemma fracfield_mult_inv_cases : forall x : F, merely ((x * / x = 1) + (x = 0)).
  Proof.
    srapply Quotient_ind_hprop; intro f. apply tr.
    destruct (dec (frac_num f = 0)) as [zf | nf].
    - right. refine (loc_path S _ _ _). cbn. refine (ap (fun w => w * 1) zf @ _); cring_paths.
    - left. refine (ap (fun w => loc_class S f * w) (fracfield_inv_class f nf) @ _).
      refine (loc_path S _ _ _). cbn. cring_paths.
  Qed.

  Theorem fracfield_mult_inv (x : F) (nx : x <> 0) : x * / x = 1.
  Proof.
    refine (Trunc_rec _ (fracfield_mult_inv_cases x)). intros [e | e].
    - exact e.
    - elim (nx e).
  Qed.

  Global Instance isdecfield_fracfield : IsDecField F.
  Proof.
    constructor.
    - exact _.
    - exact fracfield_one_ne_zero.
    - exact fracfield_inv_zero.
    - exact fracfield_mult_inv.
  Qed.

End FracField.

(** * Examples, over the integers *)

Local Notation Z := (fun x : Int => x <> 0).

Local Definition int_two_ne_zero : (2 : Int) <> 0 := int_pos_ne_zero 2 tt.
Local Definition int_four_ne_zero : (4 : Int) <> 0 := int_pos_ne_zero 4 tt.

Example fracfield_eqb_half : fracfield_eqb (loc_class Z (Build_Fraction Z 1 2 int_two_ne_zero))
  (loc_class Z (Build_Fraction Z 2 4 int_four_ne_zero)) = true := idpath.

Example fracfield_eqb_half_one : fracfield_eqb (loc_class Z (Build_Fraction Z 1 2 int_two_ne_zero))
  (1 : FracField Int) = false := idpath.

Example fraction_inv_half
  : let f := fraction_inv (Build_Fraction Z 1 2 int_two_ne_zero) in
    (frac_num f, frac_den f) = ((2 : Int), (1 : Int)) := idpath.
