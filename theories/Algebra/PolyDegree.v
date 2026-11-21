(** Degree bounds. Without decidable equality on the ring the degree of
    a polynomial cannot be computed, so degrees are bounds: [P] has
    degree below [d] when its coefficients vanish from index [d] on.
    Sums, negatives, scalar multiples and larger bounds preserve a
    bound, the shift raises it by one, and the class of a list has its
    length as a bound, so every polynomial merely has one; a bound of
    zero makes a polynomial zero. If [P] has degree below [m + 1] and
    [Q] below [d + 1], then [P Q] has degree below [m + d + 1] and its
    coefficient at [m + d] is the product of the top coefficients;
    for [Q] monic of degree [d], with top coefficient one, it is that
    of [P], and a product of monic polynomials is monic of the summed
    degree.

    Original. Mathlib's [Polynomial.degree_lt_iff_coeff_zero],
    [Polynomial.Monic], [Polynomial.coeff_mul_degree_add_degree] and
    [Polynomial.natDegree_mul_le] for the statement shapes.

    Contents:
    1. Degree bounds
    2. Products
    3. Monic polynomials

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring.
From Quince.Algebra Require Import Module PolyList PolyCongruence Polynomial PolyRing.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section PolyDegree.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Degree bounds *)

  Definition deg_lt (F : P) (d : nat) : Type := forall k, pcoeff F (d + k) = 0.

  Example deg_lt_const (a : R) : deg_lt (const a) 1 := fun _ => idpath.

  Global Instance ishprop_deg_lt `{Funext} (F : P) (d : nat) : IsHProp (deg_lt F d) := _.

  Lemma deg_lt_plus (F G : P) (d : nat) (hF : deg_lt F d) (hG : deg_lt G d) : deg_lt (F + G) d.
  Proof. intro k. rewrite pcoeff_plus, hF, hG. exact (monoid_unit_l _). Qed.

  Lemma deg_lt_neg (F : P) (d : nat) (hF : deg_lt F d) : deg_lt (- F) d.
  Proof. intro k. rewrite pcoeff_neg, hF. exact group_inv_unit. Qed.

  Lemma deg_lt_scalar (a : R) (F : P) (d : nat) (hF : deg_lt F d) : deg_lt (scalar a F) d.
  Proof. intro k. rewrite pcoeff_scalar, hF. exact (ring_mult_0_r a). Qed.

  Lemma deg_lt_mono (F : P) (d e : nat) (hF : deg_lt F d) : deg_lt F (d + e).
  Proof. intro k. rewrite <- nat_add_assoc. exact (hF (e + k)). Qed.

  Lemma deg_lt_pcoeff (F : P) (d m : nat) (hF : deg_lt F d) (le : (d <= m)%nat) : pcoeff F m = 0.
  Proof. exact (ap (pcoeff F) (nat_add_sub_r_cancel le)^ @ hF (m - d)%nat). Qed.

  Lemma deg_lt_shift (F : P) (d : nat) (hF : deg_lt F d) : deg_lt (shift F) (S d).
  Proof. intro k. exact (pcoeff_shift F (d + k) @ hF k). Qed.

  Definition deg_lt_class (p : list R) : deg_lt (pclass p) (length p) := coeff_length p.

  Lemma deg_bound (F : P) : merely {d : nat & deg_lt F d}.
  Proof. revert F. srapply Quotient_ind_hprop. intro p. exact (tr (length p; deg_lt_class p)). Qed.

  Lemma deg_lt_zero_path `{Funext} (F : P) (hF : deg_lt F 0) : F = 0.
  Proof. apply poly_path. exact hF. Qed.

  (** * 2. Products *)

  Lemma add_succ_swap (m d k : nat) : (d + S (m + k) = S ((m + d) + k))%nat.
  Proof.
    refine (nat_add_succ_r _ _ @ ap S _).
    refine (nat_add_assoc _ _ _ @ ap (fun i => i + k) (nat_add_comm d m)).
  Qed.

  Lemma coeff_pmul_top (q : list R) (d : nat) (hq : forall k, coeff q (S d + k) = 0)
    (p : list R) (m : nat) (hp : forall k, coeff p (S m + k) = 0)
    : prod (coeff (pmul p q) (m + d) = coeff p m * coeff q d)
           (forall k, coeff (pmul p q) (S (m + d) + k) = 0).
  Proof.
    revert m hp. induction p as [| a p IH]; intros m hp.
    - exact ((ring_mult_0_l _)^, fun _ => idpath).
    - destruct m as [| m].
      + pose proof (pmul_vanish p q (fun k => hp k)) as z. split.
        * rewrite coeff_pmul_cons. destruct d as [| d].
          { exact (monoid_unit_r _). }
          { exact (ap (plus _) (z d) @ monoid_unit_r _). }
        * intro k. rewrite coeff_pmul_cons.
          exact (ap011 plus (ap (mult a) (hq k) @ ring_mult_0_r a) (z (d + k)%nat)
                 @ monoid_unit_l _).
      + destruct (IH m (fun k => hp k)) as [top bound]. split.
        * rewrite coeff_pmul_cons.
          pose (qz := transport (fun i => coeff q (S i) = 0) (nat_add_comm d m) (hq m)).
          exact (ap011 plus (ap (mult a) qz @ ring_mult_0_r a) top @ monoid_unit_l _).
        * intro k. rewrite coeff_pmul_cons.
          pose (qz := transport (fun i => coeff q (S i) = 0) (add_succ_swap m d k)
                        (hq (S (m + k))%nat)).
          exact (ap011 plus (ap (mult a) qz @ ring_mult_0_r a) (bound k) @ monoid_unit_l _).
  Qed.

  Theorem pcoeff_mult_top `{Funext} (F G : P) (m d : nat) (hF : deg_lt F (S m))
    (hG : deg_lt G (S d))
    : prod (pcoeff (F * G) (m + d) = pcoeff F m * pcoeff G d) (deg_lt (F * G) (S (m + d))).
  Proof.
    revert F G hF hG. srapply Quotient_ind2_hprop. intros p q hp hq.
    exact (coeff_pmul_top q d hq p m hp).
  Qed.

  (** * 3. Monic polynomials *)

  Definition IsMonicDeg (G : P) (d : nat) : Type := prod (pcoeff G d = 1) (deg_lt G (S d)).

  Example ismonicdeg_one : IsMonicDeg 1 0 := (idpath, fun _ => idpath).

  Example ismonicdeg_var : IsMonicDeg var 1 := (idpath, fun _ => idpath).

  Theorem pcoeff_mult_monic `{Funext} (F G : P) (m d : nat) (hF : deg_lt F (S m))
    (hG : IsMonicDeg G d) : pcoeff (F * G) (m + d) = pcoeff F m.
  Proof.
    refine (fst (pcoeff_mult_top F G m d hF (snd hG)) @ _).
    rewrite (fst hG). exact (monoid_unit_r _).
  Qed.

  (** A product of monic polynomials is monic, of the summed degree. *)
  Lemma ismonicdeg_mult `{Funext} (F G : P) (m d : nat) (hF : IsMonicDeg F m)
    (hG : IsMonicDeg G d)
    : IsMonicDeg (F * G) (Core.nat_add m d).
  Proof.
    destruct (pcoeff_mult_top F G m d (snd hF) (snd hG)) as [e h].
    refine (_, h). rewrite e, (fst hF), (fst hG). exact (monoid_unit_l 1).
  Qed.

  (** A product with a monic factor of degree [d] adds [d] to a degree bound. *)
  Lemma deg_lt_mult_monic_r `{Funext} (F G : P) (a d : nat) (hF : deg_lt F a)
    (hG : IsMonicDeg G d)
    : deg_lt (F * G) (Core.nat_add a d).
  Proof.
    destruct a as [| a].
    - rewrite (deg_lt_zero_path F hF), ring_mult_0_l. intros k. reflexivity.
    - exact (snd (pcoeff_mult_top F G a d hF (snd hG))).
  Qed.

End PolyDegree.
