(** The folded residues of Gauss's lemma. Let [p] be an odd prime,
    [h = p/2], so [p = 2h + 1], and let [p] not divide [a]. For [k] in
    [1, …, h] let [r(k)] be the residue of [ak] modulo [p], and fold it
    into [1, …, h]: [f(k) = p − r(k)] when [r(k) > h], else [r(k)]. Then
    [ak ≡ ±f(k)], with [−] exactly when [r(k) > h]; the count [μ] of
    those [k] is [gauss_count]. The fold is injective: [f(k) = f(l)]
    makes [ak ≡ ±al], so [p] divides [k − l] or [k + l], and
    [0 < k + l < p]. So it permutes [1, …, h].

    Original. The count is the exponent of Mathlib's [ZMod.gauss_lemma]
    (NumberTheory.LegendreSymbol.GaussEisensteinLemmas, read at
    [56a00585]), and the permutation its
    [Ico_map_valMinAbs_natAbs_eq_Ico_map_id]; nothing is copied.

    Contents:
    1. The count
    2. Residues and their folds
    3. The fold is a permutation

    Layer: NumberTheory.
    Dependencies: LegendreEuler, IntResidue, IntMod, IntModField,
    PrimeDivides, WilsonResidues; Combinatorics Counting, ListSum,
    FinInjective; Algebra IdealGenerated, Divisibility, CRingTactic;
    Numbers Nat, Int; Hierarchy Operations, Notations, Monoid, Ring, Field,
    DecField, Power; HoTT Basics, Types, Spaces.Nat, Spaces.Int,
    Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int
  Spaces.Finite.Fin Spaces.Finite.FinNat.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField Power.
From Quince.Combinatorics Require Import Counting ListSum FinInjective.
From Quince.Numbers Require Import Nat Int.
From Quince.Algebra Require Import IdealGenerated Divisibility CRingTactic.
From Quince.NumberTheory Require Import IntResidue IntMod IntModField PrimeDivides WilsonResidues
  LegendreEuler.

Local Open Scope hierarchy_scope.

(** * 1. The count *)

(** The residue of [ak] modulo [p]. *)
Definition gauss_residue (p : Prime) (a : Int) (k : nat) : nat := int_residue p (a * int_of_nat k).

(** The number [μ] of [k] in [1, …, p/2] whose residue of [ak] exceeds
    [p/2]; the place [x] of [Fin (p/2)] stands for [k = x + 1]. *)
Definition gauss_count (p : Prime) (a : Int) : nat
  := sum_fin (p / 2) (indicator (fun x : Fin (p / 2) =>
                                   (p / 2 < gauss_residue p a (S (fin_to_nat x)))%nat)).

(** Modulo [7], [3·1, 3·2, 3·3] leave [3, 6, 2], one above [3]. *)
Example gauss_count_3_mod_7 : gauss_count ((7%nat; isprime_7) : Prime) 3%int = 1%nat
  := idpath.

(** The residue [r] of [ak] folded into [1, …, p/2]: [p − r] when [r]
    exceeds [p/2]. *)
Definition gauss_fold (p : Prime) (a : Int) (k : nat) : nat
  := if dec (p / 2 < gauss_residue p a k)%nat then (p - gauss_residue p a k)%nat
     else gauss_residue p a k.

(** Modulo [7], [3·1, 3·2, 3·3] fold to [3, 1, 2]. *)
Example gauss_fold_3_mod_7
  : (gauss_fold ((7%nat; isprime_7) : Prime) 3%int 1, gauss_fold ((7%nat; isprime_7) : Prime) 3%int 2,
     gauss_fold ((7%nat; isprime_7) : Prime) 3%int 3) = (3%nat, 1%nat, 2%nat) := idpath.

(** * 2. Residues and their folds *)

Section Fold.
  Context `{Funext} (p : Prime) (hp : nat_of_prime p <> 2%nat) (a : Int)
    (na : ~ multiples_of (int_of_nat (nat_of_prime p)) a).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation h := (nat_of_prime p / 2)%nat.
  Local Notation cls k := (zmod_class P (int_of_nat k)).

  Lemma prime_succ_two_half : nat_of_prime p = S (2 * h).
  Proof. exact ((nat_succ_pred p (lt_zero_prime p))^ @ ap S (prime_pred_two_half p hp)). Qed.

  Lemma lt_half_prime (k : nat) (l : (k <= h)%nat) : (k < p)%nat.
  Proof. rewrite prime_succ_two_half. apply leq_succ. exact (leq_trans l _). Qed.

  (** The number [k = x + 1] in [1, …, h] and the residue [r(k)]. *)
  Local Notation K x := (S (fin_to_nat x)).
  Local Notation R x := (gauss_residue p a (K x)).

  Lemma succ_fin_le_half (x : Fin h) : (K x <= h)%nat.
  Proof. exact (is_bounded_fin_to_nat x). Qed.

  Lemma residue_lt_prime (x : Fin h) : (R x < p)%nat.
  Proof. exact (int_residue_lt p (lt_zero_prime p) _). Qed.

  Lemma class_residue (x : Fin h) : cls (R x) = zmod_class P (a * int_of_nat (K x)).
  Proof.
    apply (snd (zmod_path_iff P _ _)). unfold gauss_residue.
    refine (transport (multiples_of P) _
              (multiples_of_neg _ _ (int_residue_spec p (lt_zero_prime p) (a * int_of_nat (K x))))).
    cring_paths.
  Qed.

  Lemma class_aK_nonzero (x : Fin h) : zmod_class P (a * int_of_nat (K x)) <> 0.
  Proof.
    intro z. destruct (int_prime_divides_mult p _ _ (fst (zmod_zero_iff P _) z)) as [d | d].
    - exact (na d).
    - exact (zmod_class_nonzero p (K x) _ (lt_half_prime _ (succ_fin_le_half x))
               (snd (zmod_zero_iff P _) d)).
  Qed.

  Lemma residue_pos (x : Fin h) : (0 < R x)%nat.
  Proof.
    pose proof (class_residue x) as c. revert c. generalize (R x). intros r c.
    destruct r. 2: exact _.
    elim (class_aK_nonzero x c^).
  Qed.

  Local Notation F x := (gauss_fold p a (K x)).
  Local Notation ind x := (indicator (fun y : Fin h => (h < R y)%nat) x).

  Lemma fold_pos (x : Fin h) : (0 < F x)%nat.
  Proof.
    unfold gauss_fold. destruct (dec (h < R x)%nat) as [b | nb].
    - exact (equiv_lt_lt_sub _ _ (residue_lt_prime x)).
    - exact (residue_pos x).
  Qed.

  Lemma fold_le_half (x : Fin h) : (F x <= h)%nat.
  Proof.
    unfold gauss_fold. destruct (dec (h < R x)%nat) as [b | nb].
    - apply leq_moveR_nV.
      refine (transport (fun w => (w <= h + R x)%nat) prime_succ_two_half^ _).
      change ((h + (h + 0)).+1 <= h + R x)%nat. rewrite nat_add_zero_r, <- nat_add_succ_r.
      exact (nat_add_l_monotone h b).
    - exact (fst geq_iff_not_lt nb).
  Qed.

  Lemma class_prime : zmod_class P P = 0.
  Proof. exact (snd (zmod_zero_iff P P) (multiples_of_refl P)). Qed.

  (** [ak ≡ −f(k)] when [r(k) > h], and [ak ≡ f(k)] otherwise. *)
  Lemma class_fold_big (x : Fin h) (b : (h < R x)%nat)
    : zmod_class P (a * int_of_nat (K x)) = - cls (F x).
  Proof.
    unfold gauss_fold. destruct (dec (h < R x)%nat) as [_ | nb]. 2: elim (nb b).
    rewrite <- (int_nat_sub p (R x) (leq_lt (residue_lt_prime x))).
    change (zmod_class P (a * int_of_nat (K x))
            = - (zmod_class P P - zmod_class P (int_of_nat (R x)))).
    rewrite class_residue, class_prime. cring_paths.
  Qed.

  Lemma class_fold_small (x : Fin h) (nb : ~ (h < R x)%nat)
    : zmod_class P (a * int_of_nat (K x)) = cls (F x).
  Proof.
    unfold gauss_fold. destruct (dec (h < R x)%nat) as [b | _]. 1: elim (nb b).
    exact (class_residue x)^.
  Qed.

  Lemma class_fold (x : Fin h)
    : zmod_class P (a * int_of_nat (K x)) = npow (- one) (ind x) * cls (F x).
  Proof.
    unfold indicator. destruct (dec (h < R x)%nat) as [b | nb].
    - refine (class_fold_big x b @ _). change (- cls (F x) = (- one * 1) * cls (F x)).
      cring_paths.
    - exact (class_fold_small x nb @ (monoid_unit_l (op := mult) _)^).
  Qed.

  (** * 3. The fold is a permutation *)

  Lemma class_K_inj (x y : Fin h) (e : cls (K x) = cls (K y)) : x = y.
  Proof.
    pose proof (nat_residue_unique p (K x) (K y) (lt_half_prime _ (succ_fin_le_half x))
                  (lt_half_prime _ (succ_fin_le_half y)) (fst (zmod_path_iff P _ _) e)) as q.
    apply (equiv_inj (equiv_fin_finnat h)). apply path_sigma_hprop. exact (ap nat_pred q).
  Qed.

  Lemma class_aK_inj (x y : Fin h)
    (e : zmod_class P (a * int_of_nat (K x)) = zmod_class P (a * int_of_nat (K y)))
    : x = y.
  Proof.
    apply class_K_inj.
    assert (z : zmod_class P a * (cls (K x) - cls (K y)) = 0).
    { refine (_ @ ap (fun w => w - zmod_class P (a * int_of_nat (K y))) e
              @ group_inv_r (op := plus) _).
      change (zmod_class P a * (cls (K x) - cls (K y))
              = zmod_class P a * cls (K x) - zmod_class P a * cls (K y)).
      cring_paths. }
    destruct (decfield_zero_product_dec _ _ z) as [z1 | z2].
    - elim (na (fst (zmod_zero_iff P a) z1)).
    - refine ((_ : cls (K x) = (cls (K x) - cls (K y)) + cls (K y))
              @ ap (fun w => w + cls (K y)) z2 @ monoid_unit_l _).
      cring_paths.
  Qed.

  Lemma class_aK_not_neg (x y : Fin h)
    (e : zmod_class P (a * int_of_nat (K x)) = - zmod_class P (a * int_of_nat (K y)))
    : Empty.
  Proof.
    assert (z : zmod_class P a * (cls (K x) + cls (K y)) = 0).
    { refine (_ @ ap (fun w => w + zmod_class P (a * int_of_nat (K y))) e
              @ group_inv_l (op := plus) _).
      change (zmod_class P a * (cls (K x) + cls (K y))
              = zmod_class P a * cls (K x) + zmod_class P a * cls (K y)).
      cring_paths. }
    destruct (decfield_zero_product_dec _ _ z) as [z1 | z2].
    - exact (na (fst (zmod_zero_iff P a) z1)).
    - refine (zmod_class_nonzero p (K x + K y) _ _ (ap (zmod_class P) (int_nat_add _ _)^ @ z2)).
      rewrite prime_succ_two_half. apply leq_succ. change (K x + K y <= h + (h + 0))%nat.
      rewrite nat_add_zero_r. exact (nat_add_monotone (succ_fin_le_half x) (succ_fin_le_half y)).
  Qed.

  Lemma fold_inj (x y : Fin h) (e : F x = F y) : x = y.
  Proof.
    pose proof (ap (fun k : nat => cls k) e) as c.
    destruct (dec (h < R x)%nat) as [bx | nx], (dec (h < R y)%nat) as [by' | ny].
    - apply class_aK_inj. exact (class_fold_big x bx @ ap neg c @ (class_fold_big y by')^).
    - elim (class_aK_not_neg x y (class_fold_big x bx @ ap neg (c @ (class_fold_small y ny)^))).
    - elim (class_aK_not_neg y x (class_fold_big y by' @ ap neg (c^ @ (class_fold_small x nx)^))).
    - apply class_aK_inj. exact (class_fold_small x nx @ c @ (class_fold_small y ny)^).
  Qed.

  (** The fold, as a permutation of [Fin h]. *)
  Lemma fold_perm : {e : Fin h <~> Fin h & forall x, K (e x) = F x}.
  Proof.
    assert (bd : forall x : Fin h, (nat_pred (F x) < h)%nat).
    { intro x. exact (transport (fun w => (w <= h)%nat) (nat_succ_pred _ (fold_pos x))^
                        (fold_le_half x)). }
    pose (f := fun x : Fin h => finnat_to_fin (nat_pred (F x); bd x)).
    assert (kf : forall x : Fin h, K (f x) = F x).
    { intro x. exact (ap S (ap pr1 (path_finnat_to_fin_to_finnat (nat_pred (F x); bd x)))
                      @ nat_succ_pred _ (fold_pos x)). }
    exists (equiv_fin_injective f (fun x y q => fold_inj x y ((kf x)^ @ ap (fun z : Fin h => K z) q @ kf y))).
    exact kf.
  Qed.

End Fold.
