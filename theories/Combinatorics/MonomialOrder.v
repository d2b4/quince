(** The orders that sort monomials, and what sorting by them gives.
    Insertion sort by any boolean order permutes its input
    ([perm_sort_by]), and by a total, antisymmetric and transitive one
    sends lists that are permutations of each other to the same list
    ([sort_by_perm]). [cnat_leb] and [mono_leb] are such orders, and
    [cnat_eqb] and [mono_eqb] decide the paths of [nat] and of
    monomials; so a monomial's sorted form [csort_nat] depends only on
    its variables ([csort_nat_perm]). The completeness proofs of
    [nat_norm]'s and [cring_paths]' normal forms,
    Combinatorics/NatNormalComplete.v and
    Algebra/CRingTermOrder.v to Algebra/CRingNormalComplete.v, build
    on these.

    Original: the textbook argument that insertion sort by a total
    order is canonical on permutations. Moved on 2026-11-12 from
    Combinatorics/NatNormalComplete.v (sections 1 and 2) and
    Algebra/CRingNormalComplete.v ([mono_eqb_refl], [mono_eqb_cases]),
    to stand beside Combinatorics/MonomialSort.v's orders.

    Contents:
    1. Insertion sort by a total order
    2. The orders on variables and monomials
    3. Sorting monomials

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List MonomialSort.
From Quince.Combinatorics Require Import Permutation.

Local Open Scope list_scope.

(** Case on a boolean [t], keeping [H : t = true] or [H : t = false]. *)
Local Ltac case_b t H := let x := fresh in remember t as x eqn:H; destruct x.

(** * 1. Insertion sort by a total order *)

Section InsertionSort.

Context {A : Type} (leb : A -> A -> Bool).

Lemma perm_ins_by (a : A) (l : list A) : Permutation (ins_by leb a l) (a :: l).
Proof.
  induction l as [| b l IH]; cbn; [apply perm_refl |].
  destruct (leb a b); [apply perm_refl |].
  exact (perm_trans (perm_skip b IH) (perm_swap a b l)).
Qed.

Lemma perm_sort_by (l : list A) : Permutation (sort_by leb l) l.
Proof.
  induction l as [| a l IH]; cbn; [apply perm_nil |].
  exact (perm_trans (perm_ins_by a _) (perm_skip a IH)).
Qed.

Context (leb_total : forall a b, leb a b = false -> leb b a = true)
  (leb_antisym : forall a b, leb a b = true -> leb b a = true -> a = b)
  (leb_trans : forall a b c, leb a b = true -> leb b c = true -> leb a c = true).

Lemma ins_by_comm (a b : A) (l : list A)
  : ins_by leb a (ins_by leb b l) = ins_by leb b (ins_by leb a l).
Proof.
  induction l as [| c l IH]; cbn.
  - case_b (leb a b) ab; case_b (leb b a) ba; try reflexivity.
    + destruct (leb_antisym a b ab ba). reflexivity.
    + rewrite (leb_total a b ab) in ba. discriminate.
  - case_b (leb b c) bc; case_b (leb a c) ac; cbn; rewrite ?ac, ?bc; cbn.
    + case_b (leb a b) ab; case_b (leb b a) ba; try reflexivity.
      * destruct (leb_antisym a b ab ba). reflexivity.
      * rewrite (leb_total a b ab) in ba. discriminate.
    + case_b (leb a b) ab; [rewrite (leb_trans a b c ab bc) in ac; discriminate | reflexivity].
    + case_b (leb b a) ba; [rewrite (leb_trans b a c ba ac) in bc; discriminate | reflexivity].
    + exact (ap (cons c) IH).
Qed.

(** Lists that are permutations of each other sort alike. *)
Theorem sort_by_perm {l l' : list A} (p : Permutation l l') : sort_by leb l = sort_by leb l'.
Proof.
  induction p as [| x l l' p IH | x y l | l l' l'' p IH q IH']; cbn.
  - reflexivity.
  - exact (ap (ins_by leb x) IH).
  - apply ins_by_comm.
  - exact (IH @ IH').
Qed.

End InsertionSort.

(** * 2. The orders on variables and monomials *)

Lemma cnat_leb_total (i j : nat) : cnat_leb i j = false -> cnat_leb j i = true.
Proof.
  revert j. induction i as [| i IH]; intros [| j] p; cbn in *;
    try reflexivity; try discriminate.
  exact (IH j p).
Qed.

Lemma cnat_leb_antisym (i j : nat) : cnat_leb i j = true -> cnat_leb j i = true -> i = j.
Proof.
  revert j. induction i as [| i IH]; intros [| j] p q; cbn in *;
    try reflexivity; try discriminate.
  exact (ap S (IH j p q)).
Qed.

Lemma cnat_leb_trans (i j k : nat)
  : cnat_leb i j = true -> cnat_leb j k = true -> cnat_leb i k = true.
Proof.
  revert j k. induction i as [| i IH]; intros [| j] [| k] p q; cbn in *;
    try reflexivity; try discriminate.
  exact (IH j k p q).
Qed.

Lemma cnat_eqb_refl (i : nat) : cnat_eqb i i = true.
Proof.
  induction i as [| i IH]; [reflexivity | exact IH].
Qed.

(** [cnat_eqb] decides the paths of [nat]. *)
Lemma cnat_eqb_cases (i j : nat)
  : ((cnat_eqb i j = true) * (i = j)) + ((cnat_eqb i j = false) * (i <> j)).
Proof.
  case_b (cnat_eqb i j) e.
  - left. exact (idpath, cnat_eqb_eq i j e).
  - right. refine (idpath, _). intro q. destruct q.
    rewrite cnat_eqb_refl in e. discriminate.
Qed.

Lemma mono_leb_total (m1 m2 : list nat) : mono_leb m1 m2 = false -> mono_leb m2 m1 = true.
Proof.
  revert m2. induction m1 as [| i m1 IH]; intros [| j m2] p; cbn in *;
    try reflexivity; try discriminate.
  destruct (cnat_eqb_cases i j) as [[e q] | [e q]]; rewrite e in p.
  - destruct q. rewrite cnat_eqb_refl. exact (IH m2 p).
  - destruct (cnat_eqb_cases j i) as [[e' q'] | [e' q']].
    + elim (q q'^).
    + rewrite e'. exact (cnat_leb_total i j p).
Qed.

Lemma mono_leb_antisym (m1 m2 : list nat)
  : mono_leb m1 m2 = true -> mono_leb m2 m1 = true -> m1 = m2.
Proof.
  revert m2. induction m1 as [| i m1 IH]; intros [| j m2] p p'; cbn in *;
    try reflexivity; try discriminate.
  destruct (cnat_eqb_cases i j) as [[e q] | [e q]]; rewrite e in p.
  - destruct q. rewrite cnat_eqb_refl in p'. exact (ap (cons i) (IH m2 p p')).
  - destruct (cnat_eqb_cases j i) as [[e' q'] | [e' q']].
    + elim (q q'^).
    + rewrite e' in p'. elim (q (cnat_leb_antisym i j p p')).
Qed.

Lemma mono_leb_trans (m1 m2 m3 : list nat)
  : mono_leb m1 m2 = true -> mono_leb m2 m3 = true -> mono_leb m1 m3 = true.
Proof.
  revert m2 m3. induction m1 as [| i m1 IH]; intros [| j m2] [| k m3] p q; cbn in *;
    try reflexivity; try discriminate.
  destruct (cnat_eqb_cases i j) as [[e r] | [e r]]; rewrite e in p;
    destruct (cnat_eqb_cases j k) as [[e' r'] | [e' r']]; rewrite e' in q.
  - destruct r, r'. rewrite cnat_eqb_refl. exact (IH m2 m3 p q).
  - destruct r. rewrite e'. exact q.
  - destruct r'. rewrite e. exact p.
  - destruct (cnat_eqb_cases i k) as [[e'' r''] | [e'' r'']]; rewrite e''.
    + destruct r''. elim (r (cnat_leb_antisym i j p q)).
    + exact (cnat_leb_trans i j k p q).
Qed.

Lemma mono_eqb_refl (m : list nat) : mono_eqb m m = true.
Proof.
  induction m as [| i m IH]; cbn; [reflexivity |].
  rewrite cnat_eqb_refl. exact IH.
Qed.

(** [mono_eqb] decides the paths of monomials. *)
Lemma mono_eqb_cases (m1 m2 : list nat)
  : ((mono_eqb m1 m2 = true) * (m1 = m2)) + ((mono_eqb m1 m2 = false) * (m1 <> m2)).
Proof.
  case_b (mono_eqb m1 m2) e.
  - left. exact (idpath, mono_eqb_eq m1 m2 e).
  - right. refine (idpath, _). intro q. destruct q.
    rewrite mono_eqb_refl in e. discriminate.
Qed.

(** * 3. Sorting monomials *)

(** A monomial's sorted form depends only on its variables. *)
Lemma csort_nat_perm {m m' : list nat} (p : Permutation m m') : csort_nat m = csort_nat m'.
Proof.
  exact (sort_by_perm _ cnat_leb_total cnat_leb_antisym cnat_leb_trans p).
Qed.

Lemma perm_csort_nat (m : list nat) : Permutation (csort_nat m) m.
Proof.
  apply perm_sort_by.
Qed.

Lemma csort_nat_app_l (m n : list nat) : csort_nat (csort_nat m ++ n) = csort_nat (m ++ n).
Proof.
  exact (csort_nat_perm (perm_app_tail (perm_csort_nat m) n)).
Qed.

Lemma csort_nat_app_r (m n : list nat) : csort_nat (m ++ csort_nat n) = csort_nat (m ++ n).
Proof.
  exact (csort_nat_perm (perm_app_head m (perm_csort_nat n))).
Qed.

Lemma csort_nat_app_comm (m n : list nat) : csort_nat (m ++ n) = csort_nat (n ++ m).
Proof.
  exact (csort_nat_perm (perm_app_comm m n)).
Qed.
