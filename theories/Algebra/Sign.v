(** The sign of a permutation. An inversion of [s : Fin n ≃ Fin n] is
    a pair of places [i < j] with [s j < s i]; the sign of [s] is the
    parity of its inversions, a sum in the two-element group. An
    inversion of [s ∘ t] at [i < j] is an inversion of [t] there, or
    else the pair [t i], [t j] is inverted by [s], in exactly one of
    its orders; folding the double sum onto the pairs [i < j] and
    reindexing by [t] gives [sign (s ∘ t) = sign s ⊕ sign t], so the
    sign is a homomorphism; the identity is even, and the inverse has
    the same sign. Exchanging the last two places has exactly
    one inversion, so its sign is true; conjugating one transposition
    by another, whose sign cancels, carries it to every transposition,
    so every transposition has sign true, and composing with one on
    the right flips the sign.

    Original. The statement shapes are Mathlib's [Equiv.Perm.sign],
    [sign_mul] and [sign_swap]; inversions after [signAux]; nothing is
    copied. Mathlib's sign is defined on any finite type, independent of
    an enumeration, with values in the units of the integers; here it is
    on [Fin n] only, the domain of [signAux], with values in the
    two-element group.

    Contents:
    1. Inversions and the sign
    2. The sign is a homomorphism
    3. The sign of a transposition

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid.
From Quince.Combinatorics Require Import ListSum FinSumPermute FiniteSum.
From Quince.Algebra Require Import GroupHom SymmetricGroup PairSums.
Local Open Scope hierarchy_scope.

#[local] Instance plus_bool_sign : Plus Bool := xorb.
#[local] Instance zero_bool_sign : Zero Bool := false.
#[local] Instance iscommutativemonoid_xorb_sign : IsCommutativeMonoid (A := Bool) plus zero
  := Build_IsCommutativeMonoid _ _ _ (@group_monoid _ _ _ _ (@abgroup_group _ _ _ _ isabgroup_xorb))
       (@abgroup_comm _ _ _ _ isabgroup_xorb).

(** * 1. Inversions and the sign *)

Definition inversion {n : nat} (s : perm (Fin n)) (i j : Fin n) : Bool
  := andb (fin_ltb i j) (fin_ltb (s j) (s i)).

Definition sign {n : nat} (s : perm (Fin n)) : Bool
  := sum_fin n (fun i => sum_fin n (fun j => inversion s i j)).

Example sign_id_3 : sign (perm_id (X := Fin 3)) = false := idpath.

Example sign_swap_2 : sign (swap (X := Fin 2) (inl (@fin_last 0)) fin_last) = true := idpath.

Lemma fin_ltb_neq {n : nat} (i j : Fin n) : fin_ltb i j = true -> i <> j.
Proof.
  intros h p. destruct p. change (nat_ltb (fin_to_nat i) (fin_to_nat i) = true) in h.
  rewrite nat_ltb_irrefl in h. exact (false_ne_true h).
Qed.

Lemma inversion_diag {n : nat} (s : perm (Fin n)) (i : Fin n) : inversion s i i = false.
Proof. unfold inversion, fin_ltb. rewrite nat_ltb_irrefl. reflexivity. Qed.

(** * 2. The sign is a homomorphism *)

Lemma bool_inversion_law (p q q' r r' : Bool)
  (hq : p = true -> xorb q q' = true) (hr : p = true -> xorb r r' = true)
  : andb p r' = xorb (andb p q') (andb p (xorb (andb q r') (andb q' r))).
Proof.
  destruct p, q, q', r, r'; try reflexivity;
    first [destruct (false_ne_true (hq idpath)) | destruct (false_ne_true (hr idpath))].
Qed.

Lemma perm_neq {n : nat} (s : perm (Fin n)) (i j : Fin n) : i <> j -> s i <> s j.
Proof. intros d p. exact (d ((eissect s i)^ @ ap s^-1 p @ eissect s j)). Qed.

Lemma inversion_compose {n : nat} (s t : perm (Fin n)) (i j : Fin n)
  : inversion (perm_op s t) i j
    = xorb (inversion t i j) (andb (fin_ltb i j) (xorb (inversion s (t i) (t j)) (inversion s (t j) (t i)))).
Proof.
  apply bool_inversion_law; intro h; apply fin_ltb_total.
  - exact (perm_neq t i j (fin_ltb_neq i j h)).
  - exact (perm_neq s _ _ (perm_neq t i j (fin_ltb_neq i j h))).
Qed.

Theorem sign_compose {n : nat} (s t : perm (Fin n)) : sign (perm_op s t) = xorb (sign s) (sign t).
Proof.
  unfold sign. refine (_ @ commonoid_comm (op := plus) _ _).
  transitivity (sum_fin n (fun i => sum_fin n (fun j => inversion t i j))
                + sum_fin n (fun i => sum_fin n (fun j =>
                    andb (fin_ltb i j) (xorb (inversion s (t i) (t j)) (inversion s (t j) (t i)))))).
  - refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext. intro i.
    refine (_ @ sum_fin_plus n _ _). apply sum_fin_ext. intro j.
    exact (inversion_compose s t i j).
  - apply ap. refine (fold_pairs n (fun i j => inversion s (t i) (t j)) (fun i => inversion_diag s (t i)) @ _).
    refine (sum_fin_ext n _ (fun i => sum_fin n (fun j => inversion s (t i) j))
              (fun i => sum_fin_equiv n t (fun j => inversion s (t i) j)) @ _).
    exact (sum_fin_equiv n t (fun k => sum_fin n (fun j => inversion s k j))).
Qed.

Global Instance isgrouphom_sign (n : nat) : IsGroupHom (perm_op (X := Fin n)) xorb sign
  := Build_IsGroupHom _ _ _ _ sign sign_compose.

Lemma sign_conj {n : nat} (x y : perm (Fin n)) : sign (perm_op x (perm_op y x)) = sign y.
Proof. rewrite !sign_compose. destruct (sign x), (sign y); reflexivity. Qed.

(** The identity is even: its sign is its own double. *)
Lemma sign_id {n : nat} : sign (perm_id (X := Fin n)) = false.
Proof.
  pose proof (e := sign_compose (perm_id (X := Fin n)) perm_id).
  change (sign (perm_id (X := Fin n)) = xorb (sign (perm_id (X := Fin n))) (sign (perm_id (X := Fin n))))
    in e.
  destruct (sign perm_id); [exact e | reflexivity].
Qed.

(** A permutation and its inverse have the same sign, since [s ∘ s⁻¹]
    has the inversions of the identity. *)
Lemma sign_inv {n : nat} (s : perm (Fin n)) : sign (perm_inv s) = sign s.
Proof.
  pose proof (e := sign_compose s (perm_inv s)).
  assert (i : sign (perm_op s (perm_inv s)) = false).
  { refine (_ @ sign_id). unfold sign, inversion.
    apply sum_fin_ext; intro i. apply sum_fin_ext; intro j.
    cbn. rewrite !(eisretr s). reflexivity. }
  destruct (sign s), (sign (perm_inv s)); try reflexivity; elim (true_ne_false (e^ @ i)).
Qed.

(** * 3. The sign of a transposition *)

Section LastTwo.

  Context (n : nat).

  Local Notation L1 := (inl fin_last : Fin n.+2).
  Local Notation L2 := (fin_last : Fin n.+2).
  Local Notation sigma := (swap (X := Fin n.+2) L1 L2).

  Lemma sigma_rest (k : Fin n) : sigma (inl (inl k)) = inl (inl k).
  Proof.
    apply swap_other.
    - intro q. exact (inl_ne_inr k tt (path_sum_inl _ q)).
    - exact (inl_ne_inr _ _).
  Qed.

  Lemma andb_ltb_asym (a b : nat) : andb (nat_ltb a b) (nat_ltb b a) = false.
  Proof.
    pose proof (nat_ltb_asym a b) as h. revert h.
    destruct (nat_ltb a b); intro h; [rewrite (h idpath) |]; reflexivity.
  Qed.

  Lemma andb_false_r (a : Bool) : andb a false = false.
  Proof. destruct a; reflexivity. Qed.

  Lemma row_rest (k : Fin n) (j : Fin n.+2) : inversion sigma (inl (inl k)) j = false.
  Proof.
    unfold inversion. rewrite sigma_rest. destruct j as [[k' | []] | []].
    - rewrite sigma_rest. exact (andb_ltb_asym _ _).
    - rewrite swap_l. change (andb (nat_ltb (fin_to_nat k) n) (nat_ltb (S n) (fin_to_nat k)) = false).
      rewrite (nat_ltb_S_l_false _ _ (fin_to_nat_bound k)). exact (andb_false_r _).
    - rewrite swap_r. change (andb (nat_ltb (fin_to_nat k) (S n)) (nat_ltb n (fin_to_nat k)) = false).
      rewrite (nat_ltb_asym _ _ (fin_to_nat_bound k)). exact (andb_false_r _).
  Qed.

  Lemma row_l1 (k : Fin n) : inversion sigma L1 (inl (inl k)) = false.
  Proof.
    unfold inversion. change (andb (nat_ltb n (fin_to_nat k)) (fin_ltb (sigma (inl (inl k))) (sigma L1)) = false).
    rewrite (nat_ltb_asym _ _ (fin_to_nat_bound k)). reflexivity.
  Qed.

  Lemma row_l2 (j : Fin n.+2) : inversion sigma L2 j = false.
  Proof.
    unfold inversion. destruct j as [[k | []] | []].
    - change (andb (nat_ltb (S n) (fin_to_nat k)) (fin_ltb (sigma (inl (inl k))) (sigma L2)) = false).
      rewrite (nat_ltb_S_l_false _ _ (fin_to_nat_bound k)). reflexivity.
    - change (andb (nat_ltb (S n) n) (fin_ltb (sigma L1) (sigma L2)) = false).
      rewrite (nat_ltb_asym _ _ (nat_ltb_succ n)). reflexivity.
    - change (andb (nat_ltb (S n) (S n)) (fin_ltb (sigma L2) (sigma L2)) = false).
      rewrite nat_ltb_irrefl. reflexivity.
  Qed.

  Theorem sign_last_two : sign sigma = true.
  Proof.
    unfold sign.
    change (xorb (xorb (sum_fin n (fun k => sum_fin n.+2 (fun j => inversion sigma (inl (inl k)) j)))
                       (sum_fin n.+2 (fun j => inversion sigma L1 j)))
                 (sum_fin n.+2 (fun j => inversion sigma L2 j)) = true).
    rewrite (sum_fin_ext n.+2 _ _ row_l2), sum_fin_zero.
    rewrite (sum_fin_ext n _ (fun _ => 0)
               (fun k => sum_fin_ext n.+2 _ _ (row_rest k) @ sum_fin_zero n.+2)), sum_fin_zero.
    change (xorb (xorb false (xorb (xorb (sum_fin n (fun k => inversion sigma L1 (inl (inl k))))
                                         (inversion sigma L1 L1)) (inversion sigma L1 L2))) false = true).
    rewrite (sum_fin_ext n _ (fun _ => 0) row_l1), sum_fin_zero.
    unfold inversion. rewrite swap_l, swap_r.
    change (xorb (xorb false (xorb (xorb false (andb (nat_ltb n n) (nat_ltb (S n) (S n))))
                                   (andb (nat_ltb n (S n)) (nat_ltb n (S n))))) false = true).
    rewrite nat_ltb_irrefl, nat_ltb_succ. reflexivity.
  Qed.

End LastTwo.

Section Transposition.

  Context `{Funext}.

  Lemma sign_swap_replace {n : nat} (a b c : Fin n) (nab : a <> b) (nac : a <> c) (nbc : b <> c)
    : sign (swap a c) = sign (swap a b).
  Proof. rewrite <- (swap_conj a b c nab nac nbc). exact (sign_conj _ _). Qed.

  Lemma sign_swap_comm {n : nat} (a b : Fin n) : sign (swap a b) = sign (swap b a).
  Proof. exact (ap sign (swap_comm a b)). Qed.

  Lemma sign_swap_last {n : nat} (a : Fin n.+2) (na : a <> fin_last) : sign (swap a fin_last) = true.
  Proof.
    destruct (dec_paths a (inl fin_last : Fin n.+2)) as [p | d].
    - rewrite p. exact (sign_last_two n).
    - refine (sign_swap_comm _ _ @ _).
      refine (sign_swap_replace fin_last (inl fin_last : Fin n.+2) a _ (fun q => na q^) (fun q => d q^) @ _).
      + exact (fun q => inl_ne_inr _ _ q^).
      + exact (sign_swap_comm _ _ @ sign_last_two n).
  Qed.

  Theorem sign_swap {n : nat} (a b : Fin n) : a <> b -> sign (swap a b) = true.
  Proof.
    intro nab. destruct n as [| [| n]].
    - destruct a.
    - destruct a as [[] | []], b as [[] | []]. destruct (nab idpath).
    - destruct (dec_paths b fin_last) as [p | nb].
      + rewrite p in *. exact (sign_swap_last a nab).
      + destruct (dec_paths a fin_last) as [p | na].
        * rewrite p in *. exact (sign_swap_comm _ _ @ sign_swap_last b nb).
        * refine (sign_swap_replace a fin_last b na nab (fun q => nb q^) @ _).
          exact (sign_swap_last a na).
  Qed.

  Lemma sign_swap_r {n : nat} (a b : Fin n) (q : a <> b) (s : perm (Fin n))
    : sign (perm_op s (swap a b)) = negb (sign s).
  Proof. rewrite sign_compose, (sign_swap a b q). destruct (sign s); reflexivity. Qed.

End Transposition.
