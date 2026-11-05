(** The wedge of [Tensor/Wedge] is associative. Both bracketings of
    [a ∧ b ∧ c], for [a], [b], [c] on families of [k], [l] and [m]
    vectors, equal [1 / (k! l! m!)] times the signed sum, over every
    permutation [u] of the [k + l + m] places, of [a], [b] and [c] at the
    three blocks of [v ∘ u]. For [(a ∧ b) ∧ c] the inner wedge is a sum
    over the permutations [t] of the low [l + k] places; extended by the
    identity on the high block ([Tensor/PermExtend]), [s ∘ t] runs once
    over all permutations for each [t], with the sign of [s] times that
    of [t], so the double sum is [(l + k)!] times the full one. The other
    bracketing is the same with the high block, and the order-preserving
    comparison of [(m + l) + k] with [m + (l + k)] matches the blocks,
    which reindexes the full sum by conjugation.

    Original. Absorbing the inner alternation into the outer sum is the
    argument the section 24 hint attributes to Spivak, *Calculus on
    Manifolds*, chapter 4; Spivak was not read, and nothing here is
    taken from it.

    Contents:
    1. The right bracketing as one sum
    2. The left bracketing as one sum
    3. Associativity
    4. Examples

    Layer: Tensor.
    Dependencies: Wedge, PermExtend, BlockSign; LinearAlgebra PermSum;
    Analysis TaylorPoly; Algebra SymmetricGroup, Sign, PairSums;
    Combinatorics FiniteTypes, FiniteSum, FiniteSumTypes, FiniteSumRing,
    FinArith; Reals Axioms, Derived, Ring, Order; Hierarchy Operations,
    Notations, Monoid, Ring, FinSets; HoTT Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring.
From Quince.Reals Require Import Axioms Derived Ring Order.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes
  FiniteSumRing FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign PairSums.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Wedge BlockSign PermExtend.
From Stdlib Require Import Setoid Morphisms Ring Field.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** [ring_paths] compares its atoms syntactically, and the factors here
    differ in hidden [Fin] indices ([nat_add l k] against [l + k]); the
    regroupings are stated once and applied up to conversion. *)
Lemma mult_regroup_r (S T A B C : R) : S * ((T * (A * B)) * C) = S * T * (A * (B * C)).
Proof. ring_paths. Qed.

(** The constants of the two bracketings agree. *)
Lemma fact_regroup (x y z w X : R) (hx : x <> 0) (hy : y <> 0) (hz : z <> 0) (hw : w <> 0)
  : / (w * z) * (/ (x * y) * (w * X)) = / (x * y * z) * X.
Proof.
  field_paths. repeat split; intro e; apply Req_paths in e;
    first [destruct (hx e) | destruct (hy e) | destruct (hz e) | destruct (hw e)].
Qed.

Lemma mult_regroup_l (S T A B C : R) : S * (A * (T * (B * C))) = S * T * (A * (B * C)).
Proof. ring_paths. Qed.

Lemma fact_regroup_l (x y z w X : R) (hx : x <> 0) (hy : y <> 0) (hz : z <> 0) (hw : w <> 0)
  : / (z * w) * (/ (x * y) * (w * X)) = / (z * x * y) * X.
Proof.
  field_paths. repeat split; intro e; apply Req_paths in e;
    first [destruct (hx e) | destruct (hy e) | destruct (hz e) | destruct (hw e)].
Qed.

(** * 1. The right bracketing as one sum *)

Section Right.

  Context `{Funext} {V : Type} {k l m : nat}
    (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R) (c : (Fin m -> V) -> R).

  (** The three blocks of [Fin (m + (l + k))], low to high. *)
  Definition assoc_term_r (v : Fin (m + (l + k))%nat -> V) (u : perm (Fin (m + (l + k))%nat))
    : R
    := sign_ring u
       * (a (fun i => v (u (equiv_fin_add m (l + k) (inr (equiv_fin_add l k (inr i))))))
          * (b (fun j => v (u (equiv_fin_add m (l + k) (inr (equiv_fin_add l k (inl j))))))
             * c (fun h => v (u (equiv_fin_add m (l + k) (inl h)))))).

  Lemma wedge_alt_assoc_r_term (v : Fin (m + (l + k))%nat -> V)
    (s : perm (Fin (m + (l + k))%nat))
    : sign_ring s * (wedge_alt a b (fun i => v (s (equiv_fin_add m (l + k) (inr i))))
                     * c (fun h => v (s (equiv_fin_add m (l + k) (inl h)))))
      = / (Rfact k * Rfact l)
        * fsum (fun t : perm (Fin (l + k)%nat) =>
            assoc_term_r v (perm_op s (perm_ext_r m (l + k)%nat t))).
  Proof.
    unfold wedge_alt.
    set (C := c (fun h => v (s (equiv_fin_add m (l + k) (inl h))))).
    match goal with |- _ * ((?d * fsum ?T) * _) = _ =>
      transitivity (d * (sign_ring s * (fsum T * C))); [ring_paths |] end.
    rewrite (fsum_mult_r _ C), (fsum_mult_l (sign_ring s)). apply ap. apply fsum_ext. intro t.
    unfold assoc_term_r. rewrite sign_ring_compose, sign_ring_perm_ext_r.
    change (perm_op s (perm_ext_r m (l + k) t) ?x) with (s (perm_ext_r m (l + k) t x)).
    set (E := equiv_fin_add m (l + k)). set (F := equiv_fin_add l k).
    assert (pa : (fun i => v (s (perm_ext_r m (l + k) t (E (inr (F (inr i)))))))
                 = fun i => v (s (E (inr (t (F (inr i)))))))
      by (apply path_forall; intro i; unfold E; rewrite perm_ext_r_inr; reflexivity).
    assert (pb : (fun j => v (s (perm_ext_r m (l + k) t (E (inr (F (inl j)))))))
                 = fun j => v (s (E (inr (t (F (inl j)))))))
      by (apply path_forall; intro j; unfold E; rewrite perm_ext_r_inr; reflexivity).
    assert (pc : (fun h => v (s (perm_ext_r m (l + k) t (E (inl h)))))
                 = fun h => v (s (E (inl h))))
      by (apply path_forall; intro h; unfold E; rewrite perm_ext_r_inl; reflexivity).
    rewrite pa, pb, pc. unfold C, E, F. exact (mult_regroup_r _ _ _ _ _).
  Qed.

  Lemma wedge_alt_assoc_r (v : Fin (m + (l + k))%nat -> V)
    : wedge_alt (wedge_alt a b) c v
      = / (Rfact k * Rfact l * Rfact m) * fsum (assoc_term_r v).
  Proof.
    unfold wedge_alt at 1.
    rewrite (fsum_ext _ _ (wedge_alt_assoc_r_term v)).
    rewrite <- (fsum_mult_l (/ (Rfact k * Rfact l))).
    rewrite (fsum_swap (fun s t => assoc_term_r v (perm_op s (perm_ext_r m (l + k)%nat t)))).
    rewrite (fsum_ext _ (fun _ => fsum (assoc_term_r v))
               (fun t => fsum_equiv (equiv_perm_op_r (perm_ext_r m (l + k)%nat t))
                           (assoc_term_r v))).
    rewrite fsum_perm_const.
    exact (fact_regroup _ _ _ _ _ (Rlt_neq _ (Rfact_pos k)) (Rlt_neq _ (Rfact_pos l))
             (Rlt_neq _ (Rfact_pos m)) (Rlt_neq _ (Rfact_pos (l + k)%nat))).
  Qed.

End Right.

(** * 2. The left bracketing as one sum *)

Section Left.

  Context `{Funext} {V : Type} {k l m : nat}
    (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R) (c : (Fin m -> V) -> R).

  (** The three blocks of [Fin ((m + l) + k)], low to high. *)
  Definition assoc_term_l (w : Fin ((m + l) + k)%nat -> V) (u : perm (Fin ((m + l) + k)%nat))
    : R
    := sign_ring u
       * (a (fun i => w (u (equiv_fin_add (m + l) k (inr i))))
          * (b (fun j => w (u (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inr j))))))
             * c (fun h => w (u (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inl h)))))))).

  Lemma wedge_alt_assoc_l_term (w : Fin ((m + l) + k)%nat -> V)
    (s : perm (Fin ((m + l) + k)%nat))
    : sign_ring s * (a (fun i => w (s (equiv_fin_add (m + l) k (inr i))))
                     * wedge_alt b c (fun j => w (s (equiv_fin_add (m + l) k (inl j)))))
      = / (Rfact l * Rfact m)
        * fsum (fun t : perm (Fin (m + l)%nat) =>
            assoc_term_l w (perm_op s (perm_ext_l (m + l)%nat k t))).
  Proof.
    unfold wedge_alt.
    set (A := a (fun i => w (s (equiv_fin_add (m + l) k (inr i))))).
    match goal with |- _ * (_ * (?d * fsum ?T)) = _ =>
      transitivity (d * (sign_ring s * (A * fsum T))); [ring_paths |] end.
    rewrite (fsum_mult_l A), (fsum_mult_l (sign_ring s)). apply ap. apply fsum_ext. intro t.
    unfold assoc_term_l. rewrite sign_ring_compose, sign_ring_perm_ext_l.
    change (perm_op s (perm_ext_l (m + l) k t) ?x) with (s (perm_ext_l (m + l) k t x)).
    assert (pa : (fun i => w (s (perm_ext_l (m + l) k t (equiv_fin_add (m + l) k (inr i)))))
                 = fun i => w (s (equiv_fin_add (m + l) k (inr i))))
      by (apply path_forall; intro i; rewrite perm_ext_l_inr; reflexivity).
    assert (pb : (fun j => w (s (perm_ext_l (m + l) k t
                                  (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inr j)))))))
                 = fun j => w (s (equiv_fin_add (m + l) k (inl (t (equiv_fin_add m l (inr j)))))))
      by (apply path_forall; intro j; rewrite perm_ext_l_inl; reflexivity).
    assert (pc : (fun h => w (s (perm_ext_l (m + l) k t
                                  (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inl h)))))))
                 = fun h => w (s (equiv_fin_add (m + l) k (inl (t (equiv_fin_add m l (inl h)))))))
      by (apply path_forall; intro h; rewrite perm_ext_l_inl; reflexivity).
    rewrite pa, pb, pc. unfold A. exact (mult_regroup_l _ _ _ _ _).
  Qed.

  Lemma wedge_alt_assoc_l (w : Fin ((m + l) + k)%nat -> V)
    : wedge_alt a (wedge_alt b c) w
      = / (Rfact k * Rfact l * Rfact m) * fsum (assoc_term_l w).
  Proof.
    unfold wedge_alt at 1.
    rewrite (fsum_ext _ _ (wedge_alt_assoc_l_term w)).
    rewrite <- (fsum_mult_l (/ (Rfact l * Rfact m))).
    rewrite (fsum_swap (fun s t => assoc_term_l w (perm_op s (perm_ext_l (m + l)%nat k t)))).
    rewrite (fsum_ext _ (fun _ => fsum (assoc_term_l w))
               (fun t => fsum_equiv (equiv_perm_op_r (perm_ext_l (m + l)%nat k t))
                           (assoc_term_l w))).
    rewrite fsum_perm_const.
    exact (fact_regroup_l _ _ _ _ _ (Rlt_neq _ (Rfact_pos l)) (Rlt_neq _ (Rfact_pos m))
             (Rlt_neq _ (Rfact_pos k)) (Rlt_neq _ (Rfact_pos (m + l)%nat))).
  Qed.

End Left.

(** * 3. Associativity *)

Section Assoc.

  Context `{Funext} {V : Type} {k l m : nat}.

  (** The order-preserving comparison of [(m + l) + k] with [m + (l + k)]
      carries each block of the left bracketing to the same block of the
      right one. *)
  Let T : Fin ((m + l) + k)%nat <~> Fin (m + (l + k))%nat
    := equiv_transport Fin (nat_add_assoc m l k)^.

  Lemma assoc_pos_a (i : Fin k)
    : T (equiv_fin_add (m + l) k (inr i))
      = equiv_fin_add m (l + k) (inr (equiv_fin_add l k (inr i))).
  Proof.
    apply fin_to_nat_inj. unfold T. cbn [equiv_transport equiv_fun].
    rewrite fin_to_nat_transport, !fin_to_nat_fin_add_inr. reflexivity.
  Qed.

  Lemma assoc_pos_b (j : Fin l)
    : T (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inr j))))
      = equiv_fin_add m (l + k) (inr (equiv_fin_add l k (inl j))).
  Proof.
    apply fin_to_nat_inj. unfold T. cbn [equiv_transport equiv_fun].
    rewrite fin_to_nat_transport, fin_to_nat_fin_add_inl, !fin_to_nat_fin_add_inr,
      fin_to_nat_fin_add_inl.
    reflexivity.
  Qed.

  Lemma assoc_pos_c (h : Fin m)
    : T (equiv_fin_add (m + l) k (inl (equiv_fin_add m l (inl h))))
      = equiv_fin_add m (l + k) (inl h).
  Proof.
    apply fin_to_nat_inj. unfold T. cbn [equiv_transport equiv_fun].
    rewrite fin_to_nat_transport, !fin_to_nat_fin_add_inl.
    rewrite nat_add_assoc, (nat_add_comm k l). reflexivity.
  Qed.

  Lemma assoc_pos_inv {x : Fin ((m + l) + k)%nat} {y : Fin (m + (l + k))%nat}
    (p : T x = y) : T^-1 y = x.
  Proof. destruct p. exact (eissect T x). Qed.

  (** Associativity: the family [v] of [m + (l + k)] vectors read in
      [Fin ((m + l) + k)] by the order-preserving comparison. *)
  Theorem wedge_alt_assoc (a : (Fin k -> V) -> R) (b : (Fin l -> V) -> R)
    (c : (Fin m -> V) -> R) (v : Fin (m + (l + k))%nat -> V)
    : wedge_alt a (wedge_alt b c) (fun i => v (transport Fin (nat_add_assoc m l k)^ i))
      = wedge_alt (wedge_alt a b) c v.
  Proof.
    rewrite wedge_alt_assoc_l, wedge_alt_assoc_r. apply ap.
    rewrite <- (fsum_equiv (equiv_conj T) (assoc_term_r a b c v)).
    apply fsum_ext. intro u. unfold assoc_term_l, assoc_term_r.
    rewrite (sign_ring_conj (nat_add_assoc m l k)^ T u).
    change (equiv_conj T u ?x) with (T (u (T^-1 x))).
    rewrite (path_forall _ _ (fun i => ap (fun z => v (T (u z))) (assoc_pos_inv (assoc_pos_a i)))),
      (path_forall _ _ (fun j => ap (fun z => v (T (u z))) (assoc_pos_inv (assoc_pos_b j)))),
      (path_forall _ _ (fun h => ap (fun z => v (T (u z))) (assoc_pos_inv (assoc_pos_c h)))).
    reflexivity.
  Qed.

End Assoc.

(** * 4. Examples *)

Section Examples.

  Context `{Funext} {V : Type}.

  (** At the identity, the full term of either bracketing is the product
      of the three factors. *)
  Example assoc_term_r_id (x y z : R) (v : Fin 3 -> V)
    : assoc_term_r (k := 1) (l := 1) (m := 1) (fun _ => x) (fun _ => y) (fun _ => z) v perm_id
      = 1 * (x * (y * z)) := idpath.
  Example assoc_term_l_id (x y z : R) (v : Fin 3 -> V)
    : assoc_term_l (k := 1) (l := 1) (m := 1) (fun _ => x) (fun _ => y) (fun _ => z) v perm_id
      = 1 * (x * (y * z)) := idpath.

  (** Three maps on single vectors. *)
  Example wedge_alt_assoc_1 (a b c : (Fin 1 -> V) -> R) (v : Fin 3 -> V)
    : wedge_alt a (wedge_alt b c) (fun i => v (transport Fin (nat_add_assoc 1 1 1)^ i))
      = wedge_alt (wedge_alt a b) c v
    := wedge_alt_assoc a b c v.

End Examples.
