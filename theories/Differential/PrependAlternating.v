(** Moving a vector to the first slot. For [b] multilinear and
    alternating on [k + 1] vectors, putting [vᵢ] first and the others
    after it in order changes [b v] by the sign [(-1)^i]
    ([alternating_prepend_skip]); summed over [i] with that sign, the
    [k + 1] terms are each [b v] ([alternating_prepend_sum]). A map
    multilinear and alternating on [k + 1] vectors stays so on the last
    [k] with the first fixed ([multilinear_fprepend_fixed],
    [alternating_fprepend_fixed]). The places of [Fin k.+2] are
    [fin_zero] and the places [fskip k.+1 fin_zero i] after it
    ([sum_fin_first]), and skipping such a place in [fprepend a v]
    skips [i] in [v] ([fprepend_skip_skip]): that is how [d w] reads
    [fprepend a v] in the homotopy formula (Differential/Poincare).

    Original; the sign is obtained from Tensor/WedgeOne's [tlw_skip]
    (sending [vᵢ] last) applied twice.

    Contents:
    1. The places after the first
    2. Maps with the first vector fixed
    3. The sign of moving a vector first
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat FinTranspose Operations Notations Update CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Tensor Require Import Multilinear Alternating WedgeOne.
From Quince.Differential Require Import VecInsert VecPrepend.

Local Open Scope hierarchy_scope.

(** * 1. The places after the first *)

Lemma fskip_inj (k : nat) (i : Fin k.+1) (q q' : Fin k) (p : fskip k i q = fskip k i q') : q = q'.
Proof.
  apply (path_sum_inl Unit).
  exact ((fpick_skip k i q)^ @ ap (fpick k i) p @ fpick_skip k i q').
Qed.

Lemma fin_to_nat_fskip_zero (k : nat) (q : Fin k)
  : fin_to_nat (fskip k fin_zero q) = (fin_to_nat q).+1%nat.
Proof.
  induction k as [| k IH]; [destruct q |].
  destruct q as [q | []].
  - exact (IH q).
  - reflexivity.
Qed.

Lemma sum_fin_first `{ua : Univalence} (k : nat) (f : Fin k.+1 -> R)
  : sum_fin k.+1 f = f fin_zero + sum_fin k (fun q => f (fskip k fin_zero q)).
Proof.
  induction k as [| k IH].
  - cbn. cring_paths.
  - change (sum_fin k.+1 (fun q => f (inl q)) + f (inr tt)
            = f fin_zero + (sum_fin k (fun q => f (fskip k.+1 fin_zero (inl q)))
                            + f (fskip k.+1 fin_zero (inr tt)))).
    rewrite (IH (fun q => f (inl q))). cbn. cring_paths.
Qed.

Lemma fskip_succ_zero (k : nat) (i : Fin k.+1)
  : fskip k.+1 (fskip k.+1 fin_zero i) fin_zero = fin_zero.
Proof.
  induction k as [| k IH].
  - destruct i as [[] | []]. reflexivity.
  - destruct i as [i | []].
    + exact (ap inl (IH i)).
    + reflexivity.
Qed.

Lemma fskip_succ_succ (k : nat) (i : Fin k.+1) (q : Fin k)
  : fskip k.+1 (fskip k.+1 fin_zero i) (fskip k fin_zero q)
    = fskip k.+1 fin_zero (fskip k i q).
Proof.
  induction k as [| k IH]; [destruct q |].
  destruct i as [i | []], q as [q | []]; try reflexivity.
  - exact (ap inl (IH i q)).
Qed.

(** Skipping the place after [i] in [fprepend a v] skips [i] in [v]. *)
Lemma fprepend_skip_skip {V : Type} {k : nat} (a : V) (v : Fin k.+1 -> V) (i : Fin k.+1)
  (l : Fin k.+1)
  : fprepend a v (fskip k.+1 (fskip k.+1 fin_zero i) l) = fprepend a (fun q => v (fskip k i q)) l.
Proof.
  revert l. refine (fskip_cases k fin_zero _ _ _).
  - rewrite fskip_succ_zero, !fprepend_zero. reflexivity.
  - intro q. rewrite fskip_succ_succ, !fprepend_skip. reflexivity.
Qed.

Section Prepend.

  (** * 2. Maps with the first vector fixed *)

  Lemma fprepend_update_skip
      `{H : Funext} {V : Type} {k : nat} (a : V) (u : Fin k -> V) (i : Fin k) (x : V)
    : fprepend a (update u i x) = update (fprepend a u) (fskip k fin_zero i) x.
  Proof.
    apply path_forall. refine (fskip_cases k fin_zero _ _ _).
    - rewrite fprepend_zero, update_other, fprepend_zero; [reflexivity |].
      exact (fskip_neq k fin_zero i).
    - intro q. rewrite fprepend_skip. destruct (dec_paths i q) as [p | n].
      + destruct p. rewrite !update_same. reflexivity.
      + rewrite !update_other, fprepend_skip; [reflexivity | | exact n].
        intro r. exact (n (fskip_inj k fin_zero i q r)).
  Qed.

  Lemma multilinear_fprepend_fixed
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Scalar R V}
      {k : nat} (b : (Fin k.+1 -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} (a : V)
    : IsMultilinear (R := R) (M := fun _ => V) (fun u : Fin k -> V => b (fprepend a u)).
  Proof.
    constructor.
    - intros u i x y. cbn. rewrite !fprepend_update_skip. rapply multilinear_plus.
    - intros u i r x. cbn. rewrite !fprepend_update_skip. rapply multilinear_scalar.
  Qed.

  Lemma alternating_fprepend_fixed
      {V : Type} {k : nat} (b : (Fin k.+1 -> V) -> R) `{!IsAlternating b} (a : V)
    : IsAlternating (fun u : Fin k -> V => b (fprepend a u)).
  Proof.
    intros u p q n e.
    refine (alternating_eq b _ (fskip k fin_zero p) (fskip k fin_zero q)
              (fun r => n (fskip_inj k fin_zero p q r)) _).
    rewrite !fprepend_skip. exact e.
  Qed.

  (** * 3. The sign of moving a vector first *)

  (** Sending [vᵢ] last, after the others in order. *)
  Lemma alternating_snoc_skip `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Scalar R V}
      {k : nat} (b : (Fin k.+1 -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (v : Fin k.+1 -> V) (i : Fin k.+1)
    : b (fun y : Fin k.+1 => match y with inl j => v (fskip k i j) | inr _ => v i end)
      = pow (- 1) (k - fin_to_nat i)%nat * b v.
  Proof.
    set (t := fin_transpose_last_with k i).
    pose proof (tlw_skip (fun u => b (fun y : Fin k.+1 => match y with inl j => u j | inr _ => v i end))
                  (IsMultilinear0 := snoc_multilinear b (v i))
                  (IsAlternating0 := snoc_alternating b (v i)) v i) as h.
    cbn beta in h.
    assert (e : (fun y : Fin k.+1 => match y with inl j => v (t (inl j)) | inr _ => v i end)
                = fun y => v (t y)).
    { apply path_forall; intros [j | []]; [reflexivity |].
      unfold t. rewrite fin_transpose_last_with_last. reflexivity. }
    change (fin_transpose_last_with k i) with t in h.
    rewrite e, (alternating_perm b t v) in h.
    change (scalar (sign_ring t) ?y) with (sign_ring (R := R) t * y) in h.
    set (B := b (fun y : Fin k.+1 => match y with inl j => v (fskip k i j) | inr _ => v i end)) in *.
    set (p := pow (-1) (k - fin_to_nat i)) in *.
    (** [h] is [sign t * (sign t * b v) = p * B], and both signs square to [1]. *)
    transitivity ((p * p) * B); [unfold p; rewrite pow_neg_one_sq; cring_paths |].
    transitivity (p * (p * B)); [cring_paths |].
    rewrite <- h. transitivity (p * ((sign_ring (R := R) t * sign_ring t) * b v)); [cring_paths |].
    rewrite sign_ring_sq. cring_paths.
  Qed.

  Lemma alternating_prepend_skip `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Scalar R V}
      {k : nat} (b : (Fin k.+1 -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (v : Fin k.+1 -> V) (i : Fin k.+1)
    : b (fprepend (v i) (fun q => v (fskip k i q))) = pow (- 1) (fin_to_nat i) * b v.
  Proof.
    (** Send [vᵢ] last from [v], and the first vector last from [u]: the
        two results agree. *)
    set (u := fprepend (v i) (fun q => v (fskip k i q))).
    pose proof (alternating_snoc_skip b u fin_zero) as h0.
    assert (e : (fun y : Fin k.+1 => match y with
                   | inl j => u (fskip k fin_zero j) | inr _ => u fin_zero end)
                = (fun y : Fin k.+1 => match y with inl j => v (fskip k i j) | inr _ => v i end)).
    { apply path_forall; intros [j | []]; unfold u;
        [exact (fprepend_skip _ (fun q => v (fskip k i q)) j) | apply fprepend_zero]. }
    rewrite e, (alternating_snoc_skip b v i), path_nat_fin_zero, nat_sub_zero_r in h0.
    pose proof (nat_add_sub_l_cancel (leq_pred' (is_bounded_fin_to_nat i))) as hk.
    set (p := pow (-1) (k - fin_to_nat i)) in *.
    assert (ek : pow (-1) k = p * pow (-1) (fin_to_nat i))
      by (unfold p; rewrite <- pow_plus, hk; reflexivity).
    rewrite ek in h0.
    transitivity ((pow (-1) k * pow (-1) k) * b u); [rewrite pow_neg_one_sq; cring_paths |].
    rewrite ek.
    transitivity (p * pow (-1) (fin_to_nat i) * (p * pow (-1) (fin_to_nat i) * b u)); [cring_paths |].
    rewrite <- h0. transitivity ((p * p) * pow (-1) (fin_to_nat i) * b v); [cring_paths |].
    unfold p; rewrite pow_neg_one_sq; cring_paths.
  Qed.

  (** With the signs, each of the [k + 1] terms is [b v]. *)
  Lemma alternating_prepend_sum `{ua : Univalence}
      `{H : Funext} {V : Type} `{H0 : Plus V} `{H1 : Scalar R V}
      {k : nat} (b : (Fin k.+1 -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b} (v : Fin k.+1 -> V)
    : sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i) * b (fprepend (v i) (fun q => v (fskip k i q))))
      = INR k.+1 * b v.
  Proof.
    rewrite INR_of_nat, <- sum_fin_const.
    apply sum_fin_ext; intro i. rewrite (alternating_prepend_skip b v i).
    transitivity ((pow (- 1) (fin_to_nat i) * pow (- 1) (fin_to_nat i)) * b v); [cring_paths |].
    rewrite pow_neg_one_sq. cring_paths.
  Qed.

End Prepend.

(** * 4. Examples *)

(** In [Fin 3], the place after [0] is [1], and skipping it leaves [0]. *)
Example fskip_succ_zero_three : fskip 2 (fskip 2 fin_zero fin_zero) fin_zero = fin_zero
  := idpath.

Example fin_to_nat_fskip_zero_three : fin_to_nat (fskip 2 fin_zero (fin_zero : Fin 2)) = 1%nat
  := idpath.
