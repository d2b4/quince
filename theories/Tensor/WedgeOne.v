(** The wedge of a [k]-form and a [1]-form, expanded along the place the
    [1]-form reads: for [b] multilinear and alternating on [k] vectors and
    any [a] on one vector,
    [(b ∧ a)(v) = Σᵢ (-1)^(k-i) b(v without i) a(vᵢ)]
    ([wedge_alt_one_skip]), and so
    [(a ∧ b)(v) = Σᵢ (-1)^i a(vᵢ) b(v without i)] ([wedge_alt_one]),
    the vectors read in [Fin k.+1] by the order-preserving comparison.
    [fskip k i] is the order-preserving map [Fin k -> Fin k.+1] that
    misses [i].

    WedgeOneLast expands [b ∧ a] along the transpositions [τᵢ] of [i]
    with the last place, [Σᵢ sgn(τᵢ) b(v ∘ τᵢ ∘ inl) a(vᵢ)]. By induction
    on [k], fixing the last vector of [b],
    [sgn(τᵢ) b(v ∘ τᵢ ∘ inl) = (-1)^(k-i) b(v ∘ fskip k i)] ([tlw_skip]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), proof of Theorem 5.11, p. 70 (read on the rendered
    page): [d (gᵢ dt₁ ⋯ d̂tᵢ ⋯ dt_k) = (-1)^(i+1) ∂gᵢ/∂tᵢ dt₁ ⋯ dt_k],
    the case of this expansion that Stokes's theorem uses.

    Contents:
    1. Skipping a place
    2. The expansion along [fskip]
    3. Examples

    Layer: Tensor.
    Dependencies: WedgeOneLast, WedgeComm, Wedge, PermExtend, BlockSign,
    Alternating, Multilinear; Analysis TaylorPoly; LinearAlgebra PermSum;
    Algebra Transpositions, SymmetricGroup, Sign, Module; Combinatorics
    FiniteTypes, ListSum, FiniteSum, FiniteSumTypes, FiniteSumRing,
    FinArith; Reals Axioms, Ring, Pow; Hierarchy FinSets, Operations,
    Notations, Monoid, Ring, Update, FinTranspose, FinEquiv, FinNat; HoTT
    Basics, Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinNat Operations Notations Monoid Ring Update
  FinTranspose FinEquiv.
From Quince.Reals Require Import Axioms Ring Pow.
From Quince.Combinatorics Require Import FiniteTypes ListSum FiniteSum FiniteSumTypes FiniteSumRing
  FinArith.
From Quince.Algebra Require Import SymmetricGroup Sign Module Transpositions.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import TaylorPoly.
From Quince.Tensor Require Import Multilinear Alternating Wedge BlockSign PermExtend WedgeComm
  WedgeOneLast.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Skipping a place *)

(** [fskip k i] misses [i] and keeps the order. *)
Fixpoint fskip (k : nat) : Fin k.+1 -> Fin k -> Fin k.+1
  := match k return Fin k.+1 -> Fin k -> Fin k.+1 with
     | O => fun _ j => inl j
     | S k' => fun i j => match i with
         | inr _ => inl j
         | inl i' => match j with
             | inl j' => inl (fskip k' i' j')
             | inr _ => inr tt
             end
         end
     end.

Lemma fskip_last (k : nat) (j : Fin k) : fskip k (inr tt) j = inl j.
Proof. destruct k; reflexivity. Qed.

(** * 2. The expansion along [fskip] *)

Section Skip.

  Context `{Funext} {V : Type} `{Plus V} `{Scalar R V}.

  (** A map on [k.+1] vectors with the last one fixed. *)
  Lemma snoc_update {k : nat} (u : Fin k -> V) (c : V) (i : Fin k) (x : V)
    : (fun y : Fin k.+1 => match y with inl j => update u i x j | inr _ => c end)
      = update (fun y : Fin k.+1 => match y with inl j => u j | inr _ => c end)
          (inl i : Fin k.+1) x.
  Proof.
    apply path_forall. intros [j | []]; rewrite !update_const.
    - destruct (dec_paths i j) as [p | n];
        match goal with |- _ = match ?d with _ => _ end => destruct d as [q | m] end;
        [reflexivity | elim (m (ap inl p)) | elim (n (path_sum_inl _ q)) | reflexivity].
    - match goal with |- _ = match ?d with _ => _ end => destruct d as [q | _] end;
        [elim (inl_ne_inr _ _ q) | reflexivity].
  Qed.

  Lemma snoc_multilinear {k : nat} (b : (Fin k.+1 -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} (c : V)
    : IsMultilinear (R := R) (M := fun _ => V)
        (fun u : Fin k -> V => b (fun y : Fin k.+1 => match y with inl j => u j | inr _ => c end)).
  Proof.
    constructor.
    - intros u i x y. cbn. rewrite !snoc_update. rapply multilinear_plus.
    - intros u i r x. cbn. rewrite !snoc_update. rapply multilinear_scalar.
  Qed.

  Lemma snoc_alternating {k : nat} (b : (Fin k.+1 -> V) -> R) `{!IsAlternating b} (c : V)
    : IsAlternating
        (fun u : Fin k -> V => b (fun y : Fin k.+1 => match y with inl j => u j | inr _ => c end)).
  Proof.
    intros u a a' n e. exact (alternating_eq b _ (inl a) (inl a') (fun q => n (path_sum_inl _ q)) e).
  Qed.

  (** The last vector: no transposition and nothing to reorder. *)
  Lemma tlw_skip_last {k : nat} (b : (Fin k -> V) -> R) (v : Fin k.+1 -> V)
    : sign_ring (fin_transpose_last_with k (inr tt))
        * b (fun j => v (fin_transpose_last_with k (inr tt) (inl j)))
      = pow (- 1) (k - fin_to_nat (inr tt : Fin k.+1))%nat * b (fun j => v (fskip k (inr tt) j)).
  Proof.
    rewrite sign_ring_tlw_last.
    assert (e : (k - fin_to_nat (inr tt : Fin k.+1))%nat = 0%nat).
    { cbn. clear b v. induction k as [| k IHk]; [reflexivity | exact IHk]. }
    rewrite e. apply ap. apply ap. apply path_forall. intro j.
    rewrite fin_transpose_last_with_last_other, fskip_last. reflexivity.
  Qed.

  (** Reading [v] through the transposition of [i] with the last place
      is reading it through [fskip k i] after a cycle of the places from
      [i] on, of sign [(-1)^(k-i)] relative to the transposition's.
      Induction on [k], with the last vector of [b] fixed. *)
  Lemma tlw_skip {k : nat} (b : (Fin k -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (v : Fin k.+1 -> V) (i : Fin k.+1)
    : sign_ring (fin_transpose_last_with k i) * b (fun j => v (fin_transpose_last_with k i (inl j)))
      = pow (- 1) (k - fin_to_nat i)%nat * b (fun j => v (fskip k i j)).
  Proof.
    revert b IsMultilinear0 IsAlternating0 v i.
    induction k as [| k IH]; intros b mb ab v [i | []]; try exact (tlw_skip_last b v);
      [destruct i |].
    rewrite sign_ring_tlw_inl.
    pose proof (IH _ (snoc_multilinear b (v (inr tt))) (snoc_alternating b (v (inr tt)))
                  (fun y => v (inl y)) i) as h.
    cbn beta in h.
    set (G := fun j : Fin k.+1 => v (fin_transpose_last_with k.+1 (inl i) (inl j))).
    assert (eF : (fun y : Fin k.+1 => match y with
                   | inl j => v (inl (fin_transpose_last_with k i (inl j)))
                   | inr _ => v (inr tt) end)
                 = fun x => G (fin_transpose_last_with k i x)).
    { apply path_forall. intros [j | []]; unfold G.
      - rewrite (fin_transpose_last_with_rest k.+1 (inl i) (fin_transpose_last_with k i (inl j))).
        1: reflexivity.
        intro q. apply path_sum_inl in q. apply (inl_ne_inr j tt).
        apply (equiv_inj (fin_transpose_last_with k i)).
        rewrite <- q, fin_transpose_last_with_last. reflexivity.
      - rewrite fin_transpose_last_with_last, fin_transpose_last_with_with. reflexivity. }
    assert (eS : (fun y : Fin k.+1 => match y with
                   | inl j => v (inl (fskip k i j))
                   | inr _ => v (inr tt) end)
                 = fun j => v (fskip k.+1 (inl i) j))
      by (apply path_forall; intros [j | []]; reflexivity).
    rewrite eF, eS in h. rewrite (alternating_perm b (fin_transpose_last_with k i) G) in h.
    change (scalar (sign_ring (fin_transpose_last_with k i)) ?y)
      with (sign_ring (R := R) (fin_transpose_last_with k i) * y) in h.
    assert (hG : b G = pow (-1) (k - fin_to_nat i)
                       * b (fun j : Fin k.+1 => v (fskip k.+1 (inl i) j))).
    { rewrite <- h.
      transitivity ((sign_ring (R := R) (fin_transpose_last_with k i)
                     * sign_ring (fin_transpose_last_with k i)) * b G);
        [rewrite sign_ring_sq; ring_paths | ring_paths]. }
    change (fin_to_nat (inl i : Fin k.+2)) with (fin_to_nat i).
    rewrite (nat_sub_succ_l _ _ (leq_pred' (is_bounded_fin_to_nat i))), pow_S, hG. ring_paths.
  Qed.

  (** [(b ∧ a)(v) = Σᵢ (-1)^(k-i) b(v without i) a(vᵢ)]. *)
  Theorem wedge_alt_one_skip {k : nat} (b : (Fin k -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (a : (Fin 1 -> V) -> R) (v : Fin k.+1 -> V)
    : wedge_alt (k := k) (l := 1) b a v
      = sum_fin k.+1 (fun i => pow (- 1) (k - fin_to_nat i)%nat
          * (b (fun j => v (fskip k i j)) * a (fun _ => v i))).
  Proof.
    rewrite (wedge_alt_one_last b a v). apply sum_fin_ext. intro i.
    rewrite Rmult_assoc, (tlw_skip b v i). ring_paths.
  Qed.

  Lemma pow_neg_one_sq (n : nat) : pow (- 1 : R) n * pow (- 1) n = 1.
  Proof.
    induction n as [| n IH]; [cbn; ring_paths |]. rewrite pow_S.
    transitivity ((- 1 * - 1) * (pow (- 1 : R) n * pow (- 1) n)); [ring_paths |].
    rewrite IH. ring_paths.
  Qed.

  (** [(a ∧ b)(v) = Σᵢ (-1)^i a(vᵢ) b(v without i)], with the places of
      [a ∧ b] read in [Fin k.+1] as [ExtDeriv.ext_deriv] reads them. *)
  Theorem wedge_alt_one {k : nat} (b : (Fin k -> V) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => V) b} `{!IsAlternating b}
    (a : (Fin 1 -> V) -> R) (v : Fin k.+1 -> V)
    : wedge_alt (k := 1) (l := k) a b (fun i => v (transport Fin (nat_add_comm k 1) i))
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * (a (fun _ => v i) * b (fun j => v (fskip k i j)))).
  Proof.
    rewrite (wedge_alt_comm b a v), (wedge_alt_one_skip b a v), sum_fin_mult_l.
    apply sum_fin_ext. intro i.
    assert (e : pow (- 1 : R) (k * 1)%nat
                = pow (- 1) (fin_to_nat i) * pow (- 1) (k - fin_to_nat i)%nat).
    { rewrite <- pow_plus, nat_add_sub_r_cancel, nat_mul_one_r. 1: reflexivity.
      exact (leq_pred' (is_bounded_fin_to_nat i)). }
    rewrite e.
    transitivity (pow (- 1) (fin_to_nat i) * (a (fun _ => v i) * b (fun j => v (fskip k i j)))
                  * (pow (- 1) (k - fin_to_nat i)%nat * pow (- 1) (k - fin_to_nat i)%nat));
      [ring_paths |].
    rewrite pow_neg_one_sq. ring_paths.
  Qed.

End Skip.

(** * 3. Examples *)

(** Skipping place [1] of [Fin 3]: [0 ↦ 0] and [1 ↦ 2]. *)
Example fskip_one_three
  : (fin_to_nat (fskip 2 (inl (inr tt)) (inl (inr tt))) = 0%nat)
    * (fin_to_nat (fskip 2 (inl (inr tt)) (inr tt)) = 2%nat).
Proof. split; reflexivity. Qed.
