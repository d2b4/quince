(** Tools for the Cauchy problem (40) read on sums: the coordinate [x_i] sums to [x_i]
    ([mps_sum_mvar]); a series bounded at [s] has a sum function on [|t| < s]
    ([ps_bounded_sum_fun]); for any [f_j] and any tuple [u], a system whose two sides have
    equal sums on a diamond holds formally ([ck_system_of_sums], the lemma of step 10 in
    docs/hints/28-pde.md); and a sum over the slots of a bijection [σ : Fin N ≃ ck_slot n' m]
    splits into the three blocks [z], [u], [p] ([ck_slot_sum]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The
    Cauchy–Kovalevskaya theorem (McGill, 2011), proof of Theorem 18, p. 10, where (52) is
    said to solve (44) as functions; here the sums are compared on a diamond and the
    identity theorem ([MultiIdentity.mps_unique]) gives the formal system.

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Combinatorics Require Import FiniteClosure.
From Quince.Combinatorics Require Import FiniteSum.
From Quince.Combinatorics Require Import FiniteSumTypes.
From Quince.Combinatorics Require Import FiniteSumRing.
From Quince.Analysis Require Import Series.
From Quince.Analysis Require Import Radius.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.Analysis Require Import MultiPowerSum.
From Quince.Analysis Require Import MultiVar.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiSubstSum.
From Quince.Analysis Require Import MultiIdentity.
From Quince.Analysis Require Import MultiMajorant.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiPartial.
From Quince.PDE Require Import CauchyKowalevskiFormal.
Local Open Scope hierarchy_scope.

(** * 1. Coordinates and finite sums *)

Lemma mdeg_munit (n : nat) : forall i : Fin n, mdeg (munit n i) = 1%nat.
Proof.
  induction n as [| n IH]; intros i; [destruct i |].
  destruct i as [i | []].
  - change (Nat.Core.nat_add (mdeg (munit n i)) 0 = 1%nat). rewrite IH. reflexivity.
  - change (Nat.Core.nat_add (mdeg (fun _ : Fin n => 0%nat)) 1 = 1%nat). rewrite mdeg_zero.
    reflexivity.
Qed.

Lemma mpow_munit `{ua : Univalence} (n : nat)
  : forall (x : Fin n -> R) (i : Fin n), mpow x (munit n i) = x i.
Proof.
  induction n as [| n IH]; intros x i; [destruct i |].
  destruct i as [i | []].
  - change (mpow (fun j => x (inl j)) (munit n i) * pow (x (inr tt)) 0 = x (inl i)).
    rewrite IH. change (x (inl i) * 1 = x (inl i)). cring_paths.
  - change (mpow (fun j => x (inl j)) (fun _ => 0%nat) * pow (x (inr tt)) 1 = x (inr tt)).
    rewrite mpow_zero. change (1 * (x (inr tt) * 1) = x (inr tt)). cring_paths.
Qed.

(** The coordinate [x_i] sums to [x_i]. *)
Lemma mps_sum_mvar `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat} (i : Fin n)
  (x : Fin n -> R) : mps_sum (mvar i) x (x i).
Proof.
  refine (infinite_sum_ext _ _ _ _ (infinite_sum_cons0 _ _ (infinite_sum_first (x i)))).
  intros d. unfold mvar. rewrite mhom_mdelta, mdeg_munit, mpow_munit.
  (* [dec] on [nat] computes, at a variable [d] too. *)
  destruct d as [| [| d]]; reflexivity.
Qed.

Lemma Rabs_le_sum_fin_abs `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (x : Fin n -> R) (l : Fin n) : Rabs (x l) ≤ sum_fin n (fun i => Rabs (x i)).
Proof.
  rewrite (sum_fin_pick n (fun i => Rabs (x i)) l).
  assert (h : 0 ≤ sum_fin_rest n (fun i => Rabs (x i)) l).
  { apply sum_fin_nonneg. intros i. destruct (dec_paths i l); [apply Rle_refl | apply Rabs_pos]. }
  linarith.
Qed.

(** A series bounded at [s] has a sum function on [|t| < s]; it is [0] elsewhere. *)
Lemma ps_bounded_sum_fun `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> R) (s : R)
  (hb : ps_bounded a s)
  : {f : R -> R & forall t, Rabs t < s -> infinite_sum (fun k => a k * pow t k) (f t)}.
Proof.
  refine (fun t => match LEM (Rabs t < s) _ with
                   | inl h => (abel_cv a s t hb h).1
                   | inr _ => 0
                   end; fun t ht => _).
  cbn. destruct (LEM (Rabs t < s) _) as [h | n]; [exact (abel_cv a s t hb h).2 | destruct (n ht)].
Qed.

(** * 2. The lemma of step 10: equal sums give the formal system *)

Section SystemOfSums.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat}
    (σ : Fin N -> ck_slot n' m).

  (** If the sums of [∂_n u_j] and of [f_j] at [(z, u (z), ∂' u (z))] agree on the
      diamond [Σ |x_i| < s_0], and [f_j], [I (u)] have majorants [F_j], [G] that converge
      at a point [y] with [s_0 ≤ θ y_l], [θ < 1], [G] without constant terms, then
      [∂_n u_j = f_j ∘ I (u)] as families. *)
  Theorem ck_system_of_sums (f F : Fin m -> (Fin N -> nat) -> R)
    (hF : forall j, mps_majorises (F j) (f j))
    (u : Fin m -> (Fin (S n') -> nat) -> R) (G : Fin N -> (Fin (S n') -> nat) -> R)
    (hG : forall i, mps_majorises (G i) (ck_inner σ u i))
    (hG0 : forall i δ, Nat.Core.lt (mdeg δ) 1 -> G i δ = 0)
    (y : Fin (S n') -> R) (hy : forall l, 0 ≤ y l) (θ : R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ρy : Fin N -> R) (hρy : forall i, mps_sum (G i) y (ρy i))
    (SA : Fin m -> R) (hSA : forall j, mps_sum (F j) ρy (SA j))
    (s0 : R) (hs0 : 0 < s0) (hs0y : forall l, s0 ≤ θ * y l)
    (val : (Fin (S n') -> R) -> Fin N -> R) (φ : Fin m -> (Fin (S n') -> R) -> R)
    (hval : forall x, sum_fin (S n') (fun l => Rabs (x l)) < s0 ->
       forall i, mps_sum (ck_inner σ u i) x (val x i))
    (hf : forall x, sum_fin (S n') (fun l => Rabs (x l)) < s0 ->
       forall j, mps_sum (f j) (val x) (φ j x))
    (hu : forall x, sum_fin (S n') (fun l => Rabs (x l)) < s0 ->
       forall j, mps_sum (mps_deriv (S n') (inr tt) (u j)) x (φ j x))
    (j : Fin m) (α : Fin (S n') -> nat)
    : mps_deriv (S n') (inr tt) (u j) α = mps_subst N (S n') (f j) (ck_inner σ u) α.
  Proof.
    refine (mps_unique _ _ s0 hs0 (φ j) (fun x hx => hu x hx j) (fun x hx => _) α).
    refine (mps_subst_sum (f j) (F j) (hF j) (ck_inner σ u) G hG hG0 y hy θ hθ0 hθ1 ρy hρy
              (SA j) (hSA j) x (fun l => _) (val x) (hval x hx) (φ j x) (hf x hx j)).
    pose proof (Rabs_le_sum_fin_abs x l). pose proof (hs0y l). linarith.
  Qed.

End SystemOfSums.

(** * 3. The slots of a bijection *)

(** The slots as three blocks: [z_1, …, z_n], [u_1, …, u_m], [p_(ik)]. *)
Definition ck_slot_split {n' m : nat}
  : (Fin (S n') + Fin m) + Fin n' * Fin m -> ck_slot n' m
  := fun t => match t with
              | inl (inl l) => ck_z l
              | inl (inr k) => ck_u k
              | inr (l, k) => ck_p l k
              end.

Definition ck_slot_equiv {n' m : nat}
  : (Fin (S n') + Fin m) + Fin n' * Fin m <~> ck_slot n' m.
Proof.
  refine (equiv_adjointify ck_slot_split
            (fun t => match t with
                      | ck_z l => inl (inl l)
                      | ck_u k => inl (inr k)
                      | ck_p l k => inr (l, k)
                      end) _ _).
  - intros [l | k | l k]; reflexivity.
  - intros [[l | k] | [l k]]; reflexivity.
Defined. (* computes: [ck_slot_equiv_test] reads its inverse by [idpath] *)

(** A sum over the slots of a bijection [σ] is the sum over the three blocks. *)
Lemma ck_slot_sum `{ua : Univalence} {n' m N : nat} (σ : Fin N <~> ck_slot n' m)
  (h : ck_slot n' m -> R)
  : sum_fin N (fun i => h (σ i))
    = sum_fin (S n') (fun l => h (ck_z l)) + sum_fin m (fun k => h (ck_u k))
      + sum_fin n' (fun l => sum_fin m (fun k => h (ck_p l k))).
Proof.
  rewrite <- (fsum_fin N), <- (fsum_equiv (σ^-1 oE ck_slot_equiv) (fun i => h (σ i))).
  assert (e : (fun t => h (σ ((σ^-1 oE ck_slot_equiv) t))) = (fun t => h (ck_slot_split t))).
  { apply path_forall. intros t. cbn. rewrite eisretr. reflexivity. }
  rewrite e, fsum_sum, fsum_sum, fsum_prod, !fsum_fin.
  refine (ap (fun z => _ + z) _). apply sum_fin_ext. intros l. apply fsum_fin.
Qed.

(** * 4. Tests *)

Example ck_slot_split_test
  : (ck_slot_split (n' := 1) (m := 1) (inl (inr (inr tt))),
     ck_slot_split (n' := 1) (m := 1) (inr (inr tt, inr tt)))
    = (ck_u (n' := 1) (m := 1) (inr tt), ck_p (n' := 1) (m := 1) (inr tt) (inr tt))
  := idpath.

(** The inverse of [ck_slot_equiv] reads off the block of a slot. *)
Example ck_slot_equiv_test
  : ck_slot_equiv^-1 (ck_p (n' := 1) (m := 1) (inr tt) (inr tt)) = inr (inr tt, inr tt)
  := idpath.
