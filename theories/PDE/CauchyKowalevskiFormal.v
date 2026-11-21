(** The formal solution of the Cauchy problem of the Cauchy–Kowalevski theorem. In
    [n' + 1] variables [z = (z', z_n)], with unknowns [u_1, …, u_m], the problem is
    [∂_n u_j = f_j (z, u, ∂_1 u, …, ∂_(n') u)], [u_j (z', 0) = 0]. On coefficient
    families: the argument slots of [f_j] are named by a map [σ : Fin N → ck_slot n' m]
    (a coordinate [z_i], an unknown [u_k], or a derivative [∂_i u_k]); [ck_inner σ u] is
    the inner tuple of families, and the system reads
    [∂_n u_j = f_j ∘ ck_inner σ u] with [MultiSubst.mps_subst].

    The coefficients with [α_n = 0] vanish and those with [α_n = k + 1] are determined by
    the composite at [(α', k)], which reads only coefficients with last entry at most [k]
    ([ck_inner_local]). So the system has one formal solution [ck_coef σ f]
    ([ck_coef_slice], [ck_coef_step], [ck_coef_unique]). Its comparison with a majorant
    is [CauchyKowalevskiMajorant.v].

    Original, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 18 and its proof, (40)–(43), pp. 9–10. Differences:
    the field is [R]; the coefficients are those of power series, [∂^α u (0) / α!], so
    the polynomials [Q_(j,α)] of (42)–(43) are the recursion [ck_coef_succ]; and the
    slots of [f_j] are named by any map [σ], not necessarily onto or one to one.

    Contents:
    1. The inner tuple
    2. The formal solution
    3. Uniqueness
    4. Tests

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Spaces.Nat.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import MultiPower.
From Quince.Analysis Require Import MultiSubst.
From Quince.Analysis Require Import MultiDeriv.
From Quince.Analysis Require Import MultiVar.
Local Open Scope hierarchy_scope.

(** * 1. The inner tuple *)

(** The argument slots of [f_j]: a coordinate [z_i], [i ≤ n' + 1]; an unknown [u_k];
    a derivative [∂_i u_k], [i ≤ n']. *)
Inductive ck_slot (n' m : nat) : Type :=
| ck_z : Fin (S n') -> ck_slot n' m
| ck_u : Fin m -> ck_slot n' m
| ck_p : Fin n' -> Fin m -> ck_slot n' m.
Arguments ck_z {n' m} i.
Arguments ck_u {n' m} k.
Arguments ck_p {n' m} i k.

Section Formal.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {n' m N : nat} (σ : Fin N -> ck_slot n' m).

  (** [I (u)]: at a slot [z_i] the coordinate family, at [u_k] the family [u_k], at
      [∂_i u_k] its termwise derivative. *)
  Definition ck_inner (u : Fin m -> (Fin (S n') -> nat) -> R) (i : Fin N)
    : (Fin (S n') -> nat) -> R
    := match σ i with
       | ck_z l => mvar l
       | ck_u k => u k
       | ck_p l k => mps_deriv (S n') (inl l) (u k)
       end.

  (** Locality: below the last entry [K], [I (u)] reads [u] below [K] only. *)
  Lemma ck_inner_local (u u' : Fin m -> (Fin (S n') -> nat) -> R) (K : nat)
    (h : forall k δ, (δ (inr tt) <= K)%nat -> u k δ = u' k δ)
    (i : Fin N) (δ : Fin (S n') -> nat) (hδ : (δ (inr tt) <= K)%nat)
    : ck_inner u i δ = ck_inner u' i δ.
  Proof.
    unfold ck_inner. destruct (σ i) as [l | k | l k].
    - reflexivity.
    - exact (h k δ hδ).
    - cbn. apply (ap (fun a => mps_deriv n' l a (fun j => δ (inl j)))).
      apply path_forall; intros β. exact (h k _ hδ).
  Qed.

  Lemma ck_subst_local (a : (Fin N -> nat) -> R) (u u' : Fin m -> (Fin (S n') -> nat) -> R)
    (γ : Fin (S n') -> nat) (h : forall k δ, (δ (inr tt) <= γ (inr tt))%nat -> u k δ = u' k δ)
    : mps_subst N (S n') a (ck_inner u) γ = mps_subst N (S n') a (ck_inner u') γ.
  Proof.
    apply mps_subst_local; intros i δ hδ. exact (ck_inner_local u u' _ h i δ (hδ (inr tt))).
  Qed.

  (** * 2. The formal solution *)

  (** [ck_upto f K]: the slices [0, …, K] of the solution, and beyond them the value
      the recursion would give at [K + 1]. *)
  Fixpoint ck_upto (f : Fin m -> (Fin N -> nat) -> R) (K : nat)
    : Fin m -> (Fin (S n') -> nat) -> R
    := match K with
       | O => fun _ _ => 0
       | S K' => fun j α =>
           if dec (α (inr tt) <= K')%nat then ck_upto f K' j α
           else mps_subst N (S n') (f j) (ck_inner (ck_upto f K'))
                  (fin_snoc (fun i => α (inl i)) K') / INR (S K')
       end.

  (** The coefficients of the formal solution of (40). *)
  Definition ck_coef (f : Fin m -> (Fin N -> nat) -> R) (j : Fin m) (α : Fin (S n') -> nat)
    : R
    := ck_upto f (α (inr tt)) j α.

  Lemma ck_upto_succ (f : Fin m -> (Fin N -> nat) -> R) (K : nat) (j : Fin m)
    (α : Fin (S n') -> nat) (h : (α (inr tt) <= K)%nat)
    : ck_upto f (S K) j α = ck_upto f K j α.
  Proof. cbn. destruct (dec _) as [_|q]; [reflexivity | exact (Empty_rec (q h))]. Qed.

  Lemma ck_upto_coef (f : Fin m -> (Fin N -> nat) -> R) (K : nat) (j : Fin m)
    (α : Fin (S n') -> nat) (h : (α (inr tt) <= K)%nat)
    : ck_upto f K j α = ck_coef f j α.
  Proof.
    unfold ck_coef. induction h as [|K h IH]; [reflexivity|].
    exact (ck_upto_succ f K j α h @ IH).
  Qed.

  (** (41): the data are zero. *)
  Lemma ck_coef_slice (f : Fin m -> (Fin N -> nat) -> R) (j : Fin m) (α : Fin (S n') -> nat)
    (h : α (inr tt) = 0%nat)
    : ck_coef f j α = 0.
  Proof. unfold ck_coef. rewrite h. reflexivity. Qed.

  (** The recursion: [(k + 1) u_(α', k + 1) = (f_j ∘ I (u))_(α', k)]. *)
  Lemma ck_coef_succ (f : Fin m -> (Fin N -> nat) -> R) (j : Fin m) (α' : Fin n' -> nat)
    (K : nat)
    : ck_coef f j (fin_snoc α' (S K))
      = mps_subst N (S n') (f j) (ck_inner (ck_coef f)) (fin_snoc α' K) / INR (S K).
  Proof.
    unfold ck_coef at 1. cbn.
    destruct (dec (S K <= K)%nat) as [q|_]; [exact (Empty_rec (lt_irrefl K q))|].
    apply (ap (fun x => x / INR (S K))).
    apply ck_subst_local; intros k δ hδ. exact (ck_upto_coef f K k δ hδ).
  Qed.

  (** (40) on coefficients: [∂_n u_j = f_j ∘ I (u)]. *)
  Theorem ck_coef_step (f : Fin m -> (Fin N -> nat) -> R) (j : Fin m) (α : Fin (S n') -> nat)
    : mps_deriv (S n') (inr tt) (ck_coef f j) α
      = mps_subst N (S n') (f j) (ck_inner (ck_coef f)) α.
  Proof.
    change (INR (S (α (inr tt))) * ck_coef f j (fin_snoc (fun i => α (inl i)) (S (α (inr tt))))
            = mps_subst N (S n') (f j) (ck_inner (ck_coef f)) α).
    rewrite ck_coef_succ, (fin_snoc_eta α). cfield_paths.
    intros p. pose proof (INR_S_pos (α (inr tt))) as X. rewrite p in X. linarith.
  Qed.

  (** * 3. Uniqueness *)

  Lemma ck_last_succ (a K : nat) (h : (a <= S K)%nat) (q : ~ (a <= K)%nat) : a = S K.
  Proof. exact (leq_antisym h (fst gt_iff_not_leq q)). Qed.

  (** A family with zero data that satisfies the formal system is [ck_coef f]. *)
  Theorem ck_coef_unique (f : Fin m -> (Fin N -> nat) -> R)
    (v : Fin m -> (Fin (S n') -> nat) -> R)
    (h0 : forall j α, α (inr tt) = 0%nat -> v j α = 0)
    (hs : forall j α, mps_deriv (S n') (inr tt) (v j) α
                      = mps_subst N (S n') (f j) (ck_inner v) α)
    (j : Fin m) (α : Fin (S n') -> nat)
    : v j α = ck_coef f j α.
  Proof.
    assert (H : forall K j α, (α (inr tt) <= K)%nat -> v j α = ck_coef f j α).
    { intros K; induction K as [|K IH]; intros j' α' hα.
      - pose proof (path_zero_leq_zero_r _ hα) as e.
        rewrite (h0 j' α' e), (ck_coef_slice f j' α' e). reflexivity.
      - destruct (dec (α' (inr tt) <= K)%nat) as [hK|hK]; [exact (IH _ _ hK)|].
        pose proof (ck_last_succ _ _ hα hK) as e.
        rewrite <- (fin_snoc_eta α'), e, ck_coef_succ.
        pose proof (hs j' (fin_snoc (fun i => α' (inl i)) K)) as X.
        change (INR (S K) * v j' (fin_snoc (fun i => α' (inl i)) (S K))
                = mps_subst N (S n') (f j') (ck_inner v) (fin_snoc (fun i => α' (inl i)) K))
          in X.
        rewrite (ck_subst_local (f j') (ck_coef f) v (fin_snoc (fun i => α' (inl i)) K)
                   (fun k δ hδ => (IH k δ hδ)^)), <- X.
        cfield_paths.
        intros p. pose proof (INR_S_pos K) as Y. rewrite p in Y. linarith. }
    exact (H _ j α (leq_refl _)).
  Qed.
End Formal.

(** * 4. Tests *)

(** Tests in two variables [(z_1, z_2)] with one unknown, the slots of [f] being
    [z_1, z_2, u, ∂_1 u]. *)
Definition ck_test_slots : Fin 4 -> ck_slot 1 1
  := fin_snoc (fin_snoc (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i)
       (ck_z (n' := 1) (m := 1) (inl (inr tt)))) (ck_z (n' := 1) (m := 1) (inr tt)))
       (ck_u (n' := 1) (m := 1) (inr tt))) (ck_p (n' := 1) (m := 1) (inr tt) (inr tt)).

(** At the slot [∂_1 u], [I (u)] is the termwise derivative of [u]. *)
Example ck_inner_p `{lem : ExcludedMiddle} `{ua : Univalence}
  (u : Fin 1 -> (Fin 2 -> nat) -> R)
  : ck_inner ck_test_slots u (inr tt) = mps_deriv 2 (inl (inr tt)) (u (inr tt))
  := idpath.

(** [∂_2 u = 1]: [u = z_2], whose coefficient at [(0, 1)] is [1]. *)
Example ck_coef_const `{lem : ExcludedMiddle} `{ua : Univalence}
  : ck_coef ck_test_slots (fun _ => mone)
      (inr tt) (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 1%nat) = 1.
Proof.
  unfold ck_coef. cbn. cfield_paths.
  intros p. pose proof (INR_S_pos 0) as X. cbn in X. rewrite p in X. linarith.
Qed.

(** [∂_2 u = z_1 + ∂_1 u]: [u = z_1 z_2 + z_2² / 2]. *)
Definition ck_test_f `{ua : Univalence} : Fin 1 -> (Fin 4 -> nat) -> R
  := fun _ β => mvar (n := 4) (inl (inl (inl (inr tt)))) β + mvar (n := 4) (inr tt) β.

Example ck_coef_11 `{lem : ExcludedMiddle} `{ua : Univalence}
  : ck_coef ck_test_slots ck_test_f
      (inr tt) (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 1%nat) 1%nat) = 1.
Proof.
  unfold ck_coef, ck_test_f. cbn.
  rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l, ?Rplus_0_r, ?Rmult_1_l, ?Rmult_1_r.
  cfield_paths.
  all: intros p; pose proof (INR_S_pos 0) as X; cbn in X; rewrite p in X; linarith.
Qed.

(** The slot [∂_1 u] at work: [2 u_(0, 2) = (∂_1 u)_(0, 1) = u_(1, 1) = 1]. *)
Example ck_coef_02 `{lem : ExcludedMiddle} `{ua : Univalence}
  : INR 2 * ck_coef ck_test_slots ck_test_f
              (inr tt) (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 2%nat) = 1.
Proof.
  change (mps_deriv 2 (inr tt) (ck_coef ck_test_slots ck_test_f (inr tt))
            (fin_snoc (fin_snoc (fun i : Fin 0 => Empty_rec i) 0%nat) 1%nat) = 1).
  rewrite ck_coef_step. cbn -[ck_coef].
  repeat match goal with
    | |- context [ck_coef ?s ?f ?j (fin_snoc ?a 0%nat)] =>
        rewrite (ck_coef_slice s f j (fin_snoc a 0%nat) idpath)
    end.
  rewrite ck_coef_11. unfold ck_test_f. cbn.
  rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l, ?Rplus_0_r, ?Rmult_1_l, ?Rmult_1_r.
  cfield_paths.
Qed.
