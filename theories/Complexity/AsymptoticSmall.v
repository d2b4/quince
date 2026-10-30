(** Little [o] against big [O], the form over [nat], and [o] as a
    limit. [f = o(g)] gives [f = O(g)] at [ε = 1], and, when [g] is
    eventually nonzero, excludes [g = O(f)]: the two bounds meet in [|g|
    ≤ |g| / 2]. For [f g : nat -> nat], [big_o_nat] is [big_o] through
    [INR], and it agrees with the form with a constant in [nat] and no
    absolute values: [f n ≤ c g n] eventually. When [g] is never zero,
    [f = o(g)] says exactly that [f / g] tends to [0]. [O] then [o],
    or [o] then [O], gives [o], so a multiple of [o(g)] is [o(g)].

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 14.7: Definition
    14.7.1 ([f = o(g)] iff [lim f(x)/g(x) = 0], page 630), Lemma 14.7.2
    ((14.29), [c · f = o(g)], read in the rendered page 630), Lemma 14.7.7
    ([o] implies [O], page 631) and Lemma 14.7.8 ("If [f = o(g)], then
    it is not true that [g = O(f)]", read in the rendered page 632); and
    Balbach, "The Cook-Levin theorem" (Archive of Formal Proofs, release
    2026-02-06), section 2.1.4, for the form over [nat] with a [nat]
    constant. Statements only; the proofs are written here.

    Contents:
    1. Little [o] against big [O]
    2. The form over [nat]
    3. Little [o] as a limit
    4. Little [o] and big [O] in sequence

    Layer: Complexity.
    Dependencies: Complexity Asymptotic; Topology FilterConstructions;
    Analysis Sequences, SquareSums; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, AbsTriangle, Dist,
    Archimedean; Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences SquareSums.
From Quince.Topology Require Import FilterConstructions.
From Quince.Complexity Require Import Asymptotic.

Local Open Scope hierarchy_scope.

(** * 1. Little [o] against big [O] *)

(** [f = o(g)] gives [f = O(g)] (Lemma 14.7.7). *)
Lemma little_o_big_o (f g : nat -> R) : little_o f g -> big_o f g.
Proof. intro l. apply tr. exists 1. exact (l 1 Rlt_0_1). Qed.

(** For [g] eventually nonzero, [f = o(g)] excludes [g = O(f)] (Lemma
    14.7.8). *)
Lemma little_o_not_big_o (f g : nat -> R)
  (hg : eventually (fun n => Build_HProp (0 < Rabs (g n))))
  : little_o f g -> ~ big_o g f.
Proof.
  intros l b. pose proof (big_o_abs_const g f b) as a. clear b.
  (* [strip_truncations] also opens [hg]; it is closed again below. *)
  strip_truncations.
  destruct a as [c [hc e]].
  assert (hc1 : 0 < c + 1) by linarith.
  set (d := c + 1) in *.
  assert (hd : 0 < / (d + d)) by (apply Rinv_pos; linarith).
  assert (ed : d * / (d + d) = / (1 + 1)).
  { assert (hdd : 0 < d + d) by linarith.
    field_paths. exact (Logic.conj (Rlt_Req_neq' _ Rlt_0_2) (Rlt_Req_neq' _ hdd)). }
  assert (h2 : 0 < / (1 + 1)) by exact (Rinv_pos _ Rlt_0_2).
  assert (h2' : / (1 + 1) + / (1 + 1) = (1 : R)).
  { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
  pose proof (eventually_map2 _ _ _ (fun n p q => (p, q)) (tr hg)
               (eventually_map2 _ _ _ (fun n p q => (p, q)) e (l _ hd))) as all.
  strip_truncations. destruct all as [N all].
  destruct (all N (leq_refl N)) as [h0 [h1 h3]]; cbn in h0, h1, h3.
  assert (h4 : Rabs (g N) ≤ d * (/ (d + d) * Rabs (g N))).
  { refine (Rle_trans _ _ _ h1 _).
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) (_ : c ≤ d)) _);
      [unfold d; linarith |].
    exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc1) h3). }
  rewrite Rmult_assoc, ed in h4.
  assert (h5 : 0 < / (1 + 1) * Rabs (g N)) by exact (Rmult_lt_0_compat _ _ h2 h0).
  assert (h6 : / (1 + 1) * Rabs (g N) + / (1 + 1) * Rabs (g N) = Rabs (g N)).
  { rewrite <- Rmult_plus_distr_r, h2'. ring_paths. }
  linarith.
Qed.

(** * 2. The form over [nat] *)

(** [f = O(g)] for sequences of naturals, read in [R]. *)
Definition big_o_nat (f g : nat -> nat) : HProp
  := big_o (fun n => INR (f n)) (fun n => INR (g n)).

(** A bound in [nat] gives [big_o_nat]. *)
Example big_o_nat_id (f : nat -> nat) : big_o_nat f f := big_o_refl _.

(** Order in [nat] is reflected by [INR]. *)
Lemma INR_le_inv (n m : nat) : INR n ≤ INR m -> (n <= m)%nat.
Proof.
  intro h. destruct (leq_dichotomy n m) as [l | l]; [exact l |].
  pose proof (INR_lt m n l). linarith.
Qed.

(** [big_o_nat f g] iff eventually [f n ≤ c g n] for one [c : nat]. *)
Lemma big_o_nat_iff (f g : nat -> nat)
  : big_o_nat f g
    <-> merely {c : nat & eventually (fun n => Build_HProp (f n <= c * g n)%nat)}.
Proof.
  split.
  - intro b. pose proof (big_o_abs_const _ _ b) as a. clear b. strip_truncations.
    destruct a as [c [hc e]].
    pose proof (archimedes c) as k. strip_truncations. destruct k as [k hk].
    refine (tr (k; eventually_map _ _ (fun n h => _) (tr e))); cbn in h |- *.
    apply INR_le_inv. rewrite INR_mul_nat.
    rewrite !(Rabs_pos_eq _ (INR_nonneg _)) in h.
    refine (Rle_trans _ _ _ h (Rmult_le_compat_r _ _ _ (INR_nonneg _) _)).
    exact (Rlt_le_incl _ _ hk).
  - intro a. strip_truncations. destruct a as [c e].
    refine (tr (INR c; eventually_map _ _ (fun n h => _) e)); cbn in h |- *.
    rewrite !(Rabs_pos_eq _ (INR_nonneg _)), <- INR_mul_nat.
    exact (INR_le _ _ h).
Qed.

(** * 3. Little [o] as a limit *)

(** For [g] never zero, [f = o(g)] iff [f / g → 0] (Definition
    14.7.1). *)
Lemma little_o_iff_cv (f g : nat -> R) (hg : forall n, 0 < Rabs (g n))
  : little_o f g <-> Un_cv (fun n => f n * / g n) 0.
Proof.
  assert (ng : forall n, g n <> 0).
  { intros n p. pose proof (hg n) as h. rewrite p, Rabs_R0 in h. exact (Rlt_irrefl _ h). }
  assert (ev : forall n, Rdist (f n * / g n) 0 * Rabs (g n) = Rabs (f n)).
  { intro n. rewrite Rdist_0_r, Rabs_mult, (Rabs_inv _ (ng n)), <- Rmult_assoc, Rinv_l_left.
    - ring_paths.
    - intro p. pose proof (hg n) as h. rewrite p in h. exact (Rlt_irrefl _ h). }
  split.
  - intros l eps he.
    assert (h2 : 0 < eps * / (1 + 1)) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2)).
    assert (h3 : eps * / (1 + 1) < eps).
    { assert (h2' : / (1 + 1) + / (1 + 1) = (1 : R)).
      { field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
      assert (e1 : eps * / (1 + 1) + eps * / (1 + 1) = eps).
      { rewrite <- Rmult_plus_distr_l, h2'. ring_paths. }
      linarith. }
    pose proof (l _ h2) as e. strip_truncations. destruct e as [N e].
    refine (tr (N; fun n hn => _)).
    pose proof (e n hn) as h; cbn in h. rewrite <- (ev n) in h.
    apply (Rle_lt_trans _ (eps * / (1 + 1))); [| exact h3].
    exact (Rmult_le_reg_r _ _ _ (hg n) h).
  - intros c eps he. pose proof (c eps he) as e. strip_truncations. destruct e as [N e].
    refine (tr (N; fun n hn => _)); cbn.
    rewrite <- (ev n).
    exact (Rmult_le_compat_r _ _ _ (Rabs_pos _) (Rlt_le_incl _ _ (e n hn))).
Qed.

(** * 4. Little [o] and big [O] in sequence *)

(** [f = O(g)] and [g = o(h)] give [f = o(h)]: run [g = o(h)] at
    [ε / (c + 1)]. *)
Lemma big_o_little_o_trans (f g h : nat -> R) : big_o f g -> little_o g h -> little_o f h.
Proof.
  intros b l eps he. pose proof (big_o_abs_const f g b) as a. clear b. strip_truncations.
  destruct a as [c [hc e]].
  assert (hd : 0 < c + 1) by linarith.
  assert (hed : 0 < eps * / (c + 1)) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ hd)).
  assert (r : (c + 1) * (eps * / (c + 1)) = eps).
  { field_paths. exact (Rlt_Req_neq' _ hd). }
  refine (eventually_map2 _ _ _ (fun n h1 h2 => _) e (l _ hed)); cbn in h1, h2 |- *.
  refine (Rle_trans _ _ _ h1 _).
  refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (Rabs_pos _) (_ : c ≤ c + 1)) _); [linarith |].
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hd) h2) _).
  rewrite Rmult_assoc, r. exact (Rle_refl _).
Qed.

(** [f = o(g)] and [g = O(h)] give [f = o(h)]. *)
Lemma little_o_big_o_trans (f g h : nat -> R) : little_o f g -> big_o g h -> little_o f h.
Proof.
  intros l b eps he. pose proof (big_o_abs_const g h b) as a. clear b. strip_truncations.
  destruct a as [c [hc e]].
  assert (hd : 0 < c + 1) by linarith.
  assert (hed : 0 < eps * / (c + 1)) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ hd)).
  assert (r : eps * / (c + 1) * (c + 1) = eps).
  { field_paths. exact (Rlt_Req_neq' _ hd). }
  refine (eventually_map2 _ _ _ (fun n h1 h2 => _) (l _ hed) e); cbn in h1, h2 |- *.
  refine (Rle_trans _ _ _ h1 _).
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hed) h2) _).
  refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hed)
                             (Rmult_le_compat_r _ _ _ (Rabs_pos _) (_ : c ≤ c + 1))) _);
    [linarith |].
  rewrite Rmult_assoc, r. exact (Rle_refl _).
Qed.

(** A multiple of [o(g)] is [o(g)] (Lemma 14.7.2, (14.29)). *)
Lemma little_o_scal (c : R) (f g : nat -> R) : little_o f g -> little_o (fun n => c * f n) g.
Proof. exact (big_o_little_o_trans _ _ _ (big_o_scal_l c f)). Qed.
