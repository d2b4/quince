(** Matiyasevic's characterisation of the Pell sequences. For [a > 1],
    [x = x_k(a)] and [y = y_k(a)] exactly when [k ≤ y] and either
    [x = 1, y = 0] or there are [u, v, s, t, b] ([mat_witness]) with
    [x² = d y² + 1], [u² = d v² + 1], [s² = d_b t² + 1], [b > 1],
    [b ≡ 1 (mod 4y)], [b ≡ a (mod u)], [v > 0], [y² ∣ v], [s ≡ x (mod
    u)] and [t ≡ k (mod 4y)] ([matiyasevic_iff]). Every condition is a
    polynomial equation or a congruence, so the relation is
    Diophantine; that translation is the next step.

    Original, following the statement of Mathlib's [matiyasevic] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1), with each [x² − d y² = 1] written as [x² = d y² + 1]
    and each congruence as a [nat_cong]. Mathlib chooses [b] by the
    Chinese remainder theorem, from the coprimality of [u] and [4y];
    here [b = 4yz(a − 1) + 1] is explicit ([mat_forward]), with
    [4yz = (d v²)²], which is [1] modulo [u] since [d v² + 1 = u²]. The
    converse follows Mathlib's: [pell_solution_iff] names the indices
    and [pell_x_cong_index] compares them.

    Contents:
    1. The witnesses
    2. From the system to the sequences
    3. From the sequences to the system

    Layer: Logic.
    Dependencies: Logic Pell, PellSolutions, PellDivides, PellSquare,
    PellCongruence, PellResidue; Combinatorics NatCongruence,
    NatDivides, NatNormalize; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatNormalize NatCongruence.
From Quince.Logic Require Import Pell PellSolutions PellDivides PellSquare PellCongruence
  PellResidue.

Local Open Scope nat_scope.

(** * 1. The witnesses *)

Record mat_witness (a k x y : nat) : Type := {
  mw_u : nat; mw_v : nat; mw_s : nat; mw_t : nat; mw_b : nat;
  mw_xy : x * x = pell_d a * y * y + 1;
  mw_uv : mw_u * mw_u = pell_d a * mw_v * mw_v + 1;
  mw_st : mw_s * mw_s = pell_d mw_b * mw_t * mw_t + 1;
  mw_b1 : 1 < mw_b;
  mw_b_one : nat_cong (4 * y) mw_b 1;
  mw_b_a : nat_cong mw_u mw_b a;
  mw_v_pos : 0 < mw_v;
  mw_yv : (y * y | mw_v);
  mw_sx : nat_cong mw_u mw_s x;
  mw_tk : nat_cong (4 * y) mw_t k }.

Definition mat_cond (a k x y : nat) : Type
  := prod (1 < a) (prod (k <= y) (prod (x = 1) (y = 0) + mat_witness a k x y)).

(** At [k = 0] the first alternative holds. *)
Example mat_cond_zero : mat_cond 2 0 1 0 := (_, (_, inl (idpath, idpath))).

Lemma nat_lt_four (Y : nat) (hY : 0 < Y) : Y + Y < 4 * Y.
Proof.
  destruct (equiv_leq_add 1 Y hY) as [y ey]. destruct ey.
  apply (equiv_leq_add _ _)^-1. exists (y + y + 1). nat_norm.
Qed.

(** * 2. From the system to the sequences *)

Lemma mat_backward (a k x y : nat) (ha : 1 < a) (hk : k <= y) (W : mat_witness a k x y)
  : prod (pell_x a k = x) (pell_y a k = y).
Proof.
  assert (ha' : 0 < a) by exact (leq_trans _ ha).
  destruct W as [u v s t b xy uv st b1 bm1 ba vp yv sx tk].
  destruct (pell_solution a x y ha' xy) as [i [ex ey]]. destruct ex^, ey^.
  destruct (pell_solution a u v ha' uv) as [n [eu ev]]. destruct eu^, ev^.
  destruct (pell_solution b s t (leq_trans _ b1) st) as [j [es et]]. destruct es^, et^.
  enough (E : k = i) by (destruct E; exact (idpath, idpath)).
  destruct i as [|i]; [exact (leq_antisym hk (leq_zero_l _)) |].
  assert (hY : 0 < pell_y a (S i)) by exact (pell_y_strict a 0 (S i) ha' _).
  assert (hn : 0 < n) by (destruct n; [destruct (not_lt_zero_r _ vp) | exact _]).
  assert (hin : S i <= n) by exact (leq_divides _ _ hn
    (fst (pell_y_dvd_iff a (S i) n ha') (nat_divides_trans (nat_divides_mul_l' _ _) yv))).
  assert (hd4 : (4 * pell_y a (S i) | 4 * n)).
  { destruct (pell_dvd_of_ysq_dvd a (S i) n ha' yv) as [c ec]. exists c. destruct ec. nat_norm. }
  destruct b as [|b]; [destruct (not_lt_zero_r _ b1) |].
  assert (hb : (4 * pell_y a (S i) | b)).
  { apply (fst (nat_cong_zero_iff _ _)). apply (nat_cong_add_cancel (w := 1)).
    rewrite nat_add_comm. exact bm1. }
  assert (pc := snd (pell_cong_pred (S b) j (leq_trans _ b1))).
  change (nat_cong (b - 0) (pell_y (S b) j) j) in pc. rewrite nat_sub_zero_r in pc.
  assert (jk := nat_cong_trans (nat_cong_sym (nat_cong_divisor hb pc)) tk).
  assert (hx := nat_cong_trans (fst (pell_cong_of_cong a (S b) _ j ha' _ (nat_cong_sym ba))) sx).
  assert (ki : k + S i < 4 * pell_y a (S i))
    by exact (lt_leq_lt_trans (nat_add_monotone hk (pell_y_ge a (S i) ha')) (nat_lt_four _ hY)).
  destruct (pell_x_cong_index a n (S i) j ha _ hin hx) as [c | c].
  - exact (nat_cong_lt_eq (nat_cong_trans (nat_cong_sym jk) (nat_cong_divisor hd4 c))
      (lt_leq_lt_trans (leq_add_r k (S i)) ki) (lt_leq_lt_trans (leq_add_l (S i) k) ki)).
  - assert (E := nat_cong_lt_eq
      (nat_cong_trans (nat_cong_add (nat_cong_sym jk) (nat_cong_refl _ (S i)))
        (nat_cong_divisor hd4 c)) ki (lt_leq_lt_trans (leq_zero_l _) ki)).
    destruct (lt_irrefl 0 (transport (fun s => 0 < s) E
      (lt_lt_leq_trans _ (leq_add_l (S i) k)))).
Qed.

(** * 3. From the sequences to the system *)

Lemma nat_mul_pos {n m : nat} : 0 < n -> 0 < m -> 0 < n * m.
Proof.
  destruct n as [|n]; [intro h; destruct (not_lt_zero_r _ h) |].
  destruct m as [|m]; [intros _ h; destruct (not_lt_zero_r _ h) |].
  intros _ _. exact (leq_succ (leq_zero_l _)).
Qed.

Lemma nat_mul_pos_l {n m : nat} : 0 < n * m -> 0 < n.
Proof.
  destruct n as [|n]; [intro h; destruct (not_lt_zero_r _ h) |].
  intros _. exact (leq_succ (leq_zero_l _)).
Qed.

Lemma pell_d_pos (a : nat) (ha : 1 < a) : 0 < pell_d a.
Proof.
  destruct a as [|[|c]]; [destruct (not_lt_zero_r _ ha) | destruct (lt_irrefl _ ha) |].
  rewrite pell_d_succ. exact (leq_succ (leq_zero_l _)).
Qed.

(** The witnesses at [m = 2ky]: [u = x_m], [v = y_m], [b = w + 1] with
    [w = 4yz(a − 1)] and [4yz = (d v²)²], and [s, t] the Pell pair of
    [b] at [k]. *)
Lemma mat_forward (a k : nat) (ha : 1 < a) (hk : 0 < k)
  : mat_witness a k (pell_x a k) (pell_y a k).
Proof.
  assert (ha' : 0 < a) by exact (leq_trans _ ha).
  assert (hY : 0 < pell_y a k) by exact (pell_y_strict a 0 k ha' hk).
  pose (m := k * pell_y a k * 2).
  assert (hm : 0 < m) by exact (nat_mul_pos (nat_mul_pos hk hY) _).
  assert (vp : 0 < pell_y a m) by exact (pell_y_strict a 0 m ha' hm).
  assert (yv : (pell_y a k * pell_y a k | pell_y a m))
    by exact (nat_divides_trans (pell_ysq_dvd a k) (pell_y_mul_dvd a (k * pell_y a k) 2)).
  assert (two : (2 | pell_y a m)).
  { apply (fst (nat_cong_zero_iff _ _)). refine (nat_cong_trans (pell_y_cong_two a m ha') _).
    apply (snd (nat_cong_zero_iff _ _)). exact (k * pell_y a k; idpath). }
  destruct (nat_divides_trans (nat_divides_mul_l' _ _) yv) as [e ee].
  destruct two as [f ef].
  pose (d := pell_d a). pose (v := pell_y a m). pose (u := pell_x a m).
  pose (z := d * d * v * f * f * e).
  assert (E4 : 4 * pell_y a k * z = (d * v * v) * (d * v * v)).
  { refine ((_ : _ = d * d * v * (f * 2) * (f * 2) * (e * pell_y a k)) @ _);
      [unfold z; nat_norm |].
    rewrite ef, ee. unfold v. nat_norm. }
  assert (hα : nat_cong u ((d * v * v) * (d * v * v)) 1).
  { exists u, (d * v * v * u).
    refine ((_ : _ = d * v * v * (d * v * v) + u * u) @ _); [nat_norm |].
    refine (_ @ (_ : 1 + d * v * v * (u * u) = _)); [| nat_norm].
    unfold u, v, d. rewrite (pell_eq a m ha'). nat_norm. }
  assert (hz : 0 < z).
  { exact (nat_mul_pos (nat_mul_pos (nat_mul_pos (nat_mul_pos (nat_mul_pos
      (pell_d_pos a ha) (pell_d_pos a ha)) vp)
      (nat_mul_pos_l (transport (fun s => 0 < s) ef^ vp)))
      (nat_mul_pos_l (transport (fun s => 0 < s) ef^ vp)))
      (nat_mul_pos_l (transport (fun s => 0 < s) ee^ vp))). }
  destruct (equiv_leq_add 2 a ha) as [c ec].
  pose (w := 4 * pell_y a k * z * (c + 1)).
  assert (hw : 0 < w)
    by exact (nat_mul_pos (nat_mul_pos (nat_mul_pos _ hY) hz) (leq_add_l 1 c)).
  assert (hb0 : 0 < w + 1) by exact (leq_add_l 1 w).
  assert (b1 : 1 < w + 1) by exact (nat_add_monotone hw (leq_refl 1)).
  assert (bm1 : nat_cong (4 * pell_y a k) (w + 1) 1).
  { assert (E : w + 1 = 1 + 4 * pell_y a k * (z * (c + 1))) by (unfold w; nat_norm).
    rewrite E. exact (nat_cong_add_mul _ _ _). }
  assert (ba : nat_cong u (w + 1) a).
  { assert (Ew : w + 1 = (d * v * v) * (d * v * v) * (c + 1) + 1)
      by (unfold w; rewrite E4; reflexivity).
    assert (Ea : 1 * (c + 1) + 1 = a) by (destruct ec; nat_norm).
    rewrite Ew. exact (transport (nat_cong u _) Ea
      (nat_cong_add (nat_cong_mul_r (c + 1) hα) (nat_cong_refl u 1))). }
  assert (sx := fst (pell_cong_of_cong (w + 1) a u k hb0 ha' ba)).
  assert (pc := snd (pell_cong_pred (w + 1) k hb0)). rewrite nat_add_sub_cancel_r in pc.
  (* The divisibility [4y ∣ w] is found by instance search. *)
  assert (tk : nat_cong (4 * pell_y a k) (pell_y (w + 1) k) k)
    by exact (nat_cong_divisor _ pc).
  exact (Build_mat_witness a k _ _ u v _ _ (w + 1) (pell_eq a k ha') (pell_eq a m ha')
    (pell_eq (w + 1) k hb0) b1 bm1 ba vp yv sx tk).
Qed.

(** Mathlib's [matiyasevic]. *)
Theorem matiyasevic_iff (a k x y : nat)
  : prod (1 < a) (prod (pell_x a k = x) (pell_y a k = y)) <-> mat_cond a k x y.
Proof.
  split.
  - intros [ha [ex ey]]. destruct ex, ey.
    refine (ha, (pell_y_ge a k (leq_trans _ ha), _)).
    destruct k as [|k]; [exact (inl (idpath, idpath)) |].
    exact (inr (mat_forward a (S k) ha _)).
  - intros [ha [hk [[e1 e0] | W]]].
    + rewrite e0 in hk. destruct (leq_antisym hk (leq_zero_l _))^.
      rewrite e1, e0. exact (ha, (idpath, idpath)).
    + exact (ha, mat_backward a k x y ha hk W).
Qed.
