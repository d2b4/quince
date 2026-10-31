(** Exponentiation is Diophantine: [Dfun f → Dfun g → Dfun (λν. (f
    ν)^(g ν))] ([dfun_pow]). The relation [m = nᵏ] is characterised
    through the Pell sequences ([pow_rel_iff]): for [0 < k] and [0 <
    n], [m = nᵏ] exactly when there are [w ≥ n, k] and a Pell solution
    [a = x_j(w + 1)] with [w ∣ y_j(w + 1)], so that [nᵏ < a], and [t]
    with [2an = t + n² + 1] and [m < t], such that [x_k(a) ≡ y_k(a)(a −
    n) + m (mod t)]; [x_k(a) ≡ y_k(a)(a − n) + nᵏ] always holds
    ([pell_x_sub_y_cong]), and [nᵏ < a ≤ t] makes the two remainders
    equal. Every condition is a [Drel] by [drel_pell_at] and
    [dio_rel_with].

    Original, following the statement of Mathlib's [eq_pow_of_pell] in
    [Mathlib/NumberTheory/PellMatiyasevic.lean] (Apache-2.0, at commit
    56a005855ea1), with [a − n] named by [n + c = a], the Pell equation
    in [w + 1] written as in [pell_eq_poly], [w = n + k] in place of
    [max n k], and the bound [nᵏ < 2an − n² − 1] reached through [a ≤
    t] ([pow_gap]); and Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Theorem 2.7, p. 35:10, for [dfun_pow].

    Contents:
    1. Bounds on powers
    2. The exponential relation
    3. Exponentiation is Diophantine (Theorem 2.7)

    Layer: Logic.
    Dependencies: Logic DioLogic, DioFun, DioPell, Pell, PellSolutions,
    PellDivides, PellCongruence, Matiyasevic; Combinatorics NatDivides,
    NatNormalize, NatCongruence; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import NatDivides NatNormalize NatCongruence.
From Quince.Logic Require Import DioLogic DioFun Pell PellSolutions PellDivides
  PellCongruence Matiyasevic DioPell.

Local Open Scope nat_scope.

(** * 1. Bounds on powers *)

Lemma nat_pow_pos (n k : nat) (hn : 0 < n) : 0 < nat_pow n k.
Proof.
  induction k as [|k IH]; [exact (leq_refl 1) | exact (nat_mul_pos hn IH)].
Qed.

Lemma nat_pow_lt_base (n m k : nat) (h : n < m) : nat_pow n (S k) < nat_pow m (S k).
Proof.
  refine (lt_leq_lt_trans (nat_mul_l_monotone n (nat_pow_r_monotone k (leq_succ_l h))) _).
  exact (nat_mul_r_strictly_monotone _ (nat_pow_pos m k (lt_leq_lt_trans (leq_zero_l n) h)) h).
Qed.

Lemma nat_pow_le_exp (n k w : nat) (hn : 0 < n) (h : k <= w) : nat_pow n k <= nat_pow n w.
Proof.
  destruct n as [|n]; [destruct (not_lt_zero_r _ hn) |].
  exact (nat_pow_l_monotone n h).
Qed.

Lemma nat_le_pow (n k : nat) (hk : 0 < k) : n <= nat_pow n k.
Proof.
  destruct n as [|n]; [exact (leq_zero_l _) |].
  refine (leq_trans _ (nat_pow_le_exp (S n) 1 k (leq_succ (leq_zero_l n)) hk)).
Qed.

(** For [0 < n < a], [2an = t + (n² + 1)] has a solution, and [a ≤ t]. *)
Lemma pow_gap (n a : nat) (hn : 0 < n) (hna : n < a)
  : {t : nat & prod (2 * a * n = t + (n * n + 1)) (a <= t)}.
Proof.
  destruct (equiv_leq_add 1 n hn) as [p ep]. destruct ep.
  destruct (equiv_leq_add _ _ hna) as [c ec]. destruct ec.
  exists (p * p + 3 * p + 2 * p * c + c + (c + S (p + 1))). split.
  - nat_norm.
  - exact ((equiv_leq_add _ _)^-1 (_; idpath)).
Qed.

(** * 2. The exponential relation *)

(** Mathlib's [eq_pow_of_pell] with each [∨] and [∃] truncated. *)
Definition pow_rel (n k m : nat) : Type
  := hor (prod (k = 0) (m = 1)) (prod (0 < k) (hor (prod (n = 0) (m = 0)) (prod (0 < n)
       (hexists (fun w => hexists (fun a => hexists (fun t => hexists (fun z =>
        hexists (fun c => hexists (fun x => hexists (fun y =>
          prod (prod (1 < a) (prod (pell_x a k = x) (pell_y a k = y)))
          (prod (n + c = a)
          (prod (merely (nat_cong t x (y * c + m)))
          (prod (2 * a * n = t + (n * n + 1))
          (prod (m < t)
          (prod (n <= w)
          (prod (k <= w)
                (a * a + w * z * (w * z) = (w + 1) * (w + 1) * (w * z) * (w * z) + 1)))))))
        ))))))))))).

(** At [k = 0] the first alternative holds. *)
Example pow_rel_zero : pow_rel 5 0 1 := tr (inl (idpath, idpath)).

Lemma pow_rel_iff (n k m : nat) : m = nat_pow n k <-> pow_rel n k m.
Proof.
  split.
  - intro e. apply (transport (pow_rel n k) e^). apply tr.
    destruct k as [|k]; [left; exact (idpath, idpath) |].
    right. refine (leq_succ (leq_zero_l k), tr _).
    destruct n as [|n]; [left; exact (idpath, idpath) |].
    right. refine (leq_succ (leq_zero_l n), _).
    pose (w := S n + S k).
    assert (hw : 0 < w) by exact (leq_succ (leq_zero_l _)).
    assert (hw1 : 1 < w + 1).
    { rewrite nat_add_comm. exact (leq_succ hw). }
    assert (hw1' : 0 < w + 1) by exact (leq_succ_l hw1).
    pose (a := pell_x (w + 1) w).
    assert (ha : 1 < a) by exact (pell_x_strict (w + 1) 0 w hw1 hw).
    assert (hz : (w | pell_y (w + 1) w)).
    { assert (pc := snd (pell_cong_pred (w + 1) w hw1')).
      rewrite nat_add_sub_cancel_r in pc.
      apply (fst (nat_cong_zero_iff _ _)).
      exact (nat_cong_trans pc (snd (nat_cong_zero_iff w w) (nat_divides_refl w))). }
    destruct hz as [z ez].
    assert (hpow : nat_pow (S n) (S k) < a).
    { refine (lt_leq_lt_trans (nat_pow_le_exp (S n) (S k) w _ (leq_add_l _ _)) _).
      refine (lt_lt_leq_trans (nat_pow_lt_base (S n) (w + 1) (n + S k) _) (pell_pow_le _ _)).
      rewrite nat_add_comm. exact (leq_succ (leq_add_r _ _)). }
    assert (hna : S n < a) by exact (lt_leq_lt_trans (nat_le_pow (S n) (S k) _) hpow).
    destruct (pow_gap (S n) a _ hna) as [t [ht hat]].
    destruct (equiv_leq_add _ _ (leq_succ_l hna)) as [c ec].
    assert (hac : S n + c = a) by exact (nat_add_comm _ _ @ ec).
    refine (tr (w; tr (a; tr (t; tr (z; tr (c; tr (pell_x a (S k); tr (pell_y a (S k); _)))))))).
    refine ((ha, (idpath, idpath)), (hac, (tr _, (ht, (lt_lt_leq_trans hpow hat,
      (leq_add_r _ _, (leq_add_l _ _, _))))))).
    + exact (pell_x_sub_y_cong a (S n) c t (S k) (leq_succ_l ha) hac ht).
    + apply (fst (pell_eq_poly (w + 1) a (w * z) hw1')).
      rewrite (nat_mul_comm w z), ez. exact (pell_eq (w + 1) w hw1').
  - intro r. strip_truncations. destruct r as [[ek em] | [hk r]].
    { destruct ek^, em^. reflexivity. }
    strip_truncations. destruct r as [[en em] | [hn r]].
    { destruct en^, em^. destruct k as [|k]; [destruct (not_lt_zero_r _ hk) | reflexivity]. }
    strip_truncations. destruct r as [w r]. strip_truncations. destruct r as [a r].
    strip_truncations. destruct r as [t r]. strip_truncations. destruct r as [z r].
    strip_truncations. destruct r as [c r]. strip_truncations. destruct r as [x r].
    strip_truncations.
    destruct r as [y [[ha [ex ey]] [hac [cg [ht [hmt [hnw [hkw hp]]]]]]]].
    strip_truncations. destruct ex, ey.
    assert (hw : 0 < w) by exact (leq_trans hn hnw).
    assert (hw1' : 0 < w + 1) by exact (leq_trans hw (leq_add_r _ _)).
    destruct (pell_solution (w + 1) a (w * z) hw1' (snd (pell_eq_poly (w + 1) a (w * z) hw1') hp))
      as [j [ea ewz]].
    destruct ea^.
    destruct j as [|j]; [destruct (lt_irrefl 1 ha) |].
    assert (hwj : w <= S j).
    { assert (pc := snd (pell_cong_pred (w + 1) (S j) hw1')).
      rewrite nat_add_sub_cancel_r, <- ewz in pc.
      apply (leq_divides _ _ (leq_succ (leq_zero_l j))).
      apply (fst (nat_cong_zero_iff _ _)).
      refine (nat_cong_trans (nat_cong_sym pc) _).
      apply (snd (nat_cong_zero_iff _ _)). exists z. apply nat_mul_comm. }
    set (a := pell_x (w + 1) (S j)) in *.
    assert (hpow : nat_pow n k < a).
    { refine (lt_leq_lt_trans (nat_pow_le_exp n k (S j) hn (leq_trans hkw hwj)) _).
      refine (lt_lt_leq_trans (nat_pow_lt_base n (w + 1) j _) (pell_pow_le _ _)).
      rewrite nat_add_comm. exact (leq_succ hnw). }
    assert (hna : n < a) by exact (lt_leq_lt_trans (nat_le_pow n k hk) hpow).
    assert (hat : a <= t).
    { destruct (pow_gap n a hn hna) as [t' [ht' hat']].
      assert (E : t' = t) by exact (isinj_nat_add_r (n * n + 1) _ _ (ht'^ @ ht)).
      destruct E. exact hat'. }
    assert (cn := pell_x_sub_y_cong a n c t k (leq_succ_l ha) hac ht).
    assert (cm : nat_cong t (nat_pow n k + pell_y a k * c) (m + pell_y a k * c)).
    { rewrite (nat_add_comm (nat_pow n k)), (nat_add_comm m).
      exact (nat_cong_trans (nat_cong_sym cn) cg). }
    exact (nat_cong_lt_eq (nat_cong_add_cancel cm) (lt_lt_leq_trans hpow hat) hmt)^.
Qed.

(** * 3. Exponentiation is Diophantine (Theorem 2.7) *)

(** Variables: [m] is [0], [n] is [1], [k] is [2]. *)
Theorem drel_pow : Drel (fun ν => ν 0 = nat_pow (ν 1) (ν 2)).
Proof.
  refine (drel_equiv (fun ν => pow_rel_iff (ν 1) (ν 2) (ν 0)) _).
  unfold pow_rel. dio_rel_with ltac:(exact (drel_pell_at _ _ _ _)).
Defined. (* data: the formula is built *)

Theorem dfun_pow {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Dfun (fun ν => nat_pow (f ν) (g ν)).
Proof.
  refine (dfun_bin (fun i j k =>
    df_ren (fun p => match p with 0 => i | 1 => j | _ => k end) drel_pow.1) nat_pow _ hf hg).
  intros i j k ν. exact (iff_compose (df_sem_ren _ drel_pow.1 ν) (drel_pow.2 _)).
Defined. (* data: the formula is built *)
