(** The Kneser Lemma ([kneser_lemma]): for each positive degree a factor [q < 1],
    depending only on the degree, such that from any monic polynomial of that
    degree and any [c > |f 0|], a point [z] with [|z| ^ n < c] has [|f z| < q * c].

    Original, following H. Geuvers, F. Wiedijk and J. Zwanenburg, "A Constructive
    Proof of the Fundamental Theorem of Algebra without Using the Rationals",
    authors' preprint of the TYPES 2000 paper, Lemma 4 (pp. 9-10), read on the
    rendered pages, with the same [q = 1 - 3^(-2 n^2 - n)]. Their proof splits on
    [|f 0| < q c] or [|f 0| > 0] and applies their Main Lemma at an [eps] chosen for
    [c]. Here the split is on [|f 0| = 0] or [|f 0| > 0], and [kneser_main_exact]
    needs no [eps]. Where they take the [k]-th root of [-(b_0/a_0)/(b_k/a_k)], here
    [unit_part] names the two quotients.

    Contents:
    1. The unit part of a nonzero number
    2. The Kneser Lemma

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Ring RangeSum DecField Power
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Polynomial PolyEval PolyDegree.
From Quince.Analysis Require Import Complex ComplexModulus ComplexSeries ComplexExp.
From Quince.Complex Require Import CRoot KneserTop KneserMain CPolySum.
Local Open Scope hierarchy_scope.

#[local] Existing Instance CRoot.C_mult_commonoid.

(** * 1. The unit part of a nonzero number *)

Lemma unit_part `{lem : ExcludedMiddle} `{ua : Univalence} (w : C) (hw : w <> 0)
  : {u : C & ((Cmod u = 1) * (w = (C_of_R (Cmod w) * u)%hierarchy))%type}.
Proof.
  pose proof (Cmod_pos _ hw) as hp.
  pose proof (Rinv_l _ (Rlt_neq _ hp)) as I.
  refine (w * C_of_R (/ Cmod w); (_, _)).
  - rewrite Cmod_mult, Cmod_C_of_R, Rabs_pos_eq.
    + exact I.
    + exact (Rlt_le_incl _ _ (Rinv_pos _ hp)).
  - transitivity (w * C_of_R (Cmod w * / Cmod w)).
    { rewrite I. change (w = w * 1). cring_paths. }
    rewrite C_of_R_mult. cring_paths.
Qed.

Lemma R_pow_eq_1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (k : nat) (hx : 0 ≤ x) (e : pow x (S k) = 1) : x = 1.
Proof.
  destruct (Rlt_trichotomy x 1) as [[l | e0] | g].
  - pose proof (pow_lt_base x 1 k hx l) as K.
    rewrite e, pow_1_l in K. destruct (Rlt_irrefl _ K).
  - exact e0.
  - pose proof (pow_lt_base 1 x k (Rlt_le_incl _ _ Rlt_0_1) g) as K.
    rewrite e, pow_1_l in K. destruct (Rlt_irrefl _ K).
Qed.

(** * 2. The Kneser Lemma *)

(** The arithmetic that ends the proof, with [w = / pow 3 n] and [v = / pow 3 E]. *)
Lemma kneser_arith `{lem : ExcludedMiddle} `{ua : Univalence}
    (a0 A s w v c : R) (hw : 0 < w) (hL : a0 * v ≤ A) (hs : s - A ≤ (1 - w) * A)
    (hq : 0 < 1 - v * w) (hc : a0 < c)
  : a0 - A + (s - A) < (1 - v * w) * c.
Proof.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hw) hL) as K1.
  pose proof (Rmult_lt_compat_l _ _ _ hq hc) as K2.
  assert (E1 : w * (a0 * v) = a0 * (v * w)) by cring_paths.
  assert (E2 : (1 - w) * A = A - w * A) by cring_paths.
  assert (E3 : (1 - v * w) * a0 = a0 - a0 * (v * w)) by cring_paths.
  rewrite E1 in K1. rewrite E2 in hs. rewrite E3 in K2. linarith.
Qed.

Lemma inv_le_1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : 1 ≤ x) : / x ≤ 1.
Proof.
  assert (hx : 0 < x) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ hx)) h) as K.
  assert (e : / x * x = 1) by (cfield_paths; exact (Rlt_neq _ hx)).
  rewrite e, Rmult_1_r in K. exact K.
Qed.

Lemma inv_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (h : 1 < x) : / x < 1.
Proof.
  assert (hx : 0 < x) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_lt_compat_l _ _ _ (Rinv_pos _ hx) h) as K.
  assert (e : / x * x = 1) by (cfield_paths; exact (Rlt_neq _ hx)).
  rewrite e, Rmult_1_r in K. exact K.
Qed.

Lemma one_lt_pow3_S `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : 1 < pow 3 (S n).
Proof.
  rewrite pow_S. pose proof (one_le_pow3 n) as K.
  pose proof Rlt_0_1. linarith.
Qed.

(** The factor [q] lies strictly between [0] and [1]. *)
Lemma kneser_q_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (E n : nat) : 0 < 1 - / pow 3 E * / pow 3 (S n).
Proof.
  pose proof (inv_le_1 _ (one_le_pow3 E)) as v1.
  pose proof (inv_lt_1 _ (one_lt_pow3_S n)) as w1.
  pose proof (Rinv_pos _ (pow3_pos (S n))) as w0.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ w0) v1) as K.
  rewrite Rmult_1_l in K. linarith.
Qed.

Lemma kneser_q_lt `{lem : ExcludedMiddle} `{ua : Univalence}
    (E n : nat) : 1 - / pow 3 E * / pow 3 (S n) < 1.
Proof.
  pose proof (Rmult_lt_0_compat _ _ (Rinv_pos _ (pow3_pos E)) (Rinv_pos _ (pow3_pos (S n)))).
  linarith.
Qed.

Section Kneser.

  (** The step when [f 0 <> 0]. *)
  Lemma kneser_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (n : nat) (P : poly (R := C)) (hP : IsMonicDeg P (S n)) (c : R)
      (h0 : 0 < Cmod (pcoeff P 0)) (hc : Cmod (pcoeff P 0) < c)
    : {z : C & ((pow (Cmod z) (S n) < c)
        * (Cmod (eval P z) < (1 - / pow 3 (2 * (S n * S n))%nat * / pow 3 (S n)) * c)%hierarchy)%type}.
  Proof.
    destruct hP as [hm hd].
    pose (a := fun i => Cmod (pcoeff P i)).
    assert (hpos : forall i, 0 ≤ a i) by exact (fun i => Cmod_nonneg _).
    assert (han : a (S n) = 1) by (unfold a; rewrite hm; exact Cmod_1).
    destruct (kneser_main_exact n (a 0%nat) a h0 hpos han)
      as [r [k [[[[[[hr k1] k2] h3] h4] h5] h6]]].
    destruct k as [| k'].
    { destruct (not_lt_zero_r _ k1). }
    pose (A := a (S k') * pow r (S k')).
    change (a (S k') * pow r (S k')) with A in h4, h5, h6.
    assert (hA : 0 < A).
    { exact (Rlt_le_trans _ _ _ (Rdiv_pos _ _ h0 (pow3_pos _)) h4). }
    assert (hak : pcoeff P (S k') <> 0).
    { intro e. unfold A, a in hA. rewrite e, Cmod_0, ring_mult_0_l in hA.
      destruct (Rlt_irrefl _ hA). }
    assert (hb0 : pcoeff P 0%nat <> 0).
    { intro e. rewrite e, Cmod_0 in h0. destruct (Rlt_irrefl _ h0). }
    destruct (unit_part _ hb0) as [u0 [m0 e0]].
    destruct (unit_part _ hak) as [uk [mk ek]].
    change (Cmod (pcoeff P 0%nat)) with (a 0%nat) in e0.
    change (Cmod (pcoeff P (S k'))) with (a (S k')) in ek.
    assert (huk : uk <> 0).
    { intro e. rewrite e, Cmod_0 in mk. exact (Rlt_neq _ Rlt_0_1 mk^). }
    pose proof (decfield_inv_l uk huk) as Iu.
    pose (v := - u0 * / uk).
    assert (ev : v * uk = - u0).
    { unfold v. transitivity (- u0 * (/ uk * uk)).
      { cring_paths. }
      rewrite Iu. cring_paths. }
    assert (mv : Cmod v = 1).
    { pose proof (ap Cmod ev) as K.
      rewrite Cmod_mult, Cmod_neg, m0, mk, Rmult_1_r in K. exact K. }
    destruct (C_root_exists k' v) as [y ey].
    assert (my : Cmod y = 1).
    { refine (R_pow_eq_1 _ k' (Cmod_nonneg y) _).
      rewrite <- Cmod_npow, ey. exact mv. }
    pose (z := C_of_R r * y).
    assert (mz : Cmod z = r).
    { unfold z. rewrite Cmod_mult, Cmod_C_of_R, my, Rmult_1_r.
      exact (Rabs_pos_eq _ (Rlt_le_incl _ _ hr)). }
    assert (ez : npow z (S k') = C_of_R (pow r (S k')) * v).
    { unfold z. rewrite npow_mult_distrib, npow_C_of_R, ey. reflexivity. }
    pose (g := fun i => pcoeff P (S i) * npow z (S i)).
    assert (gk : g k' = - (C_of_R A * u0)).
    { unfold g. rewrite ez.
      assert (ea : C_of_R A = C_of_R (a (S k')) * C_of_R (pow r (S k'))).
      { exact (C_of_R_mult _ _). }
      rewrite ea.
      transitivity (C_of_R (a (S k')) * C_of_R (pow r (S k')) * (v * uk) * 1).
      2: { rewrite ev. cring_paths. }
      refine (ap (fun w => w * _) ek @ _). cring_paths. }
    assert (lead : Cmod (pcoeff P 0%nat + g k') = a 0%nat - A).
    { rewrite gk.
      assert (e : pcoeff P 0%nat + - (C_of_R A * u0) = C_of_R (a 0%nat - A) * u0).
      { refine (ap (fun w => w + _) e0 @ _).
        rewrite C_of_R_plus, C_of_R_neg.
        cring_paths. }
      rewrite e, Cmod_mult, Cmod_C_of_R, m0, Rmult_1_r.
      refine (Rabs_pos_eq _ _). linarith. }
    assert (Eg : forall i, Cmod (g i) = a (S i) * pow r (S i)).
    { intro i. unfold g. rewrite Cmod_mult, Cmod_npow, mz. reflexivity. }
    assert (Es : sum_range (fun i => Cmod (g i)) (S n)
                 = sum_range (fun i => a (S i) * pow r (S i)) (S n)).
    { exact (fold_range_ext _ _ _ _ _ (fun i _ => Eg i)). }
    assert (Ee : eval P z = (pcoeff P 0%nat + g k') + (sum_range g (S n) - g k')).
    { rewrite (eval_sum P _ hd z), C_sum_shift.
      change (pcoeff P 0%nat * 1 + sum_range g (S n)
              = pcoeff P 0%nat + g k' + (sum_range g (S n) - g k')).
      cring_paths. }
    refine (z; (_, _)).
    - rewrite mz. exact (Rle_lt_trans _ _ _ h3 hc).
    - rewrite Ee.
      refine (Rle_lt_trans _ _ _ (Cmod_triangle _ _) _).
      rewrite lead.
      pose proof (Cmod_sum_skip g k' (S n) k2) as K.
      rewrite Es, (Eg k') in K.
      change (a (S k') * pow r (S k')) with A in K.
      refine (Rle_lt_trans _ _ _ (Rplus_le_compat_l _ _ _ K) _).
      exact (kneser_arith _ A _ _ _ _ (Rinv_pos _ (pow3_pos (S n))) h4 h6 (kneser_q_pos _ n) hc).
  Qed.

  (** Geuvers, Wiedijk and Zwanenburg's Lemma 4, for degree [S n], with their
      [q = 1 - 3^(-2 (S n)^2 - S n)]. *)
  Theorem kneser_lemma `{lem : ExcludedMiddle} `{ua : Univalence} `{H : Funext} (n : nat)
    : {q : R & ((0 < q) * (q < 1) * (forall (P : poly (R := C)), IsMonicDeg P (S n)
        -> forall c : R, Cmod (eval P 0) < c
        -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval P z) < q * c)%hierarchy)%type}))%type}.
  Proof.
    refine (_; (kneser_q_pos (2 * (S n * S n))%nat n, kneser_q_lt _ n, fun P hP c hc => _)).
    rewrite eval_at_zero in hc.
    destruct (Rlt_trichotomy 0 (Cmod (pcoeff P 0%nat))) as [[l | e] | g].
    - exact (kneser_step n P hP c l hc).
    - assert (hc0 : 0 < c).
      { rewrite <- e in hc. exact hc. }
      refine (0; (_, _)).
      + rewrite Cmod_0, pow_S, ring_mult_0_l. exact hc0.
      + rewrite eval_at_zero, <- e.
        exact (Rmult_lt_0_compat _ _ (kneser_q_pos _ n) hc0).
    - destruct (Rlt_irrefl _ (Rlt_le_trans _ _ _ g (Cmod_nonneg _))).
  Qed.
End Kneser.
