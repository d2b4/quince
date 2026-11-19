(** [k]-th roots in [C] as values, with no [ExcludedMiddle] while [R] is
    [Reals/Axioms], whose order is decidable (on the cuts deciding it takes
    [ExcludedMiddle]): for odd [n], a root of any [w] ([C_odd_root]); for every [k], a
    root of [w] of order [k + 1] ([C_root_exists]).

    Original; the route is the one written in the concept map's hint, not taken
    from Geuvers, Wiedijk and Zwanenburg's sources, which were not read. For odd
    [n] and [Re w <> 0], the real function
    [t |-> Im (conj w * (1 + i t) ^ n)] changes sign, since its top term is
    [± Re w * t ^ n]; a zero [t] makes [(1 + i t) ^ n] a real multiple of [w], and a
    real odd root ([R_odd_root]) scales it. For [Re w = 0], [w] is real times [i],
    and [i] is an odd power of [± i]. An even order takes a square root
    ([C_sqrt_exists]) and halves the order. The polar form would need
    [ExcludedMiddle] through [cos_pi].

    Contents:
    1. Odd powers of [i] and of a negation
    2. The powers of [1 + i t] as a list
    3. The sign change
    4. Odd roots
    5. Every order

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  Field DecField OrderedRing OrderedField Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import RingHom PolyCongruence PolyList PolyEval
  PolyDegree.
From Quince.Analysis Require Import Continuity PolyFun Complex ComplexModulus ComplexSeries
  ComplexExp.
From Quince.Combinatorics Require Import NatDouble.
From Quince.Complex Require Import CPolyBound CSqrt COddRoot.
Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

#[local] Instance C_mult_commonoid `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsCommutativeMonoid (A := C) mult one
  := iscommutativemonoid_mult_iscommutativering.

Lemma Rmult_cancel_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (c x : R) (hc : c <> 0) (e : c * x = 0) : x = 0.
Proof.
  pose proof (Rinv_l c hc) as I.
  assert (A : x = c / c * x) by (rewrite I; cring_paths).
  assert (B : c / c * x = / c * (c * x)) by cring_paths.
  rewrite A, B, e. cring_paths.
Qed.

(** * 1. Odd powers of [i] and of a negation *)

Lemma Cnpow_double `{lem : ExcludedMiddle} `{ua : Univalence}
  (y : C) (j : nat) : npow y (j + j)%nat = npow (y * y) j.
Proof. rewrite npow_add, npow_mult_distrib. reflexivity. Qed.

Lemma Cnpow_neg_odd `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : C) (j : nat) : npow (- x) (S (j + j)) = - npow x (S (j + j)).
Proof.
  rewrite !npow_succ, !Cnpow_double.
  assert (e : (- x) * (- x) = x * x) by cring_paths.
  rewrite e. cring_paths.
Qed.

Lemma neg_one_npow `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) : (npow (- (1 : C)) j = 1) + (npow (- (1 : C)) j = - 1).
Proof.
  induction j as [| j [e | e]].
  - exact (inl idpath).
  - right. rewrite npow_succ, e. cring_paths.
  - left. rewrite npow_succ, e. cring_paths.
Qed.

Lemma Ci_npow_odd `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) : (npow Ci (S (j + j)) = Ci) + (npow Ci (S (j + j)) = - Ci).
Proof.
  rewrite npow_succ, Cnpow_double, Ci_sq.
  destruct (neg_one_npow j) as [e | e]; rewrite e; [left | right]; cring_paths.
Qed.

Lemma Ci_odd_root `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) : {e : C & npow e (S (j + j)) = Ci}.
Proof.
  destruct (Ci_npow_odd j) as [e | e].
  - exact (Ci; e).
  - refine (- Ci; _). rewrite Cnpow_neg_odd, e. cring_paths.
Qed.

(** * 2. The powers of [1 + i t] as a list *)

Lemma lin_pow_list `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : {p : list C & ((forall z : C, leval idmap z p = npow (1 + Ci * z)%hierarchy n)
       * (coeff p n = npow Ci n)
       * (forall k, coeff p (S n + k)%nat = 0))%type}.
Proof.
  induction n as [| n [p [[e1 e2] e3]]].
  - refine ([1]; (fun z => _, _, coeff_length [1])).
    + cbn. cring_paths.
    + reflexivity.
  - pose proof (coeff_pmul_top p n e3 [1, Ci] 1 (coeff_length [1, Ci])) as [t1 t2].
    refine (pmul [1, Ci] p; (fun z => _, _, t2)).
    + rewrite (leval_pmul idmap z [1, Ci] p), e1, npow_succ.
      assert (L : leval idmap z [1, Ci] = 1 + Ci * z) by (cbn; cring_paths).
      rewrite L. reflexivity.
    + exact (t1 @ ap (fun u => Ci * u) e2).
Qed.

Lemma polyfun_lin_pow `{ua : Univalence} `{Funext} (n : nat)
  : ((IsPolyFun (fun t => Re (npow (1 + Ci * C_of_R t)%hierarchy n)))
     * (IsPolyFun (fun t => Im (npow (1 + Ci * C_of_R t)%hierarchy n))))%type.
Proof.
  induction n as [| n [hr hi]].
  - exact (polyfun_const 1, polyfun_const 0).
  - split.
    + refine (polyfun_ext _ _ (fun t => _)
                (polyfun_minus _ _ hr (polyfun_mult _ _ polyfun_id hi))).
      rewrite npow_succ. cbn. cring_paths.
    + refine (polyfun_ext _ _ (fun t => _)
                (polyfun_plus _ _ hi (polyfun_mult _ _ polyfun_id hr))).
      rewrite npow_succ. cbn. cring_paths.
Qed.

(** * 3. The sign change *)

Lemma sign_arith `{lem : ExcludedMiddle} `{ua : Univalence}
  (c e A : R) (hc : c <> 0) (hA : 0 < A) (he : Rabs e ≤ Rabs c / 2 * A)
  : ((0 < c * (c * A + e)) * (c * (c * (- A) + e) < 0))%type.
Proof.
  pose proof (Rabs_pos_lt _ hc) as ha.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ ha) he) as K.
  rewrite <- Rabs_mult in K.
  assert (s : Rabs c * (Rabs c / 2 * A) = (Rabs c * Rabs c * A) / 2) by cring_paths.
  rewrite s, <- Rabs_mult in K.
  pose proof (Rle_0_sqr c) as Sq.
  assert (ec : Rabs (c * c) = c * c) by exact (Rabs_right _ Sq).
  rewrite ec in K.
  pose proof (Rabs_le_bounds _ _ K) as [k1 k2].
  assert (Pc : 0 < c * c).
  { destruct Sq as [l | z]; [exact l |].
    pose proof (ap Rabs z) as Z.
    rewrite Rabs_mult, Rabs_R0 in Z.
    pose proof (Rmult_lt_0_compat _ _ ha ha) as P.
    rewrite <- Z in P. destruct (Rlt_irrefl _ P). }
  pose proof (Rmult_lt_0_compat _ _ Pc hA) as Ps.
  pose proof (Rdiv_pos _ 2 Ps Rlt_0_2) as Ph.
  assert (d : c * c * A = c * c * A / 2 + c * c * A / 2).
  { cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
  assert (e1 : c * (c * A + e) = c * c * A + c * e) by cring_paths.
  assert (e2 : c * (c * (- A) + e) = - (c * c * A) + c * e) by cring_paths.
  rewrite e1, e2. split; linarith.
Qed.

Lemma Im_sub_mult_real `{ua : Univalence}
  (u a : C) (x : R) : Im (u - a * C_of_R x) = Im u - Im a * x.
Proof. cbn. cring_paths. Qed.

Lemma lin_im_root `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (j : nat) (w : C) (hw : Re w <> 0)
  : {t : R & Im (Cconj w * npow (1 + Ci * C_of_R t) (S (j + j))) = 0}.
Proof.
  set (n := S (j + j)).
  set (a := Cconj w * npow Ci n).
  set (c := Im a).
  set (G := fun t => Im (Cconj w * npow (1 + Ci * C_of_R t) n)).
  assert (hc : c <> 0).
  { unfold c, a, n. destruct (Ci_npow_odd j) as [e | e]; rewrite e; cbn; intro z; apply hw.
    - refine (_ @ z). cring_paths.
    - assert (y : - Re w = 0) by (refine (_ @ z); cring_paths).
      assert (Y : Re w = - (- Re w)) by cring_paths.
      rewrite Y, y. cring_paths. }
  destruct (lin_pow_list n) as [q [[e1 e2] e3]].
  set (p := pscale (Cconj w) q).
  assert (ep1 : forall z, leval idmap z p = Cconj w * npow (1 + Ci * z) n).
  { intro z. unfold p. rewrite (leval_pscale idmap z (Cconj w) q), e1. reflexivity. }
  assert (ep2 : coeff p n = a) by (unfold p, a; rewrite coeff_pscale, e2; reflexivity).
  assert (ep3 : forall k, coeff p (S n + k)%nat = 0).
  { intro k. unfold p. rewrite coeff_pscale, e3. cring_paths. }
  pose proof (Rabs_pos_lt _ hc) as ha.
  pose proof (Rdiv_pos _ 2 ha Rlt_0_2) as he.
  destruct (leval_dominant n p ep3 (Rabs c / 2) he) as [R0 [h0 B]].
  assert (K : forall t, R0 ≤ Rabs t
              -> Rabs (G t - c * pow t n) ≤ Rabs c / 2 * pow (Rabs t) n).
  { intros t ht. specialize (B (C_of_R t)). rewrite Cmod_C_of_R in B. specialize (B ht).
    rewrite ep1, ep2, npow_C_of_R in B.
    pose proof (Rabs_Im_le (Cconj w * npow (1 + Ci * C_of_R t) n - a * C_of_R (pow t n))) as L.
    rewrite Im_sub_mult_real in L. exact (Rle_trans _ _ _ L B). }
  pose proof Rlt_0_1 as ho.
  set (M := R0 + 1).
  assert (hM : 0 < M) by (unfold M; linarith).
  assert (aM : Rabs M = M) by exact (Rabs_right _ (Rlt_le_incl _ _ hM)).
  assert (aN : Rabs (- M) = M) by (rewrite Rabs_Ropp; exact aM).
  assert (RM : R0 ≤ M) by (unfold M; linarith).
  pose proof (pow_lt _ n hM) as hA.
  set (A := pow M n) in *.
  pose proof (K M (Rle_rewrite_r aM^ RM)) as K1.
  pose proof (K (- M) (Rle_rewrite_r aN^ RM)) as K2.
  rewrite aM in K1. rewrite aN in K2.
  assert (nA : pow (- M) n = - A) by exact (pow_neg_odd M j).
  rewrite nA in K2.
  assert (s2 : 0 < c * G M).
  { pose proof (fst (sign_arith c _ A hc hA K1)) as S.
    assert (E : c * (c * A + (G M - c * A)) = c * G M) by cring_paths.
    rewrite E in S. exact S. }
  assert (s1 : c * G (- M) < 0).
  { pose proof (snd (sign_arith c _ A hc hA K2)) as S.
    assert (E : c * (c * (- A) + (G (- M) - c * (- A))) = c * G (- M)) by cring_paths.
    rewrite E in S. exact S. }
  assert (hG : IsPolyFun G).
  { destruct (polyfun_lin_pow n) as [hr hi].
    refine (polyfun_ext _ _ (fun t => _)
              (polyfun_plus _ _ (polyfun_scal (Re (Cconj w)) _ hi)
                 (polyfun_scal (Im (Cconj w)) _ hr))).
    reflexivity. }
  destruct (sign_change_root (fun t => c * G t) (polyfun_continuous _ (polyfun_scal c _ hG))
              M hM s1 s2) as [t e].
  exact (t; Rmult_cancel_zero c _ hc e).
Qed.

(** * 4. Odd roots *)

Lemma Cconj_mult_self `{ua : Univalence} (w : C) : Cconj w * w = C_of_R (C_norm_sq w).
Proof. apply path_C; cbn; unfold C_norm_sq; cring_paths. Qed.

Lemma Cconj_neq_0 `{ua : Univalence} (w : C) (hw : w <> 0) : Cconj w <> 0.
Proof.
  intro e. apply hw. rewrite <- (Cconj_involutive w), e. apply path_C; cbn; cring_paths.
Qed.

Theorem C_odd_root `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (j : nat) (w : C) : {z : C & npow z (S (j + j)) = w}.
Proof.
  destruct (R_decpaths (Re w) 0) as [r | r].
  - destruct (R_odd_root j (Im w)) as [y hy].
    destruct (Ci_odd_root j) as [e he].
    refine (C_of_R y * e; _).
    rewrite npow_mult_distrib, npow_C_of_R, hy, he.
    apply path_C; cbn.
    + rewrite r. cring_paths.
    + cring_paths.
  - destruct (lin_im_root j w r) as [t ht].
    set (g := npow (1 + Ci * C_of_R t) (S (j + j))) in *.
    assert (hw : w <> 0) by (intro z; apply r; rewrite z; reflexivity).
    pose proof (Cconj_neq_0 w hw) as hv.
    assert (hl : (1 + Ci * C_of_R t : C) <> 0).
    { intro z. apply R1_neq_R0. refine (_ @ ap Re z). cbn. cring_paths. }
    pose proof (Cnpow_neq_0 _ hl (S (j + j))) as hg.
    set (s := Re (Cconj w * g)).
    assert (es : Cconj w * g = C_of_R s) by (apply path_C; [reflexivity | exact ht]).
    assert (hs : s <> 0).
    { intro z. apply hg. refine (@intdom_mult_cancel_l C _ _ _ _ _ isintegraldomain_isdecfield (Cconj w) _ _ hv _).
      rewrite es, z. apply path_C; cbn; cring_paths. }
    destruct (R_odd_root j (C_norm_sq w / s)) as [y hy].
    refine (C_of_R y * (1 + Ci * C_of_R t); _).
    rewrite npow_mult_distrib, npow_C_of_R, hy.
    refine (@intdom_mult_cancel_l C _ _ _ _ _ isintegraldomain_isdecfield (Cconj w) _ _ hv _).
    assert (E : Cconj w * (C_of_R (C_norm_sq w / s) * g)
                = C_of_R (C_norm_sq w / s) * (Cconj w * g)) by cring_paths.
    rewrite E, es, Cconj_mult_self, <- C_of_R_mult.
    apply ap.
    pose proof (Rinv_l s hs) as I.
    refine (_ @ ap (fun u => C_norm_sq w * u) I @ _); cring_paths.
Qed.

(** * 5. Every order *)

Theorem C_root_exists `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (k : nat) (w : C) : {z : C & npow z (S k) = w}.
Proof.
  revert w. induction k as [n IH] using nat_ind_strong. intro w.
  destruct (nat_parity n) as [[j e] | [j e]]; rewrite nat_double_plus in e.
  - destruct (C_odd_root j w) as [z p]. refine (z; _). rewrite e. exact p.
  - destruct (C_sqrt_exists w) as [r q].
    assert (l : (j < n)%nat) by (rewrite e; exact _).
    destruct (IH j l r) as [z p].
    refine (z; _). rewrite e.
    assert (a : (S (S (j + j)) = S j + S j)%nat) by exact (ap S (nat_add_succ_r j j)^).
    rewrite a, npow_add, p. exact q.
Qed.
