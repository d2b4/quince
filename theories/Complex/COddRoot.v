(** Roots of odd degree in the reals, by the intermediate value theorem and with
    no [ExcludedMiddle] while [R] is [Reals/Axioms], whose order is decidable (on the
    cuts deciding it takes [ExcludedMiddle]): odd roots of a real number ([R_odd_root]) and a root of a
    monic real polynomial of odd degree ([odd_degree_root]).

    Original. [odd_degree_root] is the step of the Kneser route in the concept
    map's hint: a sign change on [[-M, M]]. The polynomial is a quotient, so its
    bound is only merely known; [<] is decidable, so a search over [nat] gives
    the point as a value. The bound comes from [leval_dominant] over [C]; the real
    form [leval_dominant_R] restricts it to real arguments.

    Contents:
    1. A sign change gives a root
    2. Odd powers and odd roots
    3. The top term dominates over [R]
    4. Monic polynomials of odd degree

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Monoid Ring Field
  OrderedRing OrderedField Power CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Pow
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import RingHom Polynomial PolyCongruence PolyList
  PolyEval PolyDegree.
From Quince.Analysis Require Import Continuity ExtremeValue IntermediateValue PolyFun Complex
  ComplexModulus ComplexSeries ComplexExp.
From Quince.Combinatorics Require Import BoundedSearch.
From Quince.Complex Require Import CPolyBound.
Local Open Scope hierarchy_scope.

(** * 1. A sign change gives a root *)

Lemma sign_change_root `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (hf : forall x, continuity_pt f x) (M : R) (hM : 0 < M)
    (h1 : f (- M) < 0) (h2 : 0 < f M)
  : {t : R & f t = 0}.
Proof.
  assert (l : - M ≤ M) by linarith.
  destruct (ivt_zero f (- M) M l (fun x _ _ => hf x) (inl h1) (inl h2)) as [c [_ e]].
  exact (c; e).
Qed.

(** * 2. Odd powers and odd roots *)

Lemma pow_neg_odd `{ua : Univalence}
  (x : R) (j : nat) : pow (- x) (S (j + j)) = - pow x (S (j + j)).
Proof.
  assert (E : forall y : R, pow y (j + j) = pow (y * y) j).
  { intro y. rewrite pow_plus, pow_mult_distrib. reflexivity. }
  rewrite !pow_S, !E.
  assert (e : (- x) * (- x) = x * x) by cring_paths.
  rewrite e. cring_paths.
Qed.

Lemma pow_self_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) (h : 1 ≤ x) : x ≤ pow x (S n).
Proof.
  rewrite pow_S.
  assert (h0 : 0 ≤ x) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_le_compat_l _ _ _ h0 (pow_R1_Rle _ n h)) as L.
  rewrite Rmult_1_r in L. exact L.
Qed.

Theorem R_odd_root `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (j : nat) (b : R) : {x : R & pow x (S (j + j)) = b}.
Proof.
  pose proof Rlt_0_1 as ho.
  pose proof (Rabs_le_bounds _ _ (Rle_refl (Rabs b))) as [b1 b2].
  pose proof (Rabs_pos b) as Nb.
  set (M := Rabs b + 1).
  assert (hM1 : 1 ≤ M) by (unfold M; linarith).
  assert (hM : 0 < M) by linarith.
  pose proof (pow_self_le M (j + j) hM1) as A.
  assert (s1 : pow (- M) (S (j + j)) - b < 0).
  { rewrite pow_neg_odd. unfold M in *. linarith. }
  assert (s2 : 0 < pow M (S (j + j)) - b) by (unfold M in *; linarith).
  destruct (sign_change_root (fun x => pow x (S (j + j)) - b)
              (polyfun_continuous _ (polyfun_minus _ _ (polyfun_pow _ _ polyfun_id) (polyfun_const b)))
              M hM s1 s2) as [x e].
  exists x. cbn beta in e. linarith.
Qed.

(** * 3. The top term dominates over [R] *)

Lemma leval_map_C `{ua : Univalence} (x : R) (p : list R)
  : leval idmap (C_of_R x) (list_map C_of_R p) = C_of_R (leval idmap x p).
Proof.
  induction p as [| a p IH]; [reflexivity |].
  cbn [leval list_map]. rewrite IH. cbn. apply path_C; cbn; cring_paths.
Qed.

Lemma coeff_map_C (p : list R) (k : nat)
  : coeff (list_map C_of_R p) k = C_of_R (coeff p k).
Proof.
  revert k. induction p as [| a p IH]; intro k.
  - destruct k; reflexivity.
  - destruct k; [reflexivity | exact (IH k)].
Qed.

Lemma leval_dominant_R `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (p : list R) (hp : forall k, coeff p (S n + k)%nat = 0) (eps : R)
    (he : 0 < eps)
  : {R0 : R & ((0 < R0)
      * (forall x, R0 ≤ Rabs x
         -> Rabs (leval idmap x p - coeff p n * pow x n) ≤ eps * pow (Rabs x) n))%type}.
Proof.
  assert (hq : forall k, coeff (list_map C_of_R p) (S n + k)%nat = 0).
  { intro k. rewrite coeff_map_C, hp. reflexivity. }
  destruct (leval_dominant n _ hq eps he) as [R0 [h0 B]].
  refine (R0; (h0, fun x hx => _)).
  specialize (B (C_of_R x)). rewrite Cmod_C_of_R in B. specialize (B hx).
  rewrite leval_map_C, coeff_map_C, npow_C_of_R in B.
  assert (E : C_of_R (leval idmap x p) - C_of_R (coeff p n) * C_of_R (pow x n)
              = C_of_R (leval idmap x p - coeff p n * pow x n)).
  { rewrite <- C_of_R_mult, <- C_of_R_neg, <- C_of_R_plus. reflexivity. }
  rewrite E, Cmod_C_of_R in B. exact B.
Qed.

(** * 4. Monic polynomials of odd degree *)

Lemma leval_odd_sign `{lem : ExcludedMiddle} `{ua : Univalence}
  (j : nat) (p : list R) (hp : forall k, coeff p (S (S (j + j)) + k)%nat = 0)
    (h1 : coeff p (S (j + j)) = 1)
  : merely {N : nat & ((0 < INR N) * (0 < leval idmap (INR N) p)
      * (leval idmap (- INR N) p < 0))%type}.
Proof.
  pose proof Rlt_0_1 as ho.
  pose proof (Rdiv_pos 1 2 ho Rlt_0_2) as hh.
  destruct (leval_dominant_R _ p hp (1 / 2) hh) as [R0 [h0 B]].
  refine (Trunc_functor _ _ (archimedes (R0 + 1))). intros [N hN].
  refine (N; _).
  set (M := INR N) in *.
  assert (M1 : 1 ≤ M) by linarith.
  assert (M0 : 0 < M) by linarith.
  assert (aM : Rabs M = M) by exact (Rabs_right _ (Rlt_le_incl _ _ M0)).
  assert (aN : Rabs (- M) = M) by (rewrite Rabs_Ropp; exact aM).
  pose proof (pow_self_le M (j + j) M1) as A.
  assert (AP : 0 < pow M (S (j + j))) by linarith.
  pose proof (B M) as B1. pose proof (B (- M)) as B2.
  rewrite aM in B1. rewrite aN, pow_neg_odd, h1 in B2. rewrite h1 in B1.
  assert (R0M : R0 ≤ M) by linarith.
  pose proof (Rabs_le_bounds _ _ (B1 R0M)) as [c1 c2].
  pose proof (Rabs_le_bounds _ _ (B2 R0M)) as [d1 d2].
  assert (hA : 0 < 1 / 2 * pow M (S (j + j))) by exact (Rmult_lt_0_compat _ _ hh AP).
  assert (e : pow M (S (j + j)) = 1 / 2 * pow M (S (j + j)) + 1 / 2 * pow M (S (j + j))).
  { cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
  refine (M0, _, _).
  - assert (g : (1 : R) * pow M (S (j + j)) = pow M (S (j + j))) by cring_paths.
    rewrite g in c1. linarith.
  - assert (g : (1 : R) * - pow M (S (j + j)) = - pow M (S (j + j))) by cring_paths.
    rewrite g in d2. linarith.
Qed.

#[local] Instance decidable_R_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : Decidable (x < y).
Proof.
  destruct (Rlt_trichotomy x y) as [[l | e] | g].
  - exact (inl l).
  - right. intro l. rewrite e in l. exact (Rlt_irrefl _ l).
  - right. intro l. exact (Rlt_irrefl _ (Rlt_trans _ _ _ l g)).
Defined. (* data: the test the search in [odd_degree_root] runs *)

(** The sign change at [± N], found by a search, so the root is a value. *)
Theorem odd_degree_root `{lem : ExcludedMiddle} `{ua : Univalence}
  `{Funext} (P : poly (R := R)) (j : nat) (hP : IsMonicDeg P (S (j + j)))
  : {x : R & eval P x = 0}.
Proof.
  assert (Ne : merely {N : nat & ((0 < INR N) * (0 < eval P (INR N))
                                   * (eval P (- INR N) < 0))%type}).
  { destruct hP as [h1 hd]. revert P h1 hd. srapply Quotient_ind_hprop. intros p h1 hd.
    exact (leval_odd_sign j p hd h1). }
  destruct (minimal_n (fun N => ((0 < INR N) * (0 < eval P (INR N))
                                 * (eval P (- INR N) < 0))%type) (fun N => _) Ne)
    as [N [[h0 a] b]].
  assert (cont : forall x, continuity_pt (eval P) x).
  { intro x. refine (Trunc_rec _ (polyfun_eval P)). intro hf. exact (polyfun_continuous _ hf x). }
  exact (sign_change_root (eval P) cont (INR N) h0 b a).
Qed.
