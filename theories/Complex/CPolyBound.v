(** The top term of a complex polynomial dominates on large circles
    ([poly_dominant]), so the polynomial's modulus lies between half and twice
    that of the top term there ([poly_bounds]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Proposition 5.3.1 (p. 85), read
    in the authors' PDF on the rendered page. Beck factors out [a_d z^d] and takes
    the limit of the sum left inside. Here [leval_dominant] goes down the list,
    one coefficient at a time, for any [eps], with no division by [z].

    Contents:
    1. The top term dominates, on lists and on polynomials
    2. Proposition 5.3.1

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Monoid Ring Field Power
  CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import RingHom Polynomial PolyCongruence PolyList
  PolyEval PolyDegree.
From Quince.Analysis Require Import Complex ComplexModulus ComplexSeries.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. The top term dominates *)

Lemma dominant_arith (m x A e : R) (he : 0 < e) (hx : m / e ≤ x) (hA : 1 ≤ A) (hx0 : 0 ≤ x)
  : m + x * (e * A) ≤ (e + e) * (x * A).
Proof.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ he) hx) as K.
  assert (E : m / e * e = m).
  { pose proof (Rinv_l e (Rlt_neq e he)) as I.
    refine (_ @ ap (fun u => m * u) I @ _); cring_paths. }
  rewrite E in K.
  pose proof (Rmult_le_compat_l _ _ _ (Rmult_le_pos _ _ hx0 (Rlt_le_incl _ _ he)) hA) as L.
  rewrite Rmult_1_r in L.
  assert (e1 : (e + e) * (x * A) = x * e * A + x * (e * A)) by cring_paths.
  rewrite e1. linarith.
Qed.

Lemma leval_dominant (n : nat) : forall (p : list C) (hp : forall k, coeff p (S n + k)%nat = 0)
    (eps : R) (he : 0 < eps),
  {R0 : R & ((0 < R0)
    * (forall z, R0 ≤ Cmod z
       -> Cmod (leval idmap z p - coeff p n * npow z n) ≤ eps * pow (Cmod z) n))%type}.
Proof.
  induction n as [| n IH]; intros p hp eps he.
  { refine (1; (Rlt_0_1, fun z hz => _)).
    assert (Z : leval idmap z p - coeff p 0 * npow z 0 = (0 : C)).
    { destruct p as [|a q].
      { cbn. cring_paths. }
      { assert (V : leval idmap z q = 0).
        { refine (leval_vanish _ _ q _). exact (fun k => hp k). }
        cbn. rewrite V. cring_paths. } }
    rewrite Z, Cmod_0.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ he) (pow_le _ _ (Cmod_nonneg _))). }
  destruct p as [|a q].
  { refine (1; (Rlt_0_1, fun z hz => _)).
    assert (Z : leval idmap z nil - coeff nil n.+1 * npow z n.+1 = (0 : C)).
    { cbn. cring_paths. }
    rewrite Z, Cmod_0.
    exact (Rmult_le_pos _ _ (Rlt_le_incl _ _ he) (pow_le _ _ (Cmod_nonneg _))). }
  pose proof (Rdiv_pos eps 2 he Rlt_0_2) as he2.
  destruct (IH q (fun k => hp k) (eps / 2) he2) as [R1 [h1 B1]].
  pose proof (Cmod_nonneg a) as Na.
  pose proof (Rmult_le_pos _ _ Na (Rlt_le_incl _ _ (Rinv_pos _ he2))) as Nb.
  pose proof Rlt_0_1 as ho.
  refine (R1 + 1 + Cmod a / (eps / 2); (_, fun z hz => _)).
  { linarith. }
  assert (x1 : 1 ≤ Cmod z) by linarith.
  assert (xR : R1 ≤ Cmod z) by linarith.
  assert (xa : Cmod a / (eps / 2) ≤ Cmod z) by linarith.
  assert (E : leval idmap z (a :: q) - coeff (a :: q) n.+1 * npow z n.+1
              = a + z * (leval idmap z q - coeff q n * npow z n)).
  { cbn. cring_paths. }
  rewrite E.
  refine (Rle_trans _ _ _ (Cmod_triangle _ _) _).
  rewrite Cmod_mult.
  pose proof (Rmult_le_compat_l _ _ _ (Cmod_nonneg z) (B1 z xR)) as K.
  refine (Rle_trans _ _ _ (Rplus_le_compat_l _ _ _ K) _).
  pose proof (dominant_arith (Cmod a) (Cmod z) (pow (Cmod z) n) (eps / 2) he2 xa
                (pow_R1_Rle _ _ x1) (Cmod_nonneg z)) as A.
  assert (e2 : eps / 2 + eps / 2 = eps) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
  rewrite e2 in A. rewrite pow_S. exact A.
Qed.

Theorem poly_dominant `{Funext} (P : poly (R := C)) (n : nat) (hP : deg_lt P (S n)) (eps : R)
    (he : 0 < eps)
  : merely {R0 : R & ((0 < R0)
      * (forall z, R0 ≤ Cmod z
         -> Cmod (eval P z - pcoeff P n * npow z n) ≤ eps * pow (Cmod z) n))%type}.
Proof.
  revert P hP. srapply Quotient_ind_hprop. intros p hp.
  exact (tr (leval_dominant n p hp eps he)).
Qed.

(** * 2. Proposition 5.3.1 *)

(** Beck's Proposition 5.3.1, its two inequalities. *)
Theorem poly_bounds `{Funext} (P : poly (R := C)) (n : nat) (hP : deg_lt P (S n))
    (hc : pcoeff P n <> 0)
  : merely {R0 : R & ((0 < R0)
      * (forall z, R0 ≤ Cmod z
         -> (Cmod (pcoeff P n) / 2 * pow (Cmod z) n ≤ Cmod (eval P z))
            * (Cmod (eval P z) ≤ 2 * Cmod (pcoeff P n) * pow (Cmod z) n)))%type}.
Proof.
  pose proof (Cmod_pos _ hc) as hm.
  pose proof (Rdiv_pos _ 2 hm Rlt_0_2) as hm2.
  refine (Trunc_functor _ _ (poly_dominant P n hP _ hm2)).
  intros [R0 [h0 B]]. refine (R0; (h0, fun z hz => _)).
  specialize (B z hz).
  pose proof (pow_le _ n (Cmod_nonneg z)) as Nz.
  set (w := eval P z - pcoeff P n * npow z n) in *.
  assert (e1 : eval P z = pcoeff P n * npow z n + w) by (unfold w; cring_paths).
  assert (e2 : pcoeff P n * npow z n = eval P z + - w) by (unfold w; cring_paths).
  assert (M : Cmod (pcoeff P n * npow z n) = Cmod (pcoeff P n) * pow (Cmod z) n)
    by (rewrite Cmod_mult, Cmod_npow; reflexivity).
  pose proof (Cmod_triangle (pcoeff P n * npow z n) w) as T1.
  pose proof (Cmod_triangle (eval P z) (- w)) as T2.
  rewrite <- e1 in T1. rewrite <- e2, Cmod_neg in T2. rewrite M in T1, T2.
  assert (e3 : Cmod (pcoeff P n) * pow (Cmod z) n
               = Cmod (pcoeff P n) / 2 * pow (Cmod z) n + Cmod (pcoeff P n) / 2 * pow (Cmod z) n).
  { cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
  assert (e4 : 2 * Cmod (pcoeff P n) * pow (Cmod z) n
               = Cmod (pcoeff P n) * pow (Cmod z) n + Cmod (pcoeff P n) / 2 * pow (Cmod z) n
                 + Cmod (pcoeff P n) / 2 * pow (Cmod z) n).
  { cfield_paths. exact (Rlt_neq _ Rlt_0_2). }
  pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ hm2) Nz) as Q.
  split.
  - linarith.
  - rewrite e4. linarith.
Qed.

End Classical.
