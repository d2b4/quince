(** A power series in [1 / (z - p)] bounded at every radius is a principal part
    at [p] ([principal_series]): holomorphic off [p], with integral [2πi b₀]
    around a circle with [p] inside and [0] around a circle with [p] outside.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Definition 9.2.1 (p. 144), read
    in the authors' PDF on the rendered page, for the coefficient [c₋₁], which is
    [b₀] here. The integrals are not taken term by term. Past the first term the
    series has a primitive, the series [Σ bₖ₊₁ uᵏ⁺¹ / (k + 1)] in [u = 1 / (z - p)],
    so its integral around a closed path is [0].

    Contents:
    1. Series bounded at every radius
    2. The inverse as an inner map
    3. The principal part

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field DecField Power
  CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Radius Pi Complex ComplexModulus
  ComplexCauchy ComplexSeries ComplexPowerSeries.
From Quince.Topology Require Import ClosedLimit.
From Quince.Complex Require Import CDerivative CDerivativeRational CPathIntegral CWinding
  CPathPrimitive CCircle CSeriesAlgebra CPowerDerivative CPsIdentity CLaurent
  CPrincipalPart.
Local Open Scope hierarchy_scope.

(** * 1. Series bounded at every radius *)

(** The coefficients of a power series with no finite radius. *)
Definition ps_entire `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) : Type
  := forall r, 0 < r -> ps_bounded (fun k => Cmod (a k)) r.

Example ps_entire_zero `{lem : ExcludedMiddle} `{ua : Univalence} : ps_entire (fun _ => 0).
Proof.
  intros r _. apply tr. exists 0. intro n.
  rewrite Cmod_0, Rabs_pos_eq by exact (Rle_refl _).
  assert (e : 0 * pow r n = 0) by cring_paths. rewrite e. exact (Rle_refl _).
Qed.

Lemma ps_bounded_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> R) (r s : R) (h0 : 0 ≤ s) (hs : s ≤ r)
  (h : ps_bounded a r) : ps_bounded a s.
Proof.
  refine (Trunc_functor (-1) _ h). intros [M hM]. exists M. intro n.
  refine (Rle_trans _ _ _ _ (hM n)).
  exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (pow_incr _ _ n h0 hs)).
Qed.

Lemma ps_entire_shift `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (ha : ps_entire a) : ps_entire (fun k => a (S k)).
Proof.
  intros r hr. exact (C_ps_shift_bounded a r hr (ha r hr)).
Qed.

Lemma ps_entire_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (ha : ps_entire a) : ps_entire (C_ps_deriv_coef a).
Proof.
  intros r hr.
  assert (lt : r < r + 1) by (pose proof Rlt_0_1; linarith).
  exact (C_ps_deriv_bounded a (r + 1) r (ha _ (Rlt_trans _ _ _ hr lt)) hr lt).
Qed.

(** The series [Σ aₖ₊₁ uᵏ⁺¹ / (k + 1)], with the coefficients [a] after the first. *)
Definition ps_antideriv_coef `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (k : nat) : C
  := match k with
     | O => 0
     | S j => / C_of_R (INR (S j)) * a (S j)
     end.

Example ps_antideriv_coef_0 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) : ps_antideriv_coef a 0 = 0 := idpath.

Example ps_antideriv_coef_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) : ps_antideriv_coef a 1 = / C_of_R (INR 1) * a 1%nat
  := idpath.

Lemma C_of_R_INR_S_neq `{ua : Univalence} (j : nat) : C_of_R (INR (S j)) <> 0.
Proof.
  intro e. assert (e' : INR (S j) = 0) by exact (ap Re e).
  pose proof (INR_S_pos j) as q. rewrite e' in q. exact (Rlt_irrefl _ q).
Qed.

Lemma ps_antideriv_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (k : nat)
  : C_ps_deriv_coef (ps_antideriv_coef a) k = a (S k).
Proof.
  unfold C_ps_deriv_coef. cbn [ps_antideriv_coef].
  transitivity ((C_of_R (INR (S k)) * / C_of_R (INR (S k))) * a (S k)); [cring_paths |].
  rewrite (decfield_mult_inv _ (C_of_R_INR_S_neq k)). cring_paths.
Qed.

Lemma Cmod_antideriv_le `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (k : nat)
  : Cmod (ps_antideriv_coef a k) ≤ Cmod (a k).
Proof.
  destruct k as [| j]; cbn [ps_antideriv_coef].
  - rewrite Cmod_0. exact (Cmod_nonneg _).
  - rewrite Cmod_mult, (Cmod_inv _ (C_of_R_INR_S_neq j)), Cmod_C_of_R,
      (Rabs_pos_eq _ (Rlt_le_incl _ _ (INR_S_pos j))).
    pose proof (Rmult_le_compat_r _ _ _ (Cmod_nonneg (a (S j))) (Rinv_INR_S_le_1 j)) as K.
    rewrite Rmult_1_l in K. exact K.
Qed.

Lemma ps_entire_antideriv `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (ha : ps_entire a)
  : ps_entire (ps_antideriv_coef a).
Proof.
  intros r hr. refine (Trunc_functor (-1) _ (ha r hr)). intros [M hM]. exists M. intro n.
  refine (Rle_trans _ _ _ _ (hM n)).
  rewrite !(Rabs_pos_eq _ (Cmod_nonneg _)).
  exact (Rmult_le_compat_r _ _ _ (pow_le _ n (Rlt_le_incl _ _ hr)) (Cmod_antideriv_le a n)).
Qed.

Lemma C_ps_entire_sum `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (ha : ps_entire a)
  : {S : C -> C & forall w, C_infinite_sum (C_ps_term a w) (S w)}.
Proof.
  assert (lt : forall w, Cmod w < Cmod w + 1).
  { intro w. pose proof Rlt_0_1. linarith. }
  assert (pos : forall w, 0 < Cmod w + 1).
  { intro w. pose proof (Cmod_nonneg w). pose proof Rlt_0_1. linarith. }
  exact (fun w => (C_abel a _ w (ha _ (pos w)) (lt w)).1; fun w => (C_abel a _ w (ha _ (pos w)) (lt w)).2).
Qed.

Lemma C_ps_entire_derivable `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : nat -> C) (ha : ps_entire a) (S S' : C -> C)
  (hS : forall w, C_infinite_sum (C_ps_term a w) (S w))
  (hS' : forall w, C_infinite_sum (C_ps_term (C_ps_deriv_coef a) w) (S' w)) (w : C)
  : C_derivable_pt_lim S w (S' w).
Proof.
  assert (e : forall z : C, z - 0 = z) by (intro z; cring_paths).
  assert (lt : Cmod w < Cmod w + 1) by (pose proof Rlt_0_1; linarith).
  assert (pos : 0 < Cmod w + 1) by (pose proof (Cmod_nonneg w); linarith).
  refine (C_ps_derivable a _ (ha _ pos) 0 S S' (fun z _ => _) (fun z _ => _) w _).
  - rewrite e. exact (hS z).
  - rewrite e. exact (hS' z).
  - unfold Cdisc. rewrite e. exact lt.
Qed.

Lemma C_ps_first_term `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> C) (w s t : C)
  (hs : C_infinite_sum (C_ps_term a w) s)
  (ht : C_infinite_sum (C_ps_term (fun j => a (S j)) w) t)
  : s = a 0%nat + w * t.
Proof.
  refine (C_cv_unique _ _ _ (C_cv_S _ _ hs) _).
  refine (C_cv_ext _ _ _ (fun n => (Csum_ps_shift a w n)^) _).
  exact (C_cv_plus _ _ _ _ (C_cv_const _) (C_cv_scal w _ _ ht)).
Qed.

(** * 2. The inverse as an inner map *)

Lemma C_derivable_inv_comp `{lem : ExcludedMiddle} `{ua : Univalence} (E E' : C -> C)
  (hE : forall w, C_derivable_pt_lim E w (E' w)) (p z : C) (n : z <> p)
  : C_derivable_pt_lim (fun w => E (/ (w - p))) z
      (E' (/ (z - p)) * - (1 / ((z - p) * (z - p)))).
Proof.
  exact (C_derivable_pt_lim_comp _ E z _ _
           (C_derivable_pt_lim_inv _ z 1 (C_sub_neq z p n) (C_derivable_sub p z)) (hE _)).
Qed.

(** * 3. The principal part *)

Section PrincipalSeries.

  Theorem principal_series `{lem : ExcludedMiddle} `{ua : Univalence}
    (b : nat -> C) (hb : ps_entire b) (p : C)
    : {P : C -> C & (IsPrincipalPart p P (b 0%nat)
        * (forall z s, z <> p -> C_infinite_sum (C_ps_term b (/ (z - p))) s
           -> (P z = / (z - p) * s)%hierarchy))%type}.
  Proof.
    pose proof (ps_entire_shift b hb) as hb1.
    destruct (C_ps_entire_sum _ hb1) as [T hT].
    destruct (C_ps_entire_sum _ (ps_entire_deriv _ hb1)) as [T' hT'].
    destruct (C_ps_entire_sum _ (ps_entire_antideriv b hb)) as [G hG].
    assert (DT : forall w, C_derivable_pt_lim T w (T' w))
      by exact (C_ps_entire_derivable _ hb1 T T' hT hT').
    assert (hG' : forall w, C_infinite_sum (C_ps_term (C_ps_deriv_coef (ps_antideriv_coef b)) w) (T w)).
    { intro w. refine (C_infinite_sum_ext _ _ _ (fun k => _) (hT w)).
      unfold C_ps_term. rewrite ps_antideriv_deriv. reflexivity. }
    assert (DG : forall w, C_derivable_pt_lim G w (T w))
      by exact (C_ps_entire_derivable _ (ps_entire_antideriv b hb) G T hG hG').
    set (Q := fun z => / (z - p) * (/ (z - p) * T (/ (z - p)))).
    assert (Qd : forall z, z <> p -> {l : C & C_derivable_pt_lim Q z l}).
    { intros z n.
      destruct (C_derivable_inv_sub_id p z n) as [l hl].
      exact (_; C_derivable_pt_lim_mult _ _ z _ _ hl
                  (C_derivable_pt_lim_mult _ _ z _ _ hl (C_derivable_inv_comp T T' DT p z n))). }
    assert (prim : forall z, z <> p -> C_derivable_pt_lim (fun w => - G (/ (w - p))) z (Q z)).
    { intros z n.
      pose proof (C_sub_neq z p n) as nx.
      refine (transport (C_derivable_pt_lim _ z) _
                (C_derivable_pt_lim_neg _ z _ (C_derivable_inv_comp G T DG p z n))).
      unfold Q.
      rewrite (decfield_inv_mult _ _ nx nx). cring_paths. }
    assert (closed : forall c r, 0 ≤ r -> Cmod (p - c) <> r
              -> has_path_integral Q (Ccircle c r) (Ccircle' r) 0 (2 * pi) 0).
    { intros c r hr hp.
      pose proof (fun t => Ccircle_misses c p r t hr hp) as hn.
      exact (path_integral_primitive_closed _ _ _ _ 0 (2 * pi) nil
               (Ccircle_piecewise c r) (Ccircle_closed c r)
               (fun t _ _ => prim _ (hn t))
               (fun t _ _ => C_derivable_continuous _ _ _ (Qd _ (hn t)).2)). }
    assert (hQ : IsPrincipalPart p Q 0).
    { refine (Qd, fun c r hc => _, fun c r h0 hc => _).
      - assert (e : C_of_R (2 * pi) * Ci * 0 = (0 : C)) by cring_paths.
        rewrite e.
        pose proof (Cmod_nonneg (p - c)) as N.
        refine (closed c r (Rlt_le_incl _ _ (Rle_lt_trans _ _ _ N hc)) _).
        intro q. rewrite q in hc. exact (Rlt_irrefl _ hc).
      - refine (closed c r h0 _).
        intro q. rewrite q in hc. exact (Rlt_irrefl _ hc). }
    exists (fun z => Q z + b 0%nat * / npow (z - p) 1).
    split.
    - pose proof (isprincipalpart_linear p Q _ 0 _ (b 0%nat) hQ (isprincipalpart_power p 0)) as L.
      assert (e : 0 + b 0%nat * neg_power_coef 0 = b 0%nat) by (cbn [neg_power_coef]; cring_paths).
      rewrite e in L. exact L.
    - intros z s n hs. cbn beta.
      rewrite (C_ps_first_term b _ s _ hs (hT _)).
      assert (e1 : npow (z - p) 1 = z - p) by (cbn [npow]; cring_paths).
      rewrite e1. unfold Q. cring_paths.
  Qed.

End PrincipalSeries.
