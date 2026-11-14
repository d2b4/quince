(** A holomorphic function on a disc that does not vanish identically has an order at
    each point of the disc ([zero_order]), and so its zeros are isolated
    ([zero_isolated]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), the factorization in the proof of
    Theorem 9.3.2 (p. 148), read in the authors' PDF on the rendered page; Beck leaves
    the finiteness of the zeros to the reader. Here factors [z - a] are divided out
    one at a time by slopes. If that never stops, every coefficient of the expansion
    at [a] is the integral of a holomorphic function around a circle, so is [0], and
    the identity theorem finishes.

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field DecField Power.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences Pi Complex ComplexModulus ComplexSeries
  ComplexPowerSeries.
From Quince.Complex Require Import CLimit CLimitAlgebra CDerivative CIntegral CPathIntegral CCircle CWinding
  CIntegralFormula CAnalytic CAnalyticDeriv CSeriesAlgebra CLaurent CPsIdentity CIdentityDisc
  CPrincipalPart CResidue
  CArgument.
Local Open Scope hierarchy_scope.

(** A ball about a point of a disc that reaches no further than the disc's edge. *)
Lemma Cdisc_ball (c a z : C) (R0 : R) (h : Cmod (z - a) < R0 - Cmod (a - c)) : Cdisc c R0 z.
Proof.
  unfold Cdisc.
  assert (e : z - c = (z - a) + (a - c)) by cring_paths.
  rewrite e. pose proof (Cmod_triangle (z - a) (a - c)) as T. linarith.
Qed.

Section ZeroOrder.

  Context `{ExcludedMiddle}.

  (** The slope from any point of a disc is holomorphic on the disc. *)
  Lemma C_slope_disc_at (g g' : C -> C) (c a : C) (R0 : R) (ha : Cdisc c R0 a)
    (hg : holomorphic_on (Cdisc c R0) g g')
    : {h' : C -> C & holomorphic_on (Cdisc c R0) (C_slope g a (g' a)) h'}.
  Proof.
    assert (pd : 0 < R0 - Cmod (a - c)) by (unfold Cdisc in ha; linarith).
    destruct (C_slope_derivable_at g g' a _ pd (fun z hz => hg z (Cdisc_ball c a z R0 hz)))
      as [l hl].
    refine (C_disc_values c R0 (fun z m => C_derivable_pt_lim (C_slope g a (g' a)) z m)
              (fun z hz => _)).
    destruct (C_decpaths z a) as [q | n].
    - exists l. rewrite q. exact hl.
    - exact (_; C_slope_derivable g a _ z _ n (hg z hz)).
  Qed.

  (** Divide once more by [z - a] at a zero of the cofactor. *)
  Lemma zero_factor_step (f g g' : C -> C) (c a : C) (R0 : R) (ha : Cdisc c R0 a) (k : nat)
    (hg : holomorphic_on (Cdisc c R0) g g')
    (e : forall z, f z = npow (z - a) k * g z) (hz : g a = 0)
    : {g1 : C -> C & {g1' : C -> C & (holomorphic_on (Cdisc c R0) g1 g1'
         * forall z, f z = (npow (z - a) (S k) * g1 z)%hierarchy)%type}}.
  Proof.
    destruct (C_slope_disc_at g g' c a R0 ha hg) as [h' hh].
    refine (_; (h'; (hh, fun z => _))).
    pose proof (C_slope_mult g a (g' a) z) as M.
    rewrite hz in M.
    assert (e1 : g z = C_slope g a (g' a) z * (z - a))
      by (refine (_ @ M); cring_paths).
    rewrite (e z), e1. change (npow (z - a) (S k)) with ((z - a) * npow (z - a) k).
    cring_paths.
  Qed.

  (** If the division never stops, the function vanishes on the disc. *)
  Lemma vanish_of_no_order (f f' : C -> C) (c a : C) (R0 : R)
    (hf : holomorphic_on (Cdisc c R0) f f') (ha : Cdisc c R0 a)
    (hno : forall (k : nat) (g g' : C -> C), holomorphic_on (Cdisc c R0) g g'
           -> (forall z, f z = npow (z - a) k * g z) -> g a = 0)
    (z : C) (hz : Cdisc c R0 z)
    : f z = 0.
  Proof.
    assert (F : forall k, {g : C -> C & {g' : C -> C & (holomorphic_on (Cdisc c R0) g g'
                  * forall z, f z = (npow (z - a) k * g z)%hierarchy)%type}}).
    { intro k. induction k as [|k [g [g' [hg eg]]]].
      - refine (f; (f'; (hf, fun w => _))). cbn. cring_paths.
      - exact (zero_factor_step f g g' c a R0 ha k hg eg (hno k g g' hg eg)). }
    assert (pd : 0 < R0 - Cmod (a - c)) by (unfold Cdisc in ha; linarith).
    pose proof (Rhalf_pos _ pd) as ps. pose proof (Rhalf_sum (R0 - Cmod (a - c))) as ss.
    set (s := (R0 - Cmod (a - c)) / 2) in *.
    assert (sr : s < R0 - Cmod (a - c)) by linarith.
    pose proof (Rlt_le_incl _ _ ps) as s0.
    assert (hb : holomorphic_on (Cdisc a (R0 - Cmod (a - c))) f f')
      by exact (fun w hw => hf w (Cdisc_ball c a w R0 hw)).
    assert (hc : forall k, has_path_integral (fun w => f w * / npow (w - a) (S k))
                   (Ccircle a s) (Ccircle' s) 0 (2 * pi) (C_of_R (2 * pi) * Ci * 0)).
    { intro k. destruct (F (S k)) as [g [g' [hg eg]]].
      assert (e0 : C_of_R (2 * pi) * Ci * 0 = (0 : C)) by cring_paths.
      rewrite e0.
      refine (Ccircle_integral_ext _ _ a s 0 (fun t => _)
                (Ccircle_integral_disc g a _ s s0 sr
                   (fun w hw => (_; hg w (Cdisc_ball c a w R0 hw))))).
      pose proof (Cnpow_neq_0 _ (C_sub_neq _ _ (Ccircle_center_neq a s t ps)) (S k)) as n.
      rewrite (eg (Ccircle a s t)).
      transitivity ((npow (Ccircle a s t - a) (S k) * / npow (Ccircle a s t - a) (S k))
                    * g (Ccircle a s t)).
      - rewrite (decfield_mult_inv _ n). cring_paths.
      - cring_paths. }
    assert (Z : forall w, Cmod (w - a) < s -> f w = 0).
    { intros w hw.
      refine (C_infinite_sum_unique _ _ _
                (holomorphic_analytic f f' a _ s ps sr hb (fun _ => 0) hc w hw) _).
      refine (C_infinite_sum_ext _ _ _ (fun k => _) C_infinite_sum_zero).
      unfold C_ps_term. cring_paths. }
    destruct (C_radial_seq a s ps) as [u [u0 [u1 hu]]].
    refine (identity_disc f f' c R0 hf a ha _ hu (fun n => C_radial_neq a _ (u0 n))
              (fun n => Z _ _) z hz).
    assert (e : a + C_of_R (u n) - a = C_of_R (u n)) by cring_paths.
    rewrite e, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ (u0 n))). exact (u1 n).
  Qed.

  (** A function that does not vanish identically has an order at each point. *)
  Theorem zero_order (f f' : C -> C) (c a w : C) (R0 : R)
    (hf : holomorphic_on (Cdisc c R0) f f') (ha : Cdisc c R0 a) (hw : Cdisc c R0 w)
    (nw : f w <> 0)
    : merely {k : nat & {g : C -> C & {g' : C -> C & (holomorphic_on (Cdisc c R0) g g'
         * (forall z, f z = (npow (z - a) k * g z)%hierarchy) * (g a <> 0))%type}}}.
  Proof.
    destruct (LEM (merely {k : nat & {g : C -> C & {g' : C -> C &
                (holomorphic_on (Cdisc c R0) g g'
                 * (forall z, f z = (npow (z - a) k * g z)%hierarchy) * (g a <> 0))%type}}}) _)
      as [yes | no].
    - exact yes.
    - refine (Empty_rec (nw (vanish_of_no_order f f' c a R0 hf ha _ w hw))).
      intros k g g' hg eg.
      destruct (C_decpaths (g a) 0) as [p | n].
      + exact p.
      + destruct (no (tr (k; (g; (g'; (hg, eg, n)))))).
  Qed.

  (** Beck, the zeros of a holomorphic function are isolated. *)
  Theorem zero_isolated (f f' : C -> C) (c a w : C) (R0 : R)
    (hf : holomorphic_on (Cdisc c R0) f f') (ha : Cdisc c R0 a) (hw : Cdisc c R0 w)
    (nw : f w <> 0)
    : merely {rho : R & ((0 < rho) * forall z, Cmod (z - a) < rho -> f z = 0 -> z = a)%type}.
  Proof.
    pose proof (zero_order f f' c a w R0 hf ha hw nw) as O.
    strip_truncations. destruct O as [k [g [g' [[hg eg] na]]]].
    pose proof (C_limit_away g a (g a) na (C_derivable_continuous _ _ _ (hg a ha))) as A.
    strip_truncations. destruct A as [d [pd A]].
    refine (tr (d; (pd, fun z hz e => _))).
    destruct (C_decpaths z a) as [q | n].
    - exact q.
    - assert (ng : g z <> 0).
      { intro e0. pose proof (A z n hz) as Q. rewrite e0, Cmod_0 in Q.
        pose proof (Rhalf_pos _ (Cmod_pos _ na)) as P. exact (Rlt_irrefl _ (Rlt_trans _ _ _ Q P)). }
      pose proof (decfield_mult_nonzero _ _ (Cnpow_neq_0 _ (C_sub_neq _ _ n) k) ng) as M.
      destruct (M ((eg z)^ @ e)).
  Qed.

End ZeroOrder.
