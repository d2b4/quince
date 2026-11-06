(** Limits of maps [C -> C] at a point: [Cnear z0 P] holds when, merely,
    some positive [d] makes [P] true at every point other than [z0]
    within modulus [d] of it; [C_limit f z0 l] holds when every positive
    [eps] has [f] within [eps] of [l] near [z0]. Constants and the
    identity have limits, limits respect sums, opposites, products and
    reciprocals of a non-zero limit, a limit is unique, and a limit
    composes with a map continuous at it.

    Original, following Analysis/FunctionLimits. M. Beck, G. Marchesi,
    D. Pixton and L. Sabalka, A First Course in Complex Analysis, edition
    1.6 (August 2025), Proposition 2.1.6 (p. 24) and Proposition 2.1.11
    (p. 25), read in the authors' PDF; the statements are theirs, with the
    domain every point other than [z0], and the proofs are written against
    Reals/.

    Contents:
    1. Punctured neighbourhoods
    2. The modulus of a reciprocal
    3. [C_limit]; constants and the identity
    4. Sums and opposites
    5. Local bounds and products
    6. Reciprocals
    7. Uniqueness
    8. Continuity and composition; shifting the point to [0]

    Layer: Complex.
    Dependencies: Analysis Complex, ComplexModulus, ComplexSeries,
    Sequences, LimitAlgebra; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    MinMax, Archimedean; Numbers
    Linarith; Hierarchy Operations, Notations, Ring, Field; Algebra
    CRingTactic; HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import CRingTactic.
From Quince.Analysis Require Import Sequences LimitAlgebra Complex ComplexModulus ComplexSeries.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Punctured neighbourhoods *)

Definition Cnear (z0 : C) (P : C -> Type) : Type
  := merely {d : R & ((0 < d) * (forall z, z <> z0 -> Cmod (z - z0) < d -> P z))%type}.

Example Cnear_unit (z0 : C) : Cnear z0 (fun _ => Unit).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun _ _ _ => tt). Qed.

Lemma Cnear_true (z0 : C) (P : C -> Type) : (forall z, P z) -> Cnear z0 P.
Proof. intro h. apply tr. exists 1. exact (Rlt_0_1, fun z _ _ => h z). Qed.

Lemma Cnear_mono (z0 : C) (P Q : C -> Type)
  : (forall z, P z -> Q z) -> Cnear z0 P -> Cnear z0 Q.
Proof.
  intros h HP. refine (Trunc_rec _ HP). intros [d [Hd HdP]].
  apply tr. exists d. exact (Hd, fun z n Hz => h z (HdP z n Hz)).
Qed.

Lemma Cnear_and (z0 : C) (P Q : C -> Type)
  : Cnear z0 P -> Cnear z0 Q -> Cnear z0 (fun z => (P z * Q z)%type).
Proof.
  intros HP HQ. refine (Trunc_rec _ HP). intros [d [Hd HdP]].
  refine (Trunc_rec _ HQ). intros [e [He HeQ]].
  apply tr. exists (Rmin d e). refine (Rmin_pos _ _ Hd He, fun z n Hz => (_, _)).
  - exact (HdP z n (Rlt_le_trans _ _ _ Hz (Rmin_l d e))).
  - exact (HeQ z n (Rlt_le_trans _ _ _ Hz (Rmin_r d e))).
Qed.

(** The ball itself. *)
Lemma Cnear_ball (z0 : C) (d : R) (pd : 0 < d) : Cnear z0 (fun z => Cmod (z - z0) < d).
Proof. apply tr. exists d. exact (pd, fun _ _ H => H). Qed.

(** The point itself is left out. *)
Lemma Cnear_off (z0 : C) : Cnear z0 (fun z => z <> z0).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun _ n _ => n). Qed.

(** Every punctured neighbourhood has a point. *)
Lemma Cnear_point (z0 : C) (P : C -> Type) : Cnear z0 P -> merely {z : C & P z}.
Proof.
  intro HP. refine (Trunc_rec _ HP). intros [d [Hd H]].
  pose proof (Rhalf_pos d Hd) as Hd2.
  assert (e : z0 + C_of_R (d / 2) - z0 = C_of_R (d / 2)) by cring_paths.
  apply tr. exists (z0 + C_of_R (d / 2)). refine (H _ _ _).
  - intro p. rewrite p in e.
    assert (k : Re (z0 - z0) = d / 2) by exact (ap Re e).
    cbn in k. assert (k0 : Re z0 + - Re z0 = 0) by ring_paths.
    rewrite k0 in k. rewrite <- k in Hd2. exact (Rlt_irrefl 0 Hd2).
  - rewrite e, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ Hd2)).
    pose proof (Rhalf_sum d). linarith.
Qed.

(** * 2. The modulus of a reciprocal *)

Lemma Cmod_pos (z : C) (ne : z <> 0) : 0 < Cmod z.
Proof.
  destruct (Cmod_nonneg z) as [l | e]; [exact l |].
  destruct (ne (Cmod_zero_eq z e^)).
Qed.

Lemma Cmod_inv (z : C) (ne : z <> 0) : Cmod (/ z) = / Cmod z.
Proof.
  pose proof (Cmod_pos z ne) as p.
  assert (e : Cmod z * Cmod (/ z) = 1).
  { rewrite <- Cmod_mult, (decfield_mult_inv z ne). exact Cmod_1. }
  transitivity (/ Cmod z * (Cmod z * Cmod (/ z))).
  - field_lra.
  - rewrite e. ring_paths.
Qed.

(** * 3. [C_limit]; constants and the identity *)

Definition C_limit (f : C -> C) (z0 l : C) : Type
  := forall eps : R, 0 < eps -> Cnear z0 (fun z => Cmod (f z - l) < eps).

Lemma Cmod_sub_self (z : C) : Cmod (z - z) = 0.
Proof.
  assert (e : z - z = 0) by cring_paths.
  rewrite e. exact Cmod_0.
Qed.

Lemma C_limit_const (c z0 : C) : C_limit (fun _ => c) z0 c.
Proof.
  intros eps Heps. apply Cnear_true. intro z. rewrite Cmod_sub_self. exact Heps.
Qed.

Lemma C_limit_id (z0 : C) : C_limit (fun z => z) z0 z0.
Proof.
  intros eps Heps. apply tr. exists eps. exact (Heps, fun _ _ H => H).
Qed.

(** Agreement near the point is enough, since the point itself is left out. *)
Lemma C_limit_near_ext (f g : C -> C) (z0 l : C) (h : Cnear z0 (fun z => f z = g z))
  : C_limit f z0 l -> C_limit g z0 l.
Proof.
  intros Hf eps Heps.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ h (Hf eps Heps))).
  destruct H as [p H]. rewrite <- p. exact H.
Qed.

Lemma C_limit_ext_off (f g : C -> C) (z0 l : C) (h : forall z, z <> z0 -> f z = g z)
  : C_limit f z0 l -> C_limit g z0 l.
Proof.
  apply C_limit_near_ext. apply tr. exists 1. exact (Rlt_0_1, fun z n _ => h z n).
Qed.

Lemma C_limit_ext (f g : C -> C) (z0 l : C) (h : forall z, f z = g z)
  : C_limit f z0 l -> C_limit g z0 l.
Proof. apply C_limit_ext_off. exact (fun z _ => h z). Qed.

Lemma C_limit_value (f : C -> C) (z0 l m : C) : l = m -> C_limit f z0 l -> C_limit f z0 m.
Proof. intro p. destruct p. exact idmap. Qed.

(** * 4. Sums and opposites *)

Lemma C_limit_plus (f g : C -> C) (z0 l m : C)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z + g z) z0 (l + m).
Proof.
  intros Hf Hg eps Heps. pose proof (Rhalf_pos eps Heps) as H2. pose proof (Rhalf_sum eps) as S.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ (Hf _ H2) (Hg _ H2))).
  destruct H as [H1 H3].
  assert (e : f z + g z - (l + m) = (f z - l) + (g z - m)) by cring_paths.
  rewrite e. pose proof (Cmod_triangle (f z - l) (g z - m)). linarith.
Qed.

Lemma C_limit_neg (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> C_limit (fun z => - f z) z0 (- l).
Proof.
  intros Hf eps Heps. refine (Cnear_mono _ _ _ (fun z H => _) (Hf eps Heps)).
  assert (e : - f z - - l = - (f z - l)) by cring_paths.
  rewrite e, Cmod_neg. exact H.
Qed.

(** * 5. Local bounds and products *)

Lemma Cmod_triang_inv (z l : C) : Cmod z ≤ Cmod (z - l) + Cmod l.
Proof.
  assert (e : z = (z - l) + l) by cring_paths.
  refine (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (z - l) l)).
Qed.

Lemma C_limit_bounded (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> Cnear z0 (fun z => Cmod (f z) ≤ Cmod l + 1).
Proof.
  intro Hf. refine (Cnear_mono _ _ _ (fun z H => _) (Hf 1 Rlt_0_1)).
  cbn beta in H. pose proof (Cmod_triang_inv (f z) l). linarith.
Qed.

Lemma Cmod_plus_1_pos (l : C) : 0 < Cmod l + 1.
Proof. pose proof (Cmod_nonneg l). pose proof Rlt_0_1. linarith. Qed.

Lemma C_limit_mult (f g : C -> C) (z0 l m : C)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z * g z) z0 (l * m).
Proof.
  intros Hf Hg eps Heps.
  pose proof (Cmod_plus_1_pos l) as HM.
  pose proof (Cmod_plus_1_pos m) as HN.
  pose proof (Rhalf_pos eps Heps) as H2. pose proof (Rhalf_sum eps) as S.
  refine (Cnear_mono _ _ _ (fun z H => _)
            (Cnear_and _ _ _ (C_limit_bounded g z0 m Hg)
               (Cnear_and _ _ _ (Hf (eps / 2 / (Cmod m + 1)) (Rdiv_pos _ _ H2 HN))
                  (Hg (eps / 2 / (Cmod l + 1)) (Rdiv_pos _ _ H2 HM))))).
  destruct H as [Hb [H1 H3]].
  assert (e : f z * g z - l * m = g z * (f z - l) + l * (g z - m)) by cring_paths.
  rewrite e.
  pose proof (Cmod_triangle (g z * (f z - l)) (l * (g z - m))).
  rewrite !Cmod_mult in *.
  pose proof (Rmult_bound_lt _ _ _ _ HN Hb (Cmod_nonneg _) H1) as A.
  assert (Hl : Cmod l ≤ Cmod l + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_bound_lt _ _ _ _ HM Hl (Cmod_nonneg _) H3) as B.
  linarith.
Qed.

Example C_limit_Ci (z0 : C) : C_limit (fun z => Ci * z) z0 (Ci * z0).
Proof. exact (C_limit_mult _ _ _ _ _ (C_limit_const Ci z0) (C_limit_id z0)). Qed.

(** * 6. Reciprocals *)

(** Near a non-zero limit a map stays above half its modulus. *)
Lemma C_limit_away (g : C -> C) (z0 m : C) (ne : m <> 0)
  : C_limit g z0 m -> Cnear z0 (fun z => Cmod m / 2 < Cmod (g z)).
Proof.
  intro Hg. pose proof (Rhalf_pos _ (Cmod_pos m ne)) as H2.
  refine (Cnear_mono _ _ _ (fun z H => _) (Hg _ H2)).
  pose proof (Rhalf_sum (Cmod m)) as S.
  assert (e : m = - (g z - m) + g z) by cring_paths.
  pose proof (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (- (g z - m)) (g z))) as T.
  cbn beta in H. rewrite Cmod_neg in T. linarith.
Qed.

Lemma Cinv_diff (a b : C) (na : a <> 0) (nb : b <> 0) : / a - / b = - (a - b) * (/ a * / b).
Proof.
  pose proof (decfield_mult_inv a na) as ea. pose proof (decfield_mult_inv b nb) as eb.
  transitivity (/ a * (b * / b) - / b * (a * / a)).
  - rewrite ea, eb. cring_paths.
  - cring_paths.
Qed.

Lemma C_limit_inv (g : C -> C) (z0 m : C) (ne : m <> 0)
  : C_limit g z0 m -> C_limit (fun z => / g z) z0 (/ m).
Proof.
  intros Hg eps Heps.
  pose proof (Cmod_pos m ne) as Pm.
  pose proof (Rhalf_pos _ Pm) as P2.
  pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ P2 Pm) Heps) as Pd.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ (C_limit_away g z0 m ne Hg) (Hg _ Pd))).
  destruct H as [Ha Hb].
  assert (ng : g z <> 0).
  { intro p. rewrite p, Cmod_0 in Ha. exact (Rlt_asym _ _ P2 Ha). }
  rewrite (Cinv_diff _ _ ng ne), !Cmod_mult, Cmod_neg, (Cmod_inv _ ng), (Cmod_inv _ ne).
  pose proof (Cmod_pos _ ng) as Pg.
  assert (Pk : 0 < Cmod m / 2 * Cmod m) by exact (Rmult_lt_0_compat _ _ P2 Pm).
  assert (Pgm : 0 < Cmod (g z) * Cmod m) by exact (Rmult_lt_0_compat _ _ Pg Pm).
  assert (Hk : Cmod m / 2 * Cmod m < Cmod (g z) * Cmod m) by exact (Rmult_lt_compat_r _ _ _ Pm Ha).
  assert (e1 : Cmod (g z - m) * (/ Cmod (g z) * / Cmod m) = Cmod (g z - m) / (Cmod (g z) * Cmod m)).
  { field_lra. }
  rewrite e1.
  refine (Rle_lt_trans _ (Cmod (g z - m) / (Cmod m / 2 * Cmod m)) _ _ _).
  - apply Rmult_le_compat_l; [exact (Cmod_nonneg _) |].
    apply Rlt_le_incl. apply Rinv_lt_contravar; [exact Pk | exact Hk].
  - assert (e2 : forall k : R, 0 < k -> k * eps / k = eps) by (intros k pk; field_lra).
    exact (Rlt_rewrite_r (e2 _ Pk) (Rmult_lt_compat_r _ _ _ (Rinv_pos _ Pk) Hb)).
Qed.

(** * 7. Uniqueness *)

Lemma C_limit_unique (f : C -> C) (z0 l m : C)
  : C_limit f z0 l -> C_limit f z0 m -> l = m.
Proof.
  intros Hl Hm.
  destruct (C_decpaths l m) as [p | n]; [exact p |].
  assert (nz : l - m <> 0).
  { intro e. apply n. transitivity (l - m + m); [cring_paths | rewrite e; cring_paths]. }
  pose proof (Cmod_pos _ nz) as P. pose proof (Rhalf_pos _ P) as P2.
  refine (Trunc_rec _ (Cnear_point _ _ (Cnear_and _ _ _ (Hl _ P2) (Hm _ P2)))).
  intros [z [H1 H2]].
  assert (e : l - m = - (f z - l) + (f z - m)) by cring_paths.
  pose proof (Rle_rewrite_l (ap Cmod e^) (Cmod_triangle (- (f z - l)) (f z - m))) as T.
  rewrite Cmod_neg in T. pose proof (Rhalf_sum (Cmod (l - m))) as S.
  assert (k : Cmod (l - m) < Cmod (l - m)) by linarith.
  destruct (Rlt_irrefl _ k).
Qed.

(** * 8. Continuity and composition; shifting the point to [0] *)

Definition C_continuous_at (f : C -> C) (z0 : C) : Type := C_limit f z0 (f z0).

Example C_continuous_at_id (z0 : C) : C_continuous_at (fun z => z) z0 := C_limit_id z0.

(** A map's value at [w0] is its limit there, so [f z] may equal [w0]. *)
Lemma C_limit_comp (f g : C -> C) (z0 w0 : C)
  : C_limit f z0 w0 -> C_continuous_at g w0 -> C_limit (fun z => g (f z)) z0 (g w0).
Proof.
  intros Hf Hg eps Heps. refine (Trunc_rec _ (Hg eps Heps)). intros [d [Hd H]].
  refine (Cnear_mono _ _ _ (fun z Hz => _) (Hf d Hd)).
  destruct (C_decpaths (f z) w0) as [p | n].
  - rewrite p, Cmod_sub_self. exact Heps.
  - exact (H (f z) n Hz).
Qed.

Lemma C_limit_shift (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> C_limit (fun h => f (z0 + h)) 0 l.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun h n Hh => H _ _ _).
  - intro p. apply n. transitivity (z0 + h - z0); [cring_paths |].
    rewrite p. cring_paths.
  - assert (e : z0 + h - z0 = h - 0) by cring_paths.
    rewrite e. exact Hh.
Qed.

Lemma C_limit_unshift (f : C -> C) (z0 l : C)
  : C_limit (fun h => f (z0 + h)) 0 l -> C_limit f z0 l.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun z n Hz => _).
  assert (e : z0 + (z - z0) = z) by cring_paths.
  refine (transport (fun w => Cmod (f w - l) < eps) e (H (z - z0) _ _)).
  - intro p. apply n. transitivity (z - z0 + z0); [cring_paths | rewrite p; cring_paths].
  - assert (e0 : z - z0 - 0 = z - z0) by cring_paths.
    rewrite e0. exact Hz.
Qed.
