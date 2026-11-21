(** Limits of maps [C -> C] at a point: [Cnear z0 P] holds when, merely,
    some positive [d] makes [P] true at every point other than [z0]
    within modulus [d] of it; [C_limit f z0 l] holds when every positive
    [eps] has [f] within [eps] of [l] near [z0]. Constants and the
    identity have limits, limits respect sums and opposites, a limit is
    unique, and a limit composes with a map continuous at it. Products and
    reciprocals are in Complex/CLimitAlgebra.

    Original, following Analysis/FunctionLimits. M. Beck, G. Marchesi,
    D. Pixton and L. Sabalka, A First Course in Complex Analysis, edition
    1.6 (August 2025), Proposition 2.1.6 (p. 24) and Proposition 2.1.11
    (p. 25), read on the rendered pages, with the domain every point other
    than [z0]. Proposition 2.1.11 is as the book states it; of Proposition
    2.1.6, here are (a) for [c = 1] and the opposite [- f], its case
    [f = 0], [c = -1]; (b) and the reciprocal case of (c) are in
    Complex/CLimitAlgebra, and (a) for other [c] and (c) for quotients are
    not stated. The proofs are written against Reals/.

    Contents:
    1. Punctured neighbourhoods
    2. [C_limit]; constants and the identity
    3. Sums and opposites
    4. Uniqueness
    5. Continuity and composition; shifting the point to [0]

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Complex ComplexModulus.
Local Open Scope hierarchy_scope.

(** * 1. Punctured neighbourhoods *)

Definition Cnear `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) (P : C -> Type) : Type
  := merely {d : R & ((0 < d) * (forall z, z <> z0 -> Cmod (z - z0) < d -> P z))%type}.

Example Cnear_unit `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) : Cnear z0 (fun _ => Unit).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun _ _ _ => tt). Qed.

Lemma Cnear_true `{lem : ExcludedMiddle} `{ua : Univalence}
  (z0 : C) (P : C -> Type) : (forall z, P z) -> Cnear z0 P.
Proof. intro h. apply tr. exists 1. exact (Rlt_0_1, fun z _ _ => h z). Qed.

Lemma Cnear_mono `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) (P Q : C -> Type)
  : (forall z, P z -> Q z) -> Cnear z0 P -> Cnear z0 Q.
Proof.
  intros h HP. refine (Trunc_rec _ HP). intros [d [Hd HdP]].
  apply tr. exists d. exact (Hd, fun z n Hz => h z (HdP z n Hz)).
Qed.

Lemma Cnear_and `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) (P Q : C -> Type)
  : Cnear z0 P -> Cnear z0 Q -> Cnear z0 (fun z => (P z * Q z)%type).
Proof.
  intros HP HQ. refine (Trunc_rec _ HP). intros [d [Hd HdP]].
  refine (Trunc_rec _ HQ). intros [e [He HeQ]].
  apply tr. exists (Rmin d e). refine (Rmin_pos _ _ Hd He, fun z n Hz => (_, _)).
  - exact (HdP z n (Rlt_le_trans _ _ _ Hz (Rmin_l d e))).
  - exact (HeQ z n (Rlt_le_trans _ _ _ Hz (Rmin_r d e))).
Qed.

(** The ball itself. *)
Lemma Cnear_ball `{lem : ExcludedMiddle} `{ua : Univalence}
  (z0 : C) (d : R) (pd : 0 < d) : Cnear z0 (fun z => Cmod (z - z0) < d).
Proof. apply tr. exists d. exact (pd, fun _ _ H => H). Qed.

(** The point itself is left out. *)
Lemma Cnear_off `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) : Cnear z0 (fun z => z <> z0).
Proof. apply tr. exists 1. exact (Rlt_0_1, fun _ n _ => n). Qed.

(** Every punctured neighbourhood has a point. *)
Lemma Cnear_point `{lem : ExcludedMiddle} `{ua : Univalence}
  (z0 : C) (P : C -> Type) : Cnear z0 P -> merely {z : C & P z}.
Proof.
  intro HP. refine (Trunc_rec _ HP). intros [d [Hd H]].
  pose proof (Rhalf_pos d Hd) as Hd2.
  assert (e : z0 + C_of_R (d / 2) - z0 = C_of_R (d / 2)) by cring_paths.
  apply tr. exists (z0 + C_of_R (d / 2)). refine (H _ _ _).
  - intro p. rewrite p in e.
    assert (k : Re (z0 - z0) = d / 2) by exact (ap Re e).
    cbn in k. assert (k0 : Re z0 + - Re z0 = 0) by cring_paths.
    rewrite k0 in k. rewrite <- k in Hd2. exact (Rlt_irrefl 0 Hd2).
  - rewrite e, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ Hd2)).
    pose proof (Rhalf_sum d). linarith.
Qed.

(** * 2. [C_limit]; constants and the identity *)

Definition C_limit `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l : C) : Type
  := forall eps : R, 0 < eps -> Cnear z0 (fun z => Cmod (f z - l) < eps).

Lemma C_limit_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c z0 : C) : C_limit (fun _ => c) z0 c.
Proof.
  intros eps Heps. apply Cnear_true. intro z. rewrite Cmod_sub_self. exact Heps.
Qed.

Lemma C_limit_id `{lem : ExcludedMiddle} `{ua : Univalence} (z0 : C) : C_limit (fun z => z) z0 z0.
Proof.
  intros eps Heps. apply tr. exists eps. exact (Heps, fun _ _ H => H).
Qed.

(** Agreement near the point is enough, since the point itself is left out. *)
Lemma C_limit_near_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : C -> C) (z0 l : C) (h : Cnear z0 (fun z => f z = g z))
  : C_limit f z0 l -> C_limit g z0 l.
Proof.
  intros Hf eps Heps.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ h (Hf eps Heps))).
  destruct H as [p H]. rewrite <- p. exact H.
Qed.

Lemma C_limit_ext_off `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : C -> C) (z0 l : C) (h : forall z, z <> z0 -> f z = g z)
  : C_limit f z0 l -> C_limit g z0 l.
Proof.
  apply C_limit_near_ext. apply tr. exists 1. exact (Rlt_0_1, fun z n _ => h z n).
Qed.

Lemma C_limit_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : C -> C) (z0 l : C) (h : forall z, f z = g z)
  : C_limit f z0 l -> C_limit g z0 l.
Proof. apply C_limit_ext_off. exact (fun z _ => h z). Qed.

Lemma C_limit_value `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (z0 l m : C) : l = m -> C_limit f z0 l -> C_limit f z0 m.
Proof. intro p. destruct p. exact idmap. Qed.

(** * 3. Sums and opposites *)

Lemma C_limit_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z0 l m : C)
  : C_limit f z0 l -> C_limit g z0 m -> C_limit (fun z => f z + g z) z0 (l + m).
Proof.
  intros Hf Hg eps Heps. pose proof (Rhalf_pos eps Heps) as H2. pose proof (Rhalf_sum eps) as S.
  refine (Cnear_mono _ _ _ (fun z H => _) (Cnear_and _ _ _ (Hf _ H2) (Hg _ H2))).
  destruct H as [H1 H3].
  assert (e : f z + g z - (l + m) = (f z - l) + (g z - m)) by cring_paths.
  rewrite e. pose proof (Cmod_triangle (f z - l) (g z - m)). linarith.
Qed.

Lemma C_limit_neg `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> C_limit (fun z => - f z) z0 (- l).
Proof.
  intros Hf eps Heps. refine (Cnear_mono _ _ _ (fun z H => _) (Hf eps Heps)).
  assert (e : - f z - - l = - (f z - l)) by cring_paths.
  rewrite e, Cmod_neg. exact H.
Qed.

(** * 4. Uniqueness *)

Lemma C_limit_unique `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l m : C)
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

(** * 5. Continuity and composition; shifting the point to [0] *)

Definition C_continuous_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (z0 : C) : Type := C_limit f z0 (f z0).

Example C_continuous_at_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (z0 : C) : C_continuous_at (fun z => z) z0 := C_limit_id z0.

(** A map's value at [w0] is its limit there, so [f z] may equal [w0]. *)
Lemma C_limit_comp `{lem : ExcludedMiddle} `{ua : Univalence} (f g : C -> C) (z0 w0 : C)
  : C_limit f z0 w0 -> C_continuous_at g w0 -> C_limit (fun z => g (f z)) z0 (g w0).
Proof.
  intros Hf Hg eps Heps. refine (Trunc_rec _ (Hg eps Heps)). intros [d [Hd H]].
  refine (Cnear_mono _ _ _ (fun z Hz => _) (Hf d Hd)).
  destruct (C_decpaths (f z) w0) as [p | n].
  - rewrite p, Cmod_sub_self. exact Heps.
  - exact (H (f z) n Hz).
Qed.

Lemma C_limit_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l : C)
  : C_limit f z0 l -> C_limit (fun h => f (z0 + h)) 0 l.
Proof.
  intros Hf eps Heps. refine (Trunc_rec _ (Hf eps Heps)). intros [d [Hd H]].
  apply tr. exists d. refine (Hd, fun h n Hh => H _ _ _).
  - intro p. apply n. transitivity (z0 + h - z0); [cring_paths |].
    rewrite p. cring_paths.
  - assert (e : z0 + h - z0 = h - 0) by cring_paths.
    rewrite e. exact Hh.
Qed.

Lemma C_limit_unshift `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (z0 l : C)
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
