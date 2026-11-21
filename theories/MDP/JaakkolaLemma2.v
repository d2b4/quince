(** Jaakkola, Jordan and Singh's lemma 2: for an update [G] that commutes
    with nonnegative scaling, the iterates [xₜ₊₁ = G xₜ] tend to 0 when
    the clipped iterates [x̂₀ = clip x₀], [x̂ₜ₊₁ = clip (G x̂ₜ)] do.
    Clipping only rescales by a positive factor ([MDP/JaakkolaClip]), so
    [x̂ₜ = cₜ xₜ] with [cₜ > 0]; once [‖x̂ₜ₊₁‖ < C] the clip does nothing
    and [cₜ₊₁ = cₜ], so [‖xₜ‖ = ‖x̂ₜ‖/c_N] from some [N] on.

    Re-proved from FormalML (QLearn/jaakkola_vector, [lemma2_0],
    [lemma2_n00], [lemma2_n000], [lemma2_n0] and [lemma2], lines 31-67,
    167-282, 399-425, 453-563 and 672-696 read; the [_w] copies and
    [lemma2_almostG] off the path; the module names no author; IBM's
    FormalML project).
    Changes: the factors [cₜ] a definition by recursion rather than an
    existential proved by induction; since the clipping factor is
    positive for every vector, the multiple holds without the source's
    hypothesis that no iterate is 0, so the case on whether some
    iterate is 0, which needed classical logic, is gone; homogeneity is
    assumed of [G] at every vector rather than along the two runs.
    Lemma 2 of Jaakkola, Jordan and Singh, "On the convergence of
    stochastic iterative dynamic programming algorithms", Neural
    Computation 6(6), 1994, p. 1198, states this in words; its
    "kept bounded by scaling" is [clip] to radius [C] here.

    Contents:
    1. The clipped run as a multiple of the run
    2. Lemma 2, pointwise
    3. Lemma 2, almost everywhere

    Layer: MDP.

    Provenance: FormalML-MDP; module QLearn/jaakkola_vector (`lemma2_0`,
    `lemma2_n00`, `lemma2_n000`, `lemma2_n0`, `lemma2`, lines 31-67, 167-282,
    399-425, 453-563 and 672-696 read; the `_w` copies and `lemma2_almostG`
    off the path); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 7583
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core
  Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal Measure AlmostEverywhere.
From Quince.MDP Require Import TsitsiklisNorm JaakkolaClip.

Local Open Scope hierarchy_scope.

(** * 1. The clipped run as a multiple of the run *)

Section Lemma2.

  (** The factor relating the clipped run to the run. *)
  Fixpoint clip_run_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (G : nat -> (Fin n -> R) -> Fin n -> R) (x xc : nat -> Fin n -> R)
      (t : nat) : R
    := match t with
       | 0%nat => clip_factor n C (x 0%nat)
       | S t => clip_factor n C (G t (xc t)) * (clip_run_factor n C G x xc) t
       end.

  Lemma clip_run_factor_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (G : nat -> (Fin n -> R) -> Fin n -> R) (x xc : nat -> Fin n -> R)
      (t : nat) : 0 < (clip_run_factor n C G x xc) t.
  Proof.
    induction t as [| t IH]; [exact (clip_factor_pos n C _) |].
    exact (Rmult_lt_0_compat _ _ (clip_factor_pos n C _) IH).
  Qed.

  Lemma clip_run_multiple `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (G : nat -> (Fin n -> R) -> Fin n -> R)
      (hG : forall t (b : R) (v : Fin n -> R), 0 ≤ b -> forall i, G t (fun j => b * v j) i = b * G t v i)
      (x xc : nat -> Fin n -> R) (hx : forall t i, x (S t) i = G t (x t) i)
      (hxc0 : forall i, xc 0%nat i = clip n C (x 0%nat) i)
      (hxc : forall t i, xc (S t) i = clip n C (G t (xc t)) i)
      (t : nat) (i : Fin n) : xc t i = (clip_run_factor n C G x xc) t * x t i.
  Proof.
    revert i. induction t as [| t IH]; intros i; [exact (hxc0 i) |].
    rewrite hxc. unfold clip. simpl.
    rewrite (path_forall _ _ IH : xc t = fun j => (clip_run_factor n C G x xc) t * x t j).
    rewrite (hG t _ (x t) (Rlt_le_incl _ _ (clip_run_factor_pos n C G x xc t)) i), <- hx. cring_paths.
  Qed.

  Lemma clip_run_norm `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (G : nat -> (Fin n -> R) -> Fin n -> R)
      (hG : forall t (b : R) (v : Fin n -> R), 0 ≤ b -> forall i, G t (fun j => b * v j) i = b * G t v i)
      (x xc : nat -> Fin n -> R) (hx : forall t i, x (S t) i = G t (x t) i)
      (hxc0 : forall i, xc 0%nat i = clip n C (x 0%nat) i)
      (hxc : forall t i, xc (S t) i = clip n C (G t (xc t)) i)
      (t : nat) : vmax_abs n (xc t) = (clip_run_factor n C G x xc) t * vmax_abs n (x t).
  Proof.
    rewrite (path_forall _ _ (clip_run_multiple n C G hG x xc hx hxc0 hxc t) : xc t = fun j => (clip_run_factor n C G x xc) t * x t j).
    rewrite vmax_abs_scale. exact (ap (fun a => a * _) (Rabs_pos_eq _ (Rlt_le_incl _ _ (clip_run_factor_pos n C G x xc t)))).
  Qed.

  (** Below the radius the clip does nothing, so the factor stays. *)
  Lemma clip_run_factor_fix `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (hC : 0 < C) (G : nat -> (Fin n -> R) -> Fin n -> R)
      (x xc : nat -> Fin n -> R) (hxc : forall t i, xc (S t) i = clip n C (G t (xc t)) i)
      (t : nat) (h : vmax_abs n (xc (S t)) < C)
    : clip_run_factor n C G x xc (S t) = (clip_run_factor n C G x xc) t.
  Proof.
    simpl. destruct (Rle_lt_dec (vmax_abs n (G t (xc t))) C) as [hl | hl].
    - rewrite (clip_factor_of_le n C hC _ hl). exact (Rmult_1_l _).
    - assert (e : xc (S t) = clip n C (G t (xc t))) by exact (path_forall _ _ (hxc t)).
      rewrite e, (vmax_abs_clip_of_gt n C hC _ hl) in h. destruct (Rlt_irrefl _ h).
  Qed.

  (** * 2. Lemma 2, pointwise *)

  Theorem jaakkola_lemma2_pt `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (C : R) (hC : 0 < C) (G : nat -> (Fin n -> R) -> Fin n -> R)
      (hG : forall t (b : R) (v : Fin n -> R), 0 ≤ b -> forall i, G t (fun j => b * v j) i = b * G t v i)
      (x xc : nat -> Fin n -> R) (hx : forall t i, x (S t) i = G t (x t) i)
      (hxc0 : forall i, xc 0%nat i = clip n C (x 0%nat) i)
      (hxc : forall t i, xc (S t) i = clip n C (G t (xc t)) i)
      (h : Un_cv (fun t => vmax_abs n (xc t)) 0) : Un_cv (fun t => vmax_abs n (x t)) 0.
  Proof.
    refine (Trunc_rec _ (h C hC)). intros [N hN].
    assert (hfix : forall k, (clip_run_factor n C G x xc) (k + N)%nat = (clip_run_factor n C G x xc) N).
    { induction k as [| k IH]; [reflexivity |].
      refine (clip_run_factor_fix n C hC G x xc hxc (k + N)%nat _ @ IH).
      pose proof (hN (S (k + N)) (leq_succ_r (leq_add_l _ _))) as d. unfold Rdist in d.
      pose proof (Rle_abs (vmax_abs n (xc (S (k + N))) - 0)). linarith. }
    apply (Un_cv_unshift _ _ N).
    refine (Un_cv_ext (fun k => / (clip_run_factor n C G x xc) N * vmax_abs n (xc (k + N)%nat)) _ _ _ _).
    - intros k. rewrite (clip_run_norm n C G hG x xc hx hxc0 hxc), hfix. cfield_paths. exact (Rlt_neq _ (clip_run_factor_pos n C G x xc N)).
    - refine (transport (Un_cv _) _ (CV_mult _ _ _ _ (Un_cv_const _) (Un_cv_shift _ _ N h))). cring_paths.
  Qed.
End Lemma2.

(** With [G] the identity, the clipped run is constant at the clipped
    start, and the factor stays at the first one. *)
Example clip_run_factor_const `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat)
  : let v : Fin 2 -> R := fun i => match i with inl _ => 1 | inr _ => - (1 + 1) end in
    clip_run_factor 2 1 (fun _ u => u) (fun _ => v) (fun _ => clip 2 1 v) t = / (1 + 1).
Proof.
  intros v. induction t as [| t IH]; simpl; [exact clip_factor_two |].
  rewrite IH, (clip_factor_of_le 2 1 Rlt_0_1 _ (clip_le 2 1 Rlt_0_1 _)). exact (Rmult_1_l _).
Qed.

(** * 3. Lemma 2, almost everywhere *)

Section AlmostEverywhere.

  Theorem jaakkola_lemma2 `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) (n : nat) (C : R) (hC : 0 < C)
      (G : nat -> X -> (Fin n -> R) -> Fin n -> R)
      (hG : forall t z (b : R) (v : Fin n -> R), 0 ≤ b -> forall i, G t z (fun j => b * v j) i = b * G t z v i)
      (x xc : nat -> Fin n -> X -> R) (hx : forall t i z, x (S t) i z = G t z (fun j => x t j z) i)
      (hxc0 : forall i z, xc 0%nat i z = clip n C (fun j => x 0%nat j z) i)
      (hxc : forall t i z, xc (S t) i z = clip n C (G t z (fun j => xc t j z)) i)
    : ae mu (fun z => Un_cv (fun t => vmax_abs n (fun i => xc t i z)) 0)
      -> ae mu (fun z => Un_cv (fun t => vmax_abs n (fun i => x t i z)) 0).
  Proof.
    apply ae_mono. intros z.
    exact (jaakkola_lemma2_pt n C hC (fun t => G t z) (fun t b v hb => hG t z b v hb)
             (fun t i => x t i z) (fun t i => xc t i z) (fun t i => hx t i z) (fun i => hxc0 i z)
             (fun t i => hxc t i z)).
  Qed.
End AlmostEverywhere.
