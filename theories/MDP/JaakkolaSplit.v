(** The iterates of the theorem of Jaakkola, Jordan and Singh split into
    a drift run and a noise run. For
    [x_{t+1}(i) = (1 - αₜ(i)) xₜ(i) + βₜ(i) (Fₜ(i) + wₜ(i))] the drift run
    [δ₀ = x₀], [δₜ₊₁ = (1 - αₜ) δₜ + βₜ Fₜ] and the noise run [r₀ = 0],
    [rₜ₊₁ = (1 - αₜ) rₜ + wₜ βₜ] add up to [x]. Where [|Fₜ(i)| ≤ γ ‖xₜ‖]
    and [‖rₜ‖ ≤ e], the drift run satisfies
    [|δₜ₊₁(i)| ≤ (1 - αₜ(i)) |δₜ(i)| + γ βₜ(i) (‖δₜ‖ + e)].

    Re-proved from FormalML (QLearn/jaakkola_vector, the runs [δ] and [w]
    inside [Jaakkola_alpha_beta_bounded] and their sum, lines 2994-3045
    read, and the step bound inside it, lines 3356-3411; the module names
    no author; IBM's FormalML project).
    Changes: coordinates [Fin n]; the drift any sequence, upstream's
    conditional expectation of [XF] an instance, and the noise any
    sequence, upstream's [XF] less that conditional expectation an
    instance; pointwise, for one outcome at a time.

    Contents:
    1. The maximum norm of a sum
    2. The two runs and their sum
    3. The step bound of the drift run
    4. Examples

    Layer: MDP.
    Dependencies: MDP TsitsiklisNorm; Numbers Linarith; Reals Axioms, Ring,
    Order, Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Orders, OrderedRing; HoTT Basics, Types, Spaces.Nat.Core,
    Spaces.Finite.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Finite.
From Quince.Hierarchy Require Import Operations Notations Orders OrderedRing.
From Quince.Reals Require Import Axioms Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import TsitsiklisNorm.

Local Open Scope hierarchy_scope.

(** * 1. The maximum norm of a sum *)

(** [‖u + v‖ ≤ ‖u‖ + ‖v‖] in the maximum norm. *)
Lemma vmax_abs_add_le (n : nat) (u v : Fin n -> R)
  : vmax_abs n (fun j => u j + v j) ≤ vmax_abs n u + vmax_abs n v.
Proof.
  pose proof (vmax_abs_nonneg n u). pose proof (vmax_abs_nonneg n v).
  refine (vmax_abs_le n _ (vmax_abs n u + vmax_abs n v) (ltac:(linarith)) _). intros j.
  pose proof (Rabs_triang (u j) (v j)).
  pose proof (vmax_abs_ge n u j). pose proof (vmax_abs_ge n v j). linarith.
Qed.

(** A vector bounded coordinatewise by another has at most its norm. *)
Lemma vmax_abs_mono (n : nat) (u v : Fin n -> R) (h : forall j, Rabs (u j) ≤ v j)
  : vmax_abs n u ≤ vmax_abs n v.
Proof.
  refine (vmax_abs_le n _ _ (vmax_abs_nonneg n v) _). intros j.
  pose proof (Rle_abs (v j)). pose proof (vmax_abs_ge n v j). pose proof (h j). linarith.
Qed.

(** * 2. The two runs and their sum *)

Section Split.
  Context {X : Type} (n : nat) (x alpha beta w Fd : nat -> Fin n -> X -> R).

  (** [δ₀ = x₀], [δₜ₊₁ = (1 - αₜ) δₜ + βₜ Fₜ]. *)
  Fixpoint drift_run (t : nat) : Fin n -> X -> R
    := match t with
       | 0%nat => x 0%nat
       | S t => fun i z => (1 - alpha t i z) * drift_run t i z + beta t i z * Fd t i z
       end.

  (** [r₀ = 0], [rₜ₊₁ = (1 - αₜ) rₜ + wₜ βₜ], the form of Tsitsiklis's lemma 1. *)
  Fixpoint noise_run (t : nat) : Fin n -> X -> R
    := match t with
       | 0%nat => fun _ _ => 0
       | S t => fun i z => (1 - alpha t i z) * noise_run t i z + w t i z * beta t i z
       end.

  Context (hrec : forall t i z, x (S t) i z = (1 - alpha t i z) * x t i z + beta t i z * (Fd t i z + w t i z)).

  Lemma split_run (t : nat) (i : Fin n) (z : X) : x t i z = drift_run t i z + noise_run t i z.
  Proof.
    revert i. induction t as [| t IH]; intros i; [cbn; ring_paths |].
    rewrite hrec, IH. cbn. ring_paths.
  Qed.

  (** * 3. The step bound of the drift run *)

  Lemma drift_step (g e : R) (hg : 0 ≤ g) (t : nat) (z : X)
    (ha1 : forall i, alpha t i z ≤ 1) (hb0 : forall i, 0 ≤ beta t i z)
    (hF : forall i, Rabs (Fd t i z) ≤ g * vmax_abs n (fun j => x t j z))
    (hr : vmax_abs n (fun j => noise_run t j z) ≤ e) (i : Fin n)
    : Rabs (drift_run (S t) i z)
      ≤ (1 - alpha t i z) * Rabs (drift_run t i z) + g * beta t i z * (vmax_abs n (fun j => drift_run t j z) + e).
  Proof.
    cbn [drift_run]. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
    pose proof (ha1 i) as h1. pose proof (hb0 i) as h2.
    rewrite !Rabs_mult, (Rabs_pos_eq (1 - alpha t i z) (ltac:(linarith) : 0 ≤ 1 - alpha t i z)),
      (Rabs_pos_eq _ h2).
    assert (hx : vmax_abs n (fun j => x t j z)
                 ≤ vmax_abs n (fun j => drift_run t j z) + vmax_abs n (fun j => noise_run t j z)).
    { pose proof (vmax_abs_nonneg n (fun j => drift_run t j z)).
      pose proof (vmax_abs_nonneg n (fun j => noise_run t j z)).
      refine (vmax_abs_le n _ (vmax_abs n (fun j => drift_run t j z) + vmax_abs n (fun j => noise_run t j z))
                (ltac:(linarith)) (fun j => _)). cbv beta. rewrite (split_run t j z).
      pose proof (Rabs_triang (drift_run t j z) (noise_run t j z)).
      pose proof (vmax_abs_ge n (fun j => drift_run t j z) j).
      pose proof (vmax_abs_ge n (fun j => noise_run t j z) j). cbv beta in *. linarith. }
    assert (hF' : Rabs (Fd t i z) ≤ g * (vmax_abs n (fun j => drift_run t j z) + e)).
    { refine (Rle_trans _ _ _ (hF i) (Rmult_le_compat_l _ _ _ hg _)). linarith. }
    pose proof (Rmult_le_compat_l _ _ _ h2 hF').
    assert (ee : beta t i z * (g * (vmax_abs n (fun j => drift_run t j z) + e))
                 = g * beta t i z * (vmax_abs n (fun j => drift_run t j z) + e)) by ring_paths.
    rewrite <- ee. linarith.
  Qed.
End Split.

(** * 4. Examples *)

Example drift_run_zero {X : Type} (n : nat) (x alpha beta Fd : nat -> Fin n -> X -> R)
  : drift_run n x alpha beta Fd 0 = x 0%nat := idpath.

(** With step size 1 the drift run jumps to [β₀ F₀]. *)
Example drift_run_one {X : Type} (n : nat) (x beta Fd : nat -> Fin n -> X -> R) (i : Fin n) (z : X)
  : drift_run n x (fun _ _ _ => 1) beta Fd 1 i z = beta 0%nat i z * Fd 0%nat i z.
Proof. cbn. ring_paths. Qed.

Example noise_run_one {X : Type} (n : nat) (alpha beta w : nat -> Fin n -> X -> R) (i : Fin n) (z : X)
  : noise_run n alpha beta w 1 i z = w 0%nat i z * beta 0%nat i z.
Proof. cbn. ring_paths. Qed.
