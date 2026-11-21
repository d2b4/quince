(** The derivatives of the trigonometric functions of [Fourier/TrigFunctions]. The
    frequency [trig_freq n] of [trig n] is [k + 1] for the code [(k, true)], whose
    function is [sin ((k + 1) x)/√π], and [k] for the code [(k, false)], whose function
    is a multiple of [cos (k x)]; so [n ≤ 2 ν ≤ n + 1] for [ν = trig_freq n], and
    [n + 1 ≤ 4 ν] once [n ≥ 1]. Each [trig n] has the derivative [trig_deriv n], bounded
    by [ν/√π], whose own derivative is [−ν² trig n]; both are [2π]-periodic.

    Original over [Fourier/TrigFunctions], for the heat equation of section 28. The
    bound [|(trig n)'| ≤ ν/√π] is what differentiating a Fourier series term by term
    costs, as in J. Lebl, Basic Analysis II (version 6.3, 2026), Proposition 11.8.5 and
    the paragraph after it, p. 196, where the derivative of [c_n e^{inx}] is
    [in c_n e^{inx}].

    Contents:
    1. Frequencies
    2. First derivatives
    3. Second derivatives
    4. Periodicity
    5. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Positivity.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Pow.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ChainRule.
From Quince.Analysis Require Import TrigSeries.
From Quince.Analysis Require Import TrigDerivative.
From Quince.Analysis Require Import TrigBounds.
From Quince.Analysis Require Import Pi.
From Quince.Analysis Require Import Sqrt.
From Quince.Fourier Require Import TrigFunctions.
From Quince.Fourier Require Import TrigIntegrals.
From Quince.Fourier Require Import Periodic.

Local Open Scope hierarchy_scope.

(** * 1. Frequencies *)

(** The frequency of [trig n]: [k + 1] for the code [(k, true)], [k] for [(k, false)]. *)
Definition trig_freq (n : nat) : nat
  := if snd (trig_half n) then S (fst (trig_half n)) else fst (trig_half n).

Example trig_freq_zero : trig_freq 0 = 0%nat := idpath.

Example trig_freq_three : trig_freq 3 = 2%nat := idpath.

Example trig_freq_four : trig_freq 4 = 2%nat := idpath.

(** The code [(k, b)] of [n] has [n = 2k + 1] when [b] holds and [n = 2k] otherwise. *)
Lemma trig_half_index `{ua : Univalence} (n : nat)
  : INR (fst (trig_half n)) + INR (fst (trig_half n)) + (if snd (trig_half n) then 1 else 0)
    = INR n.
Proof.
  induction n as [| n IH]; [cbn; cring_paths |].
  cbn [trig_half]. destruct (trig_half n) as [k []]; cbn [trig_step fst snd INR] in *;
    rewrite <- IH; cring_paths.
Qed.

Lemma trig_freq_twice `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
  : (INR n ≤ 2 * INR (trig_freq n)) * (2 * INR (trig_freq n) ≤ INR n + 1).
Proof.
  rewrite <- (trig_half_index n). unfold trig_freq.
  destruct (trig_half n) as [k []]; cbn [fst snd INR]; split; linarith.
Qed.

Lemma trig_freq_lower `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (hn : (0 < n)%nat)
  : INR n.+1 ≤ 4 * INR (trig_freq n).
Proof.
  pose proof (INR_le 1 n hn) as h. pose proof (fst (trig_freq_twice n)) as t.
  cbn [INR] in *. linarith.
Qed.

(** * 2. First derivatives *)

Lemma derivable_pt_lim_freq `{lem : ExcludedMiddle} `{ua : Univalence}
    (g g' : R -> R) (hg : forall y, derivable_pt_lim g y (g' y)) (K x : R)
  : derivable_pt_lim (fun y => g (K * y)) x (K * g' (K * x)).
Proof.
  refine (transport (derivable_pt_lim _ x) _
            (derivable_pt_lim_comp (fun y => K * y) g x _ _
               (derivable_pt_lim_scal K idmap x 1 (derivable_pt_lim_id x)) (hg (K * x)))).
  cring_paths.
Qed.

Section TrigDerivative.

  Definition trig_code_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : nat * Bool) (x : R) : R
    := if snd c then / sqrt pi * (INR (S (fst c)) * cos (INR (S (fst c)) * x))
       else trig_norm (fst c) * (INR (fst c) * - sin (INR (fst c) * x)).

  (** The derivative of [trig n]. *)
  Definition trig_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) : R -> R
    := trig_code_deriv (trig_half n).

  Theorem derivable_pt_lim_trig `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : R)
    : derivable_pt_lim (trig n) x (trig_deriv n x).
  Proof.
    unfold trig, trig_deriv. destruct (trig_half n) as [k []];
      unfold trig_code, trig_code_deriv; cbn [fst snd]; apply derivable_pt_lim_scal.
    - exact (derivable_pt_lim_freq sin cos derivable_pt_lim_sin _ x).
    - exact (derivable_pt_lim_freq cos (fun y => - sin y) derivable_pt_lim_cos _ x).
  Qed.

  Lemma abs_scale_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b s : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : Rabs s ≤ 1)
    : Rabs (a * (b * s)) ≤ b * a.
  Proof.
    rewrite Rabs_mult, Rabs_mult, (Rabs_pos_eq _ ha), (Rabs_pos_eq _ hb).
    assert (h : 0 ≤ (a * b) * (1 - Rabs s)) by (apply Rmult_le_pos; [positivity | linarith]).
    linarith.
  Qed.

  Lemma trig_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : R)
    : Rabs (trig_deriv n x) ≤ INR (trig_freq n) * / sqrt pi.
  Proof.
    assert (hp : 0 ≤ / sqrt pi) by exact (Rlt_le_incl _ _ (inv_sqrt_pos _ pi_pos)).
    unfold trig_deriv, trig_freq. destruct (trig_half n) as [k []];
      unfold trig_code_deriv; cbn [fst snd]; assert (hk : 0 ≤ INR k) by positivity.
    - exact (abs_scale_le _ _ _ hp (Rlt_le_incl _ _ (INR_S_pos k)) (cos_abs_le _)).
    - refine (Rle_trans _ _ _ (abs_scale_le _ _ _ (trig_norm_nonneg k) hk _) _).
      + rewrite Rabs_Ropp. exact (sin_abs_le _).
      + exact (Rmult_le_compat_l _ _ _ hk (trig_norm_bound k)).
  Qed.

  (** * 3. Second derivatives *)

  Theorem trig_second_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (x : R)
    : derivable_pt_lim (trig_deriv n) x (- pow (INR (trig_freq n)) 2 * trig n x).
  Proof.
    unfold trig_deriv, trig, trig_freq. destruct (trig_half n) as [k []];
      unfold trig_code_deriv, trig_code; cbn [fst snd]; rewrite pow_two.
    - refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_scal _ _ x _ (derivable_pt_lim_scal _ _ x _
                   (derivable_pt_lim_freq cos (fun y => - sin y) derivable_pt_lim_cos _ x)))).
      cring_paths.
    - refine (transport (derivable_pt_lim _ x) _
                (derivable_pt_lim_scal _ _ x _ (derivable_pt_lim_scal _ _ x _
                   (derivable_pt_lim_freq (fun y => - sin y) (fun y => - cos y)
                      (fun y => derivable_pt_lim_opp _ y _ (derivable_pt_lim_sin y)) _ x)))).
      cring_paths.
  Qed.

  (** * 4. Periodicity *)

  Lemma sin_cos_freq_periodic `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) (x : R)
    : (sin (INR k * (x + 2 * pi)) = sin (INR k * x))
      * (cos (INR k * (x + 2 * pi)) = cos (INR k * x)).
  Proof.
    assert (e : INR k * (x + 2 * pi) = INR k * x + INR k * (2 * pi)) by cring_paths.
    rewrite e. split.
    - exact (periodic_INR sin (fun y => fst (sin_cos_two_pi y)) k _).
    - exact (periodic_INR cos (fun y => snd (sin_cos_two_pi y)) k _).
  Qed.

  Lemma periodic_trig `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : periodic (trig n).
  Proof.
    intros x. unfold trig. destruct (trig_half n) as [k []]; unfold trig_code; cbn [fst snd];
      apply ap; [exact (fst (sin_cos_freq_periodic _ x)) | exact (snd (sin_cos_freq_periodic _ x))].
  Qed.

  Lemma periodic_trig_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : periodic (trig_deriv n).
  Proof.
    intros x. unfold trig_deriv. destruct (trig_half n) as [k []]; unfold trig_code_deriv;
      cbn [fst snd]; do 2 apply ap;
      [exact (snd (sin_cos_freq_periodic _ x)) | apply ap; exact (fst (sin_cos_freq_periodic _ x))].
  Qed.

End TrigDerivative.

(** * 5. Examples *)

(** [trig 1] is [sin x/√π], with derivative [cos x/√π]. *)
Example trig_deriv_one `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : trig_deriv 1 x = / sqrt pi * (INR 1 * cos (INR 1 * x))
  := idpath.

(** [trig 2] is [cos x/√π], with derivative [−sin x/√π]. *)
Example trig_deriv_two `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
  : trig_deriv 2 x = / sqrt pi * (INR 1 * - sin (INR 1 * x))
  := idpath.
