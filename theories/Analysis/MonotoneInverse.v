(** The inverse of a continuous strictly increasing function. If [f]
    is continuous and strictly increasing on [a, b], it reflects the
    order there and is injective; by the intermediate value theorem
    every [y] in [f a, f b] has a preimage in [a, b], and [finv]
    chooses it after clamping [y] into [f a, f b]. The inverse undoes
    [f] on both sides, is strictly increasing, and is continuous at
    every point strictly between [f a] and [f b].

    Original; Rocq Stdlib's Ranalysis5 ([continuity_pt_recip_interv],
    [derivable_pt_recip_interv]) gave the statement list only. The
    continuity proof is the textbook bracket: [f] maps a bracket
    [x0 - e, x0 + e] around the preimage onto a neighbourhood of [y].

    Contents:
    1. Strictly increasing functions
    2. The inverse and its laws
    3. Continuity of the inverse
    4. Examples

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Dist.
From Quince.Analysis Require Import Sequences FunctionLimits Continuity ExtremeValue
  IntermediateValue.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Strictly increasing functions *)

Lemma Rle_minus_swap `{lem : ExcludedMiddle} `{ua : Univalence}
    (x u e : R) : e ≤ x - u -> u ≤ x - e.
Proof. intro. linarith. Qed.

Lemma Rle_plus_swap `{lem : ExcludedMiddle} `{ua : Univalence} (x u e : R) : e ≤ u - x -> x + e ≤ u.
Proof. intro. linarith. Qed.

Definition strict_incr_on (f : R -> R) (a b : R) : Type
  := forall x y, a ≤ x -> x < y -> y ≤ b -> f x < f y.

Example strict_incr_on_id (a b : R) : strict_incr_on (fun x => x) a b
  := fun x y _ h _ => h.

Section Increasing.

  Context (f : R -> R) (a b : R) (inc : strict_incr_on f a b).

  Lemma incr_le (x y : R) : a ≤ x -> x ≤ y -> y ≤ b -> f x ≤ f y.
  Proof.
    intros ax [h | e] yb; [exact (Rlt_le_incl _ _ (inc x y ax h yb)) |].
    destruct e. exact (Rle_refl _).
  Qed.

  Lemma incr_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) : a ≤ x -> x ≤ b -> a ≤ y -> y ≤ b -> f x < f y -> x < y.
  Proof.
    intros ax xb ay yb h.
    destruct (Rlt_trichotomy x y) as [[l | e] | g]; [exact l | |].
    - destruct e. elim (Rlt_irrefl _ h).
    - elim (Rlt_asym _ _ h (inc y x ay g xb)).
  Qed.

  Lemma incr_inj `{lem : ExcludedMiddle} `{ua : Univalence}
      (x y : R) : a ≤ x -> x ≤ b -> a ≤ y -> y ≤ b -> f x = f y -> x = y.
  Proof.
    intros ax xb ay yb e.
    destruct (Rlt_trichotomy x y) as [[l | e'] | g]; [| exact e' |].
    - elim (Rlt_irrefl (f y) (transport (fun w => w < f y) e (inc x y ax l yb))).
    - elim (Rlt_irrefl (f x) (transport (fun w => w < f x) e^ (inc y x ay g xb))).
  Qed.

  (** * 2. The inverse and its laws *)

  Definition fab (hab : a ≤ b) : f a ≤ f b := incr_le a b (Rle_refl a) hab (Rle_refl b).

  (** A point of [a, b] that [f] sends to [y] clamped into [f a, f b]. *)
  Definition finv_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b) (y : R)
    : {x : R & ((a ≤ x) * (x ≤ b) * (f x = clamp (f a) (f b) y))%type}
    := ivt_value f a b (clamp (f a) (f b) y) hab hc (clamp_lo _ _ y) (clamp_hi _ _ y (fab hab)).

  Definition finv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b) (y : R) : R := (finv_spec hab hc y).1.

  Lemma finv_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b)
      (y : R) : (a ≤ (finv hab hc) y) * (finv hab hc y ≤ b).
  Proof. exact (fst (finv_spec hab hc y).2). Qed.

  Lemma f_finv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b)
      (y : R) : f a ≤ y -> y ≤ f b -> f (finv hab hc y) = y.
  Proof. intros h1 h2. exact (snd (finv_spec hab hc y).2 @ clamp_id _ _ y h1 h2). Qed.

  Lemma finv_f `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b) (x : R) : a ≤ x -> x ≤ b -> (finv hab hc) (f x) = x.
  Proof.
    intros ax xb.
    pose proof (incr_le a x (Rle_refl a) ax xb) as h1.
    pose proof (incr_le x b ax xb (Rle_refl b)) as h2.
    exact (incr_inj _ _ (fst (finv_bounds hab hc _)) (snd (finv_bounds hab hc _)) ax xb (f_finv hab hc _ h1 h2)).
  Qed.

  Lemma finv_incr `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b)
      (y y' : R) : f a ≤ y -> y < y' -> y' ≤ f b -> (finv hab hc) y < (finv hab hc) y'.
  Proof.
    intros h1 h h2.
    pose proof (Rle_trans _ _ _ h1 (Rlt_le_incl _ _ h)) as h1'.
    pose proof (Rle_trans _ _ _ (Rlt_le_incl _ _ h) h2) as h2'.
    apply (incr_reflect _ _ (fst (finv_bounds hab hc y)) (snd (finv_bounds hab hc y))
             (fst (finv_bounds hab hc y')) (snd (finv_bounds hab hc y'))).
    rewrite (f_finv hab hc y h1 h2'), (f_finv hab hc y' h1' h2). exact h.
  Qed.

  (** * 3. Continuity of the inverse *)

  Theorem finv_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (hab : a ≤ b) (hc : continuous_on f a b)
      (y : R) (h1 : f a < y) (h2 : y < f b) : continuity_pt (finv hab hc) y.
  Proof.
    apply continuity_pt_of_full. intros eps peps.
    destruct (finv_bounds hab hc y) as [ax0 x0b].
    pose proof (f_finv hab hc y (Rlt_le_incl _ _ h1) (Rlt_le_incl _ _ h2)) as fx0.
    set (x0 := finv hab hc y) in *.
    assert (lax0 : a < x0).
    { apply (incr_reflect _ _ (Rle_refl a) hab ax0 x0b). rewrite fx0. exact h1. }
    assert (lx0b : x0 < b).
    { apply (incr_reflect _ _ ax0 x0b hab (Rle_refl b)). rewrite fx0. exact h2. }
    set (e := Rmin eps (Rmin (x0 - a) (b - x0))).
    assert (pe : 0 < e).
    { exact (Rmin_pos _ _ peps (Rmin_pos _ _ (Rlt_minus_pos _ _ lax0) (Rlt_minus_pos _ _ lx0b))). }
    pose proof (Rle_minus_swap x0 a e (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_l _ _))) as alo.
    pose proof (Rle_plus_swap x0 b e (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _))) as hib.
    pose proof (Rminus_lt_self x0 e pe) as lox0.
    pose proof (Rlt_plus_pos x0 e pe) as x0hi.
    pose proof (Rle_trans _ _ _ alo (Rlt_le_incl _ _ (Rlt_trans _ _ _ lox0 x0hi))) as alo'.
    pose proof (Rle_trans _ _ _ (Rlt_le_incl _ _ (Rlt_trans _ _ _ lox0 x0hi)) hib) as hib'.
    assert (flo : f (x0 - e) < y).
    { rewrite <- fx0. exact (inc _ _ alo lox0 x0b). }
    assert (fhi : y < f (x0 + e)).
    { rewrite <- fx0. exact (inc _ _ ax0 x0hi hib). }
    apply tr. exists (Rmin (y - f (x0 - e)) (f (x0 + e) - y)).
    refine (Rmin_pos _ _ (Rlt_minus_pos _ _ flo) (Rlt_minus_pos _ _ fhi), _).
    intros y' hy'. destruct (Rdist_lt_bounds _ _ _ hy') as [l r].
    pose proof (Rle_lt_trans _ _ _ (Rle_minus_swap _ _ _ (Rmin_l _ _)) l) as ly'.
    pose proof (Rlt_le_trans _ _ _ r (Rle_plus_swap _ _ _ (Rmin_r _ _))) as ry'.
    pose proof (Rle_trans _ _ _ (incr_le _ _ (Rle_refl a) alo hib') (Rlt_le_incl _ _ ly')) as fay'.
    pose proof (Rle_trans _ _ _ (Rlt_le_incl _ _ ry') (incr_le _ _ alo' hib (Rle_refl b))) as fby'.
    pose proof (f_finv hab hc y' fay' fby') as fy'.
    destruct (finv_bounds hab hc y') as [ay' y'b].
    refine (Rlt_le_trans _ _ _ _ (Rmin_l eps (Rmin (x0 - a) (b - x0)))).
    apply Rdist_lt_of_bounds.
    - apply (incr_reflect _ _ alo hib' ay' y'b). rewrite fy'. exact ly'.
    - apply (incr_reflect _ _ ay' y'b alo' hib). rewrite fy'. exact ry'.
  Qed.

End Increasing.

(** * 4. Examples *)

Example finv_identity `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) (hab : a ≤ b) (x : R) (ax : a ≤ x) (xb : x ≤ b)
  : finv (fun x => x) a b (strict_incr_on_id a b) hab (fun x _ _ => continuity_pt_id x) x = x
  := finv_f _ _ _ _ hab _ x ax xb.
