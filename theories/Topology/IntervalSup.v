(** The maximum of [|f|] on [[a, b]], for [f] continuous on [[a, b]] and [a ≤ b]. It is
    [- inf (- |f|)], the infimum of Topology/DistSet's [fun_inf] over the points of [[a, b]];
    the extreme value theorem's bound makes [- |f|] bounded below. [sup_abs] bounds [|f x|]
    on [[a, b]] ([sup_abs_ge]) and is below every such bound ([sup_abs_le]); these two
    characterise it, so it depends only on the values of [|f|] on [[a, b]] ([sup_abs_ext]),
    not on the continuity proof. It is a seminorm on such maps: nonnegative, zero only for
    maps zero on [[a, b]], subadditive and absolutely homogeneous. Excluded middle enters
    through [fun_inf].

    Original, over Topology/DistSet and Analysis/ExtremeValue.

    Contents:
    1. The maximum and its two bounds
    2. A seminorm

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Field.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity ExtremeValue.
From Quince.Topology Require Import DistSet.
Local Open Scope hierarchy_scope.

Section IntervalSup.

  Context `{ExcludedMiddle}.

  (** * 1. The maximum and its two bounds *)

  Local Lemma neg_le (u v : R) : u ≤ v -> - v ≤ - u.
  Proof. intro h. linarith. Qed.

  Local Lemma neg_bound (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : merely {m : R & forall y : {x : R & prod (a ≤ x) (x ≤ b)}, m ≤ - Rabs (f y.1)}.
  Proof.
    refine (Trunc_functor (-1) _ (continuous_on_Rabs_bound f a b hab hc)). intros [B hB].
    exists (- B). intros [y [y1 y2]]. exact (neg_le _ _ (hB y y1 y2)).
  Qed.

  Local Definition sup_data (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    := fun_inf (fun y : {x : R & prod (a ≤ x) (x ≤ b)} => - Rabs (f y.1))
         (tr (a; (Rle_refl a, hab))) (neg_bound f a b hab hc).

  Definition sup_abs (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b) : R
    := - (sup_data f a b hab hc).1.

  Lemma sup_abs_ge (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    (x : R) (x1 : a ≤ x) (x2 : x ≤ b)
    : Rabs (f x) ≤ sup_abs f a b hab hc.
  Proof.
    pose proof (fst (sup_data f a b hab hc).2 (x; (x1, x2))) as K. cbn in K.
    unfold sup_abs. linarith.
  Qed.

  Lemma sup_abs_le (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b) (M : R)
    (hM : forall x, a ≤ x -> x ≤ b -> Rabs (f x) ≤ M)
    : sup_abs f a b hab hc ≤ M.
  Proof.
    destruct (Rle_lt_dec (sup_abs f a b hab hc) M) as [l | p]; [exact l |].
    assert (pe : 0 < sup_abs f a b hab hc - M) by linarith.
    refine (Empty_rec (Trunc_rec _ (snd (sup_data f a b hab hc).2 _ pe))).
    intros [[y [y1 y2]] hy]. cbn in hy. pose proof (hM y y1 y2) as K.
    unfold sup_abs in *. linarith.
  Qed.

  Lemma sup_abs_nonneg (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    : 0 ≤ sup_abs f a b hab hc.
  Proof. exact (Rle_trans _ _ _ (Rabs_pos (f a)) (sup_abs_ge f a b hab hc a (Rle_refl a) hab)). Qed.

  Lemma sup_abs_ext (f g : R -> R) (a b : R) (hab : a ≤ b) (hf : continuous_on f a b)
    (hg : continuous_on g a b) (e : forall x, a ≤ x -> x ≤ b -> Rabs (f x) = Rabs (g x))
    : sup_abs f a b hab hf = sup_abs g a b hab hg.
  Proof.
    apply Rle_antisym; apply sup_abs_le; intros x x1 x2.
    - rewrite (e x x1 x2). exact (sup_abs_ge g a b hab hg x x1 x2).
    - rewrite <- (e x x1 x2). exact (sup_abs_ge f a b hab hf x x1 x2).
  Qed.

  (** * 2. A seminorm *)

  Lemma sup_abs_zero (f : R -> R) (a b : R) (hab : a ≤ b) (hc : continuous_on f a b)
    (h0 : sup_abs f a b hab hc = 0) (x : R) (x1 : a ≤ x) (x2 : x ≤ b)
    : f x = 0.
  Proof.
    apply Rabs_eq_0. apply Rle_antisym; [| exact (Rabs_pos _)].
    rewrite <- h0. exact (sup_abs_ge f a b hab hc x x1 x2).
  Qed.

  Lemma sup_abs_plus (f g : R -> R) (a b : R) (hab : a ≤ b) (hf : continuous_on f a b)
    (hg : continuous_on g a b) (hfg : continuous_on (fun x => f x + g x) a b)
    : sup_abs (fun x => f x + g x) a b hab hfg ≤ sup_abs f a b hab hf + sup_abs g a b hab hg.
  Proof.
    apply sup_abs_le. intros x x1 x2.
    pose proof (sup_abs_ge f a b hab hf x x1 x2). pose proof (sup_abs_ge g a b hab hg x x1 x2).
    pose proof (Rabs_triang (f x) (g x)). linarith.
  Qed.

  Lemma sup_abs_scal (c : R) (f : R -> R) (a b : R) (hab : a ≤ b) (hf : continuous_on f a b)
    (hcf : continuous_on (fun x => c * f x) a b)
    : sup_abs (fun x => c * f x) a b hab hcf = Rabs c * sup_abs f a b hab hf.
  Proof.
    apply Rle_antisym.
    - apply sup_abs_le. intros x x1 x2. rewrite Rabs_mult.
      exact (Rmult_le_compat_l _ _ _ (Rabs_pos c) (sup_abs_ge f a b hab hf x x1 x2)).
    - destruct (Rle_lt_dec (Rabs c) 0) as [l | p].
      + assert (e : Rabs c = 0) by exact (Rle_antisym _ _ l (Rabs_pos c)).
        rewrite e. refine (Rle_rewrite_l _ (sup_abs_nonneg _ a b hab hcf)). ring_paths.
      + set (S := sup_abs (fun x => c * f x) a b hab hcf).
        assert (eS : S / Rabs c * Rabs c = S) by (field_paths; exact (Rlt_Req_neq' _ p)).
        assert (B : sup_abs f a b hab hf ≤ S / Rabs c).
        { apply sup_abs_le. intros x x1 x2. apply (Rmult_le_reg_r _ _ _ p).
          rewrite eS. refine (Rle_rewrite_l _ (sup_abs_ge _ a b hab hcf x x1 x2)).
          cbn beta. rewrite Rabs_mult. ring_paths. }
        refine (Rle_rewrite_l _ (Rle_rewrite_r eS (Rmult_le_compat_r _ _ _ (Rabs_pos c) B))).
        ring_paths.
  Qed.

End IntervalSup.

Example sup_abs_const `{ExcludedMiddle} (k a b : R) (hab : a ≤ b)
  : sup_abs (fun _ => k) a b hab (continuous_on_const k a b) = Rabs k.
Proof.
  apply Rle_antisym.
  - apply sup_abs_le. intros. exact (Rle_refl _).
  - exact (sup_abs_ge _ a b hab _ a (Rle_refl a) hab).
Qed.
