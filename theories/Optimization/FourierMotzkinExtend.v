(** Solutions of a Fourier-Motzkin step extend. For rows [p] with
    positive and [q] with negative last coefficient, and [x] in the
    first [n] unknowns, the value [fm_bound x r] of the last unknown at
    which [r] is tight is an upper bound for [p] and a lower bound for
    [q], and the combined row [fm_comb p q] holding at [x] orders them.
    So a solution [x] of [fm_step L] extends to a solution of [L], its
    last coordinate taken between the lower and the upper bounds by
    Optimization/ListBounds.

    Original, completing Optimization/FourierMotzkinStep.

    Contents:
    1. Bounds on the last unknown
    2. Solutions of the step extend

    Layer: Optimization.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Hierarchy Require Import ListTheory.
From Quince.Hierarchy Require Import FinSnoc.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Orders.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import Field.
From Quince.Hierarchy Require Import DecField.
From Quince.Hierarchy Require Import OrderedRing.
From Quince.Hierarchy Require Import OrderedField.
From Quince.Hierarchy Require Import ListPairs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Optimization Require Import LinearCone ListBounds FourierMotzkinStep.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Extend.

  Context {F : Type} `{IsOrderedField F}.

  Local Notation RowF n := (Row (F := F) n).

  (** * 1. Bounds on the last unknown *)

  (** The value of the last unknown at which [r] is tight, given [x]. *)
  Definition fm_bound {n : nat} (x : fvec (R := F) n) (r : RowF (S n)) : F
    := (snd r - dot (fun j => fst r (inl j)) x) / row_last r.

  Example fm_bound_at {n : nat} (x : fvec n) (r : RowF (S n))
    : fm_bound x r = (snd r - dot (fst (row_restrict r)) x) * / row_last r := idpath.

  Lemma fm_bound_mult {n : nat} (x : fvec n) (r : RowF (S n)) (k : row_last r <> 0)
    : row_last r * fm_bound x r = snd r - dot (fun j => fst r (inl j)) x.
  Proof. exact (decfield_div_cancel _ _ k). Qed.

  Local Lemma bounds_ordered (lp lq dp dq cp cq bp bq : F) (kp : 0 < lp) (kq : lq < 0)
    (ep : lp * bp = cp - dp) (eq : lq * bq = cq - dq)
    (h : - lq * dp + lp * dq ≤ - lq * cp + lp * cq) : bq ≤ bp.
  Proof.
    destruct (le_lt_dec bq bp) as [k | k]; [exact k |].
    assert (m : 0 < (- lq * lp) * (bq - bp)).
    { apply strict_ordered_ring_mult_pos; [apply strict_ordered_ring_mult_pos |]; linarith. }
    pose proof (ap (mult lq) ep) as e1. pose proof (ap (mult lp) eq) as e2.
    linarith.
  Qed.

  Lemma fm_comb_bounds {n : nat} (x : fvec n) (p q : RowF (S n))
    (kp : 0 < row_last p) (kq : row_last q < 0) (h : row_holds x (fm_comb p q))
    : fm_bound x q ≤ fm_bound x p.
  Proof.
    assert (e : dot (fun j => - row_last q * fst p (inl j) + row_last p * fst q (inl j)) x
                = - row_last q * dot (fun j => fst p (inl j)) x
                  + row_last p * dot (fun j => fst q (inl j)) x).
    { exact (dot_row_plus_scale (- row_last q) (fun j => fst p (inl j))
               (fun j => row_last p * fst q (inl j)) x
             @ ap _ (dot_scalar_l (row_last p) (fun j => fst q (inl j)) x)). }
    pose proof (transport (fun w => w ≤ _) e h) as h'.
    apply (bounds_ordered (row_last p) (row_last q)
             (dot (fun j => fst p (inl j)) x) (dot (fun j => fst q (inl j)) x)
             (snd p) (snd q)); try assumption.
    - exact (fm_bound_mult x p (fun z => ne_of_lt _ _ kp z^)).
    - exact (fm_bound_mult x q (ne_of_lt _ _ kq)).
  Qed.

  (** * 2. Solutions of the step extend *)

  Lemma fm_extend_rows {n : nat} (x : fvec n) (t : F) (L : list (RowF (S n)))
    (hz : for_all (row_holds x) (fm_zero L))
    (hl : for_all (fun l => l ≤ t) (list_map (fm_bound x) (fm_neg L)))
    (hu : for_all (fun u => t ≤ u) (list_map (fm_bound x) (fm_pos L)))
    : for_all (row_holds (fin_snoc x t)) L.
  Proof.
    induction L as [| r L IH]; cbn in *; [exact tt |].
    destruct (ordered_field_trichotomy (row_last r) 0) as [[k | k] | k]; cbn in *;
      change (row_holds (fin_snoc x t) r) with
        (dot (fun j => fst r (inl j)) x + row_last r * t ≤ snd r).
    - destruct hl as [l hl]. refine (_, IH hz hl hu).
      pose proof (fm_bound_mult x r (ne_of_lt _ _ k)) as e.
      assert (q : 0 ≤ - row_last r * (t - fm_bound x r)).
      { apply ordered_ring_mult_nonneg; linarith. }
      linarith.
    - destruct hz as [z hz]. refine (_, IH hz hl hu).
      change (dot (fun j => fst r (inl j)) x ≤ snd r) in z.
      assert (e : row_last r * t = 0).
      { exact (ap (fun w => w * t) k @ ring_mult_0_l t). }
      linarith.
    - destruct hu as [u hu]. refine (_, IH hz hl hu).
      pose proof (fm_bound_mult x r (fun z => ne_of_lt _ _ k z^)) as e.
      assert (q : 0 ≤ row_last r * (fm_bound x r - t)).
      { apply ordered_ring_mult_nonneg; linarith. }
      linarith.
  Qed.

  Theorem fm_step_extend {n : nat} (L : list (RowF (S n))) (x : fvec n)
    (h : for_all (row_holds x) (fm_step L))
    : {t : F & for_all (row_holds (fin_snoc x t)) L}.
  Proof.
    destruct (for_all_app_split _ _ _ h) as [hz hc].
    pose proof (for_all_pairs_map_inv _ _ _ _ hc) as hc'.
    assert (hb : for_all (fun u => for_all (fun l => l ≤ u) (list_map (fm_bound x) (fm_neg L)))
                   (list_map (fm_bound x) (fm_pos L))).
    { apply for_all_list_map'.
      refine (for_all_weaken _ _ _ _ (for_all_zip _ _ _ (fm_pos_in L) hc')).
      intros p [[_ kp] hp]. apply for_all_list_map'.
      refine (for_all_weaken _ _ _ _ (for_all_zip _ _ _ (fm_neg_in L) hp)).
      intros q [[_ kq] hq]. exact (fm_comb_bounds x p q kp kq hq). }
    destruct (between_bounds _ _ hb) as [t [hl hu]].
    exact (t; fm_extend_rows x t L hz hl hu).
  Qed.

End Extend.
