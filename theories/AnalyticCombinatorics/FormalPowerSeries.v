(** Formal power series over a ring of coefficients. A series
    [f = Σ_n f_n zⁿ] is its sequence of coefficients, wrapped in a
    one-field record [fps R] so that no instance on functions applies
    to it; [fps_coef f n] is [[zⁿ] f]. The sum is taken coefficientwise
    and the product by convolution,
    [[zⁿ] (f · g) = Σ_(k ≤ n) f_k g_(n-k)]. Constants, the
    indeterminate [z], the tail [n ↦ f_(n+1)], the all-ones series,
    scaling by an element and the shift [z · f] are defined here, with
    the two step lemmas the ring laws of [FpsRing.v] go by: the
    coefficient of [z^(n+1)] in [f · g] peels the head of either factor
    ([fps_mult_succ_l], [fps_mult_succ_r]). The coefficient of [zⁿ] in a
    product reads its factors only at indices up to [n]
    ([fps_mult_ext]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, (11), p. 730, and the
    first display of p. 731 (the sum and the product; rendered
    2026-11-17), and (9), p. 19 (the coefficient [[zⁿ] f]); and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 1–4. Departure: the book takes a ring [K] and says nothing
    of how a series is represented; the record is Quince's.

    Contents:
    1. Series and their coefficients
    2. Sum and product
    3. Examples over the integers

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring RangeSum.
From Quince.Numbers Require Import Int.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Series and their coefficients *)

(** The series with coefficients [a], [Σ_n a_n zⁿ]. *)
Record fps (R : Type) : Type := Build_fps { fps_coef : nat -> R }.

Arguments Build_fps {R} _.
Arguments fps_coef {R} _ _.

Section Carrier.

  Context {R : Type}.

  Definition equiv_fps : (nat -> R) <~> fps R
    := equiv_adjointify Build_fps fps_coef (fun f => idpath) (fun a => idpath).

  (** Two series with the same coefficients are equal. *)
  Lemma fps_path `{Funext} (f g : fps R) (h : forall n, fps_coef f n = fps_coef g n)
    : f = g.
  Proof. exact (ap Build_fps (path_forall _ _ h)). Qed.

  Global Instance ishset_fps `{Funext} `{IsHSet R} : IsHSet (fps R)
    := istrunc_equiv_istrunc _ equiv_fps.

  (** The constant [c], with [c] at [z⁰] and [0] elsewhere. *)
  Definition fps_const `{Zero R} (c : R) : fps R
    := Build_fps (fun n => match n with O => c | S _ => 0 end).

  (** The indeterminate [z]. *)
  Definition fps_var `{Zero R, One R} : fps R
    := Build_fps (fun n => match n with S O => 1 | _ => 0 end).

  (** [n ↦ f_(n+1)], the series [(f - f_0)/z]. *)
  Definition fps_tail (f : fps R) : fps R := Build_fps (fun n => fps_coef f (S n)).

  (** [Σ_n zⁿ], every coefficient [1]. *)
  Definition fps_geom `{One R} : fps R := Build_fps (fun _ => 1).

  (** [c · f], coefficientwise. *)
  Definition fps_scale `{Mult R} (c : R) (f : fps R) : fps R
    := Build_fps (fun n => c * fps_coef f n).

  (** [z · f]: the coefficients move up by one, with [0] at [z⁰]. *)
  Definition fps_shift `{Zero R} (f : fps R) : fps R
    := Build_fps (fun n => match n with O => 0 | S m => fps_coef f m end).

  Lemma fps_tail_shift `{Zero R} (f : fps R) : fps_tail (fps_shift f) = f.
  Proof. reflexivity. Qed.

End Carrier.

(** * 2. Sum and product *)

Section Operations.

  Context {R : Type} `{Plus R, Mult R, Zero R, One R, Neg R}.

  Global Instance plus_fps : Plus (fps R)
    := fun f g => Build_fps (fun n => fps_coef f n + fps_coef g n).

  Global Instance zero_fps : Zero (fps R) := Build_fps (fun _ => 0).

  Global Instance neg_fps : Neg (fps R) := fun f => Build_fps (fun n => - fps_coef f n).

  (** [Σ_(k ≤ n) f_k g_(n-k)]. *)
  Definition fps_conv (f g : fps R) (n : nat) : R
    := sum_range (fun k => fps_coef f k * fps_coef g (n - k)%nat) (S n).

  Global Instance mult_fps : Mult (fps R) := fun f g => Build_fps (fps_conv f g).

  Global Instance one_fps : One (fps R) := fps_const 1.

  Definition fps_coef_mult (f g : fps R) (n : nat)
    : fps_coef (f * g) n = sum_range (fun k => fps_coef f k * fps_coef g (n - k)%nat) (S n)
    := idpath.

End Operations.

Section Steps.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  Lemma fps_mult_zero (f g : fps R) : c (f * g) 0 = c f 0 * c g 0.
  Proof. exact (monoid_unit_l _). Qed.

  (** Peeling the head of the first factor:
      [[z^(n+1)] (f · g) = f_0 g_(n+1) + [zⁿ] (tail f · g)]. *)
  Lemma fps_mult_succ_l (f g : fps R) (n : nat)
    : c (f * g) (S n) = c f 0 * c g (S n) + c (fps_tail f * g) n.
  Proof.
    exact (sum_range_shift (fun k => c f k * c g (S n - k)%nat) (S n)).
  Qed.

  (** Peeling the head of the second factor:
      [[z^(n+1)] (f · g) = [zⁿ] (f · tail g) + f_(n+1) g_0]. *)
  Lemma fps_mult_succ_r (f g : fps R) (n : nat)
    : c (f * g) (S n) = c (f * fps_tail g) n + c f (S n) * c g 0.
  Proof.
    change (sum_range (fun k => c f k * c g (S n - k)%nat) (S n) + c f (S n) * c g (S n - S n)%nat
      = sum_range (fun k => c f k * c g (S (n - k))) (S n) + c f (S n) * c g 0).
    refine (ap011 plus _ (ap (fun m => c f (S n) * c g m) (nat_sub_cancel n))).
    apply sum_range_ext. intros k hk.
    exact (ap (fun m => c f k * c g m) (nat_sub_succ_l n k (leq_pred' hk))).
  Qed.

  (** The coefficient of [zⁿ] in a product reads its factors only up
      to [n]. *)
  Lemma fps_mult_ext (f f' g g' : fps R) (n : nat)
    (hf : forall k, (k <= n)%nat -> c f k = c f' k)
    (hg : forall k, (k <= n)%nat -> c g k = c g' k)
    : c (f * g) n = c (f' * g') n.
  Proof.
    apply sum_range_ext. intros k hk.
    exact (ap011 mult (hf k (leq_pred' hk)) (hg _ (leq_sub_l n k))).
  Qed.

End Steps.

(** * 3. Examples over the integers *)

Example fps_coef_var_sq : fps_coef (fps_var * fps_var : fps Int) 2 = 1 := idpath.

Example fps_coef_geom_sq : fps_coef (fps_geom * fps_geom : fps Int) 3 = int_of_nat 4 := idpath.

Example fps_coef_tail_geom : fps_coef (fps_tail (fps_geom : fps Int)) 5 = 1 := idpath.

Example fps_coef_shift_var : fps_coef (fps_shift (fps_var : fps Int)) 2 = 1 := idpath.

Example fps_coef_scale_plus
  : fps_coef (fps_scale (int_of_nat 3) (fps_const 1 + fps_var : fps Int)) 1 = int_of_nat 3
  := idpath.

Example fps_coef_neg_one : fps_coef (- 1 : fps Int) 0 = - 1 := idpath.
