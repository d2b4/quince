(** The formal derivative of a formal power series, coefficient by
    coefficient: [[zⁿ] f' = (n + 1) f_(n+1)] ([fps_deriv]), with
    [n + 1] the image [of_nat (S n)] of the natural number in the ring.
    The coefficient laws: the derivative is additive and commutes with
    negation, scaling and finite sums ([fps_deriv_plus_coef],
    [fps_deriv_neg_coef], [fps_deriv_scale_coef],
    [fps_deriv_sum_range_coef]); constants have derivative [0] and [z]
    has derivative [1]
    ([fps_deriv_const_coef], [fps_deriv_var_coef]); [(z · f)' = f + z · f']
    ([fps_deriv_shift_coef]), and so [f' = tail f + z · (tail f)']
    ([fps_deriv_head_tail_coef]). [[zⁿ] f'] reads [f] only at [n + 1]
    ([fps_deriv_ext]). Leibniz's rule, powers, inverses and the chain
    rule are in [FpsDerivLaws.v].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third
    paragraph ("In the same way one defines formally logarithms and
    exponentials, primitives and derivatives"; rendered 2026-11-17),
    and docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemma 17. Departure: the book gives no formula; the definition and
    the laws are the hint's.

    Contents:
    1. The derivative
    2. Coefficient laws
    3. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring RangeSum
  OrderedRing CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsInverse.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Deriv.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** * 1. The derivative *)

  (** [[zⁿ] f' = (n + 1) f_(n+1)]. *)
  Definition fps_deriv (f : fps R) : fps R
    := Build_fps (fun n => of_nat (S n) * c f (S n)).

  (** [[zⁿ] f'] reads [f] only at [n + 1]. *)
  Lemma fps_deriv_ext (f g : fps R) (n : nat) (h : c f (S n) = c g (S n))
    : c (fps_deriv f) n = c (fps_deriv g) n.
  Proof. exact (ap (mult _) h). Qed.

  Lemma fps_deriv_head (f : fps R) : c (fps_deriv f) 0 = c f 1.
  Proof. exact (ap (fun w => w * _) of_nat_one @ monoid_unit_l _). Qed.

  (** * 2. Coefficient laws *)

  Lemma fps_deriv_plus_coef (f g : fps R) (n : nat)
    : c (fps_deriv (f + g)) n = c (fps_deriv f + fps_deriv g) n.
  Proof. exact (ring_distr_l _ _ _). Qed.

  Lemma fps_deriv_neg_coef (f : fps R) (n : nat)
    : c (fps_deriv (- f)) n = c (- fps_deriv f) n.
  Proof. exact (ring_neg_mult_r _ _). Qed.

  Lemma fps_deriv_scale_coef (a : R) (f : fps R) (n : nat)
    : c (fps_deriv (fps_scale a f)) n = c (fps_scale a (fps_deriv f)) n.
  Proof. cbn [fps_coef fps_deriv fps_scale]. cring_paths. Qed.

  Lemma fps_deriv_zero_coef (n : nat) : c (fps_deriv 0) n = c 0 n.
  Proof. exact (ring_mult_0_r _). Qed.

  Lemma fps_deriv_const_coef (a : R) (n : nat) : c (fps_deriv (fps_const a)) n = c 0 n.
  Proof. exact (ring_mult_0_r _). Qed.

  Lemma fps_deriv_var_coef (n : nat) : c (fps_deriv fps_var) n = c 1 n.
  Proof.
    destruct n as [| n].
    - exact (fps_deriv_head _).
    - exact (ring_mult_0_r _).
  Qed.

  (** [(z · f)' = f + z · f'], with [z · f] as the shift. *)
  Lemma fps_deriv_shift_coef (f : fps R) (n : nat)
    : c (fps_deriv (fps_shift f)) n = c (f + fps_shift (fps_deriv f)) n.
  Proof.
    destruct n as [| n].
    - refine (fps_deriv_head _ @ _). exact (monoid_unit_r _)^.
    - change ((1 + (1 + of_nat n)) * c f (S n) = c f (S n) + (1 + of_nat n) * c f (S n)).
      cring_paths.
  Qed.

  (** [f' = tail f + z · (tail f)']. *)
  Lemma fps_deriv_head_tail_coef (f : fps R) (n : nat)
    : c (fps_deriv f) n = c (fps_tail f + fps_shift (fps_deriv (fps_tail f))) n.
  Proof. exact (fps_deriv_shift_coef (fps_tail f) n). Qed.

  Lemma fps_deriv_sum_range_coef (F : nat -> fps R) (m n : nat)
    : c (fps_deriv (sum_range F m)) n = c (sum_range (fun i => fps_deriv (F i)) m) n.
  Proof.
    change (of_nat (S n) * c (sum_range F m) (S n)
            = c (sum_range (fun i => fps_deriv (F i)) m) n).
    rewrite !fps_coef_sum_range. refine (sum_range_mult_l _ _ _).
  Qed.

End Deriv.

(** * 3. Examples *)

(** [(z + z²)' = 1 + 2z] has [2] at [z]. *)
Example fps_deriv_var_plus_sq
  : fps_coef (fps_deriv (fps_var + fps_var * fps_var : fps Int)) 1 = int_of_nat 2
  := idpath.

(** [(1/(1 − z))' = Σ (n + 1) zⁿ] has [4] at [z³]. *)
Example fps_deriv_geom_coef_3 : fps_coef (fps_deriv (fps_geom : fps Int)) 3 = int_of_nat 4
  := idpath.
