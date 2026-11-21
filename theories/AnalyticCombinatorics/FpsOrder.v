(** The order of a formal power series, as a bound. The book's
    valuation [val f], the least [r] with [f_r ≠ 0], needs a decision
    for each coefficient and an unbounded search, so the order is kept
    as the predicate "every coefficient below [d] vanishes"
    ([fps_ord_ge f d]), and the book's distance [2^(-val (f - g))] as
    "[f] and [g] agree below [d]" ([fps_eq_below f g d]). Orders add
    under products, and the coefficient of [z^(d+e)] in the product of
    series of orders [d] and [e] is [f_d g_e] ([fps_ord_ge_mult],
    [fps_ord_ge_mult_coef]); a series without constant term has its
    [k]th power of order [k] ([fps_ord_ge_npow]). Agreement below [d]
    passes through sums, products and powers, and multiplying by a
    series without constant term raises it to [d + 1]
    ([fps_eq_below_mult_ord]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, second
    paragraph (the valuation and the formal topology; rendered
    2026-11-17), and docs/hints/30-analytic-combinatorics.md, Formal
    power series, lemmas 7–8. Departure: the valuation and the metric
    are replaced by the two bound predicates.

    Contents:
    1. Order
    2. Agreement below an index
    3. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power.
From Quince.Numbers Require Import Int.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries.

Local Open Scope hierarchy_scope.

Section Order.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** * 1. Order *)

  (** [f] has order at least [d]: its coefficients below [d] vanish. *)
  Definition fps_ord_ge (f : fps R) (d : nat) : Type := forall k, (k < d)%nat -> c f k = 0.

  Lemma fps_ord_ge_head (f : fps R) (d : nat) (h : fps_ord_ge f (S d)) : c f 0 = 0.
  Proof. exact (h 0%nat (leq_succ (leq_zero_l d))). Qed.

  Lemma fps_ord_ge_tail (f : fps R) (d : nat) (h : fps_ord_ge f (S d))
    : fps_ord_ge (fps_tail f) d.
  Proof. intros k hk. exact (h (S k) (leq_succ hk)). Qed.

  Lemma fps_ord_ge_le (f : fps R) (d e : nat) (h : fps_ord_ge f d) (le : (e <= d)%nat)
    : fps_ord_ge f e.
  Proof. intros k hk. exact (h k (leq_trans hk le)). Qed.

  Lemma fps_ord_ge_one (f : fps R) (h : c f 0 = 0) : fps_ord_ge f 1.
  Proof.
    intros [| k] hk; [exact h |]. destruct (not_lt_zero_r k (leq_pred' hk)).
  Qed.

  (** A factor of order [e] on the right: [f · g] has order [e], and
      its coefficient at [e] is [f_0 g_e]. *)
  Lemma fps_ord_ge_mult_r (f g : fps R) (e : nat) (hg : fps_ord_ge g e)
    : fps_ord_ge (f * g) e * (c (f * g) e = c f 0 * c g e).
  Proof.
    revert g hg. induction e as [| e IH]; intros g hg.
    - split; [intros k hk; destruct (not_lt_zero_r k hk) | exact (fps_mult_zero f g)].
    - pose proof (IH (fps_tail g) (fps_ord_ge_tail g e hg)) as [IH1 IH2].
      pose proof (fps_ord_ge_head g e hg) as g0.
      split.
      + intros [| k] hk.
        * rewrite fps_mult_zero, g0. exact (ring_mult_0_r _).
        * rewrite fps_mult_succ_r, g0, ring_mult_0_r, (IH1 k (leq_pred' hk)).
          exact (monoid_unit_l _).
      + rewrite fps_mult_succ_r, g0, ring_mult_0_r, IH2. exact (monoid_unit_r _).
  Qed.

  (** Orders add under products, and the lowest coefficients multiply. *)
  Theorem fps_ord_ge_mult (f g : fps R) (d e : nat) (hf : fps_ord_ge f d) (hg : fps_ord_ge g e)
    : fps_ord_ge (f * g) (d + e) * (c (f * g) (d + e) = c f d * c g e).
  Proof.
    revert f hf. induction d as [| d IH]; intros f hf.
    - exact (fps_ord_ge_mult_r f g e hg).
    - pose proof (IH (fps_tail f) (fps_ord_ge_tail f d hf)) as [IH1 IH2].
      pose proof (fps_ord_ge_head f d hf) as f0.
      split.
      + intros [| k] hk.
        * rewrite fps_mult_zero, f0. exact (ring_mult_0_l _).
        * rewrite fps_mult_succ_l, f0, ring_mult_0_l, (IH1 k (leq_pred' hk)).
          exact (monoid_unit_l _).
      + change (c (f * g) (S (d + e)) = c f (S d) * c g e).
        rewrite fps_mult_succ_l, f0, ring_mult_0_l, IH2. exact (monoid_unit_l _).
  Qed.

  Definition fps_ord_ge_mult_coef (f g : fps R) (d e : nat)
    (hf : fps_ord_ge f d) (hg : fps_ord_ge g e)
    : c (f * g) (d + e) = c f d * c g e
    := snd (fps_ord_ge_mult f g d e hf hg).

  (** Without a constant term, [g^k] has order [k]. *)
  Theorem fps_ord_ge_npow (g : fps R) (h : c g 0 = 0) (k : nat) : fps_ord_ge (npow g k) k.
  Proof.
    induction k as [| k IH].
    - intros j hj. destruct (not_lt_zero_r j hj).
    - exact (fst (fps_ord_ge_mult g (npow g k) 1 k (fps_ord_ge_one g h) IH)).
  Qed.

  (** * 2. Agreement below an index *)

  (** [f] and [g] agree below [d]. *)
  Definition fps_eq_below (f g : fps R) (d : nat) : Type := forall k, (k < d)%nat -> c f k = c g k.

  Lemma fps_eq_below_plus (f f' g g' : fps R) (d : nat)
    (hf : fps_eq_below f f' d) (hg : fps_eq_below g g' d)
    : fps_eq_below (f + g) (f' + g') d.
  Proof. intros k hk. exact (ap011 plus (hf k hk) (hg k hk)). Qed.

  Lemma fps_eq_below_mult (f f' g g' : fps R) (d : nat)
    (hf : fps_eq_below f f' d) (hg : fps_eq_below g g' d)
    : fps_eq_below (f * g) (f' * g') d.
  Proof.
    intros k hk. apply fps_mult_ext; intros j hj.
    - exact (hf j (leq_trans (leq_succ hj) hk)).
    - exact (hg j (leq_trans (leq_succ hj) hk)).
  Qed.

  Lemma fps_eq_below_npow (f f' : fps R) (d : nat) (hf : fps_eq_below f f' d) (k : nat)
    : fps_eq_below (npow f k) (npow f' k) d.
  Proof.
    induction k as [| k IH].
    - intros j _. reflexivity.
    - exact (fps_eq_below_mult _ _ _ _ d hf IH).
  Qed.

  (** Multiplying by a series without constant term raises agreement
      below [d] to agreement below [d + 1]. *)
  Theorem fps_eq_below_mult_ord (h f g : fps R) (d : nat) (h0 : c h 0 = 0)
    (hfg : fps_eq_below f g d)
    : fps_eq_below (h * f) (h * g) (S d).
  Proof.
    intros [| k] hk.
    - rewrite !fps_mult_zero, h0, !ring_mult_0_l. reflexivity.
    - rewrite !fps_mult_succ_l, h0, !ring_mult_0_l.
      apply (ap (plus 0)). apply fps_mult_ext; intros j hj; [reflexivity |].
      exact (hfg j (leq_trans (leq_succ hj) (leq_pred' hk))).
  Qed.

End Order.

(** * 3. Examples *)

Example fps_ord_ge_var_sq : fps_ord_ge (npow (fps_var : fps Int) 2) 2
  := fps_ord_ge_npow fps_var idpath 2.

Example fps_coef_var_cube : fps_coef (npow (fps_var : fps Int) 3) 3 = 1 := idpath.
