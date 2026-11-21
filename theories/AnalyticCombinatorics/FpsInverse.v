(** The quasi-inverse and the inverse of a formal power series. For
    [h] without constant term, the book's [Q(h) = Σ_(k≥0) h^k] is
    defined coefficient by coefficient: [[zⁿ] Q(h)] is
    [[zⁿ] (Σ_(k≤n) h^k)], since [h^k] has order [k] and the later
    powers do not reach [zⁿ] ([fps_quasi], [fps_quasi_agree]). Then
    [Q(h) (1 - h) = 1] ([fps_quasi_inv]), from the telescoping sum
    [(Σ_(k<m) x^k)(1 - x) = 1 - x^m] in any commutative ring
    ([geom_sum_telescope]). A series [f] whose constant term has an
    inverse [u] has the inverse [u · Q(1 - u f)] ([fps_inv_unit]), so
    [f] is a unit exactly when [f_0] is ([fps_unit_iff]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third
    paragraph (the quasi-inverse [Q(f)] for [f_0 = 0] and
    [Q(f)(1 - f) = 1]; rendered 2026-11-17), and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 9–10. Departure: the book sums [Σ_k f^k] in the formal
    topology; here each coefficient is a finite sum. The inverse for a
    unit constant term is the hint's, not the book's, which states only
    the quasi-inverse.

    Contents:
    1. Finite sums of series and the telescoping sum
    2. The quasi-inverse
    3. The inverse
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Notations Monoid Ring Power RangeSum
  CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingUnits.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsOrder.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. Finite sums of series and the telescoping sum *)

(** [(Σ_(k<m) x^k)(1 - x) = 1 - x^m]. *)
Lemma geom_sum_telescope {A : Type} `{IsCommutativeRing A} (x : A) (m : nat)
  : sum_range (npow x) m * (1 - x) = 1 - npow x m.
Proof.
  induction m as [| m IH].
  - change (0 * (1 - x) = 1 - 1). cring_paths.
  - change ((sum_range (npow x) m + npow x m) * (1 - x) = 1 - x * npow x m).
    rewrite ring_distr_r, IH. cring_paths.
Qed.

Section Quasi.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** The coefficients of a finite sum of series are the finite sums
      of their coefficients. *)
  Lemma fps_coef_sum_range (F : nat -> fps R) (m n : nat)
    : c (sum_range F m) n = sum_range (fun i => c (F i) n) m.
  Proof.
    induction m as [| m IH]; [reflexivity |].
    exact (ap (fun w => w + c (F m) n) IH).
  Qed.

  (** * 2. The quasi-inverse *)

  (** [[zⁿ] Q(h) = [zⁿ] (Σ_(k≤n) h^k)]. *)
  Definition fps_quasi (h : fps R) : fps R
    := Build_fps (fun n => c (sum_range (npow h) (S n)) n).

  (** Without a constant term, [Q(h)] agrees with [Σ_(k≤n) h^k] up to
      [n]. *)
  Lemma fps_quasi_agree (h : fps R) (h0 : c h 0 = 0) (n k : nat) (hk : (k <= n)%nat)
    : c (fps_quasi h) k = c (sum_range (npow h) (S n)) k.
  Proof.
    change (c (sum_range (npow h) (S k)) k = c (sum_range (npow h) (S n)) k).
    rewrite !fps_coef_sum_range. symmetry.
    apply (sum_range_stop _ (S k) (S n) (leq_succ hk)).
    intros j hj _. exact (fps_ord_ge_npow h h0 j k hj).
  Qed.

  Context `{Funext}.

  (** [Q(h) (1 - h) = 1] when [h_0 = 0]. *)
  Theorem fps_quasi_inv (h : fps R) (h0 : c h 0 = 0) : fps_quasi h * (1 - h) = 1.
  Proof.
    apply fps_path. intro n.
    refine (fps_mult_ext _ (sum_range (npow h) (S n)) _ (1 - h) n
              (fps_quasi_agree h h0 n) (fun _ _ => idpath) @ _).
    refine (ap (fun X => c X n) (geom_sum_telescope h (S n)) @ _).
    change (c 1 n + - c (npow h (S n)) n = c 1 n).
    rewrite (fps_ord_ge_npow h h0 (S n) n (leq_refl _)). cring_paths.
  Qed.

  (** * 3. The inverse *)

  (** If [u f_0 = 1], then [u · Q(1 - u f)] is an inverse of [f]. *)
  Definition fps_inv_of (u : R) (f : fps R) : fps R
    := fps_const u * fps_quasi (1 - fps_const u * f).

  Theorem fps_inv_unit (f : fps R) (u : R) (hu : u * c f 0 = 1) : fps_inv_of u f * f = 1.
  Proof.
    set (h := 1 - fps_const u * f).
    assert (h0 : c h 0 = 0).
    { change (1 + - c (fps_const u * f) 0 = 0). rewrite fps_mult_zero.
      change (1 + - (u * c f 0) = 0). rewrite hu. exact (group_inv_r _). }
    refine (_ @ fps_quasi_inv h h0). unfold fps_inv_of. fold h. unfold h at 3.
    cring_paths.
  Qed.

  (** [f] is a unit exactly when its constant term is. *)
  Theorem fps_unit_iff (f : fps R) : ring_unit f <-> ring_unit (c f 0).
  Proof.
    split.
    - intros [g p]. exists (c g 0). exact ((fps_mult_zero g f)^ @ ap (fun X => c X 0) p).
    - intros [u hu]. exact (fps_inv_of u f; fps_inv_unit f u hu).
  Qed.

End Quasi.

(** * 4. Examples *)

(** [1/(1 - z) = Σ_n zⁿ]: every coefficient of [Q(z)] is [1]. *)
Example fps_quasi_var : fps_coef (fps_quasi (fps_var : fps Int)) 3 = 1 := idpath.

(** [Q(2z)] has [2³] at [z³]. *)
Example fps_quasi_two_var
  : fps_coef (fps_quasi (fps_scale (int_of_nat 2) fps_var : fps Int)) 3 = int_of_nat 8
  := idpath.
