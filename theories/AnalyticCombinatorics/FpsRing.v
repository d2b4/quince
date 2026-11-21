(** The ring of formal power series over a commutative ring. Each law
    is proved first on coefficients, with no [Funext]: commutativity
    and associativity of the product by induction on the index, with
    the series quantified, peeling a head with
    [FormalPowerSeries.fps_mult_succ_l] and [fps_mult_succ_r];
    associativity rewrites [tail (f · g)] as [f_0 · tail g + tail f · g]
    under the product with [fps_mult_ext]. A constant multiplies
    coefficientwise ([fps_const_mult]), so [1] is a unit, and [z]
    multiplies as the shift ([fps_var_mult]). Under [Funext] these give
    the commutative ring [iscommutativering_fps], the constants as a
    ring homomorphism [isringhom_fps_const], and the decomposition
    [f = f_0 + z · tail f] ([fps_head_tail]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, first display
    (rendered 2026-11-17), which defines the sum and product and calls
    the result a ring without proof; and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 5–6. The proof pattern is that of Algebra/PolyRing.v.

    Contents:
    1. The laws on coefficients
    2. Constants and the indeterminate
    3. The commutative ring
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring RangeSum
  CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingHom.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Laws.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** * 1. The laws on coefficients *)

  Lemma fps_mult_comm_coef (n : nat) : forall f g : fps R, c (f * g) n = c (g * f) n.
  Proof.
    induction n as [| n IH]; intros f g.
    - rewrite !fps_mult_zero. exact (cring_mult_comm _ _).
    - rewrite fps_mult_succ_l, fps_mult_succ_r, IH. cring_paths.
  Qed.

  Lemma fps_mult_plus_r_coef (f g h : fps R) (n : nat)
    : c ((f + g) * h) n = c (f * h) n + c (g * h) n.
  Proof.
    refine (_ @ sum_range_plus _ _ _).
    apply sum_range_ext. intros k _. exact (ring_distr_r _ _ _).
  Qed.

  Lemma fps_mult_plus_l_coef (f g h : fps R) (n : nat)
    : c (f * (g + h)) n = c (f * g) n + c (f * h) n.
  Proof.
    refine (_ @ sum_range_plus _ _ _).
    apply sum_range_ext. intros k _. exact (ring_distr_l _ _ _).
  Qed.

  Lemma fps_mult_scale_l_coef (a : R) (f g : fps R) (n : nat)
    : c (fps_scale a f * g) n = a * c (f * g) n.
  Proof.
    refine (_ @ (sum_range_mult_l a _ _)^).
    apply sum_range_ext. intros k _. cbn [fps_coef fps_scale]. cring_paths.
  Qed.

  (** [tail (f · g) = f_0 · tail g + tail f · g], on coefficients. *)
  Lemma fps_tail_mult_coef (f g : fps R) (n : nat)
    : c (fps_tail (f * g)) n = c (fps_scale (c f 0) (fps_tail g) + fps_tail f * g) n.
  Proof. exact (fps_mult_succ_l f g n). Qed.

  Lemma fps_mult_assoc_coef (n : nat)
    : forall f g h : fps R, c ((f * g) * h) n = c (f * (g * h)) n.
  Proof.
    induction n as [| n IH]; intros f g h.
    - rewrite !fps_mult_zero. cring_paths.
    - rewrite (fps_mult_succ_l (f * g) h), (fps_mult_succ_l f (g * h)),
        (fps_mult_succ_l g h), !fps_mult_zero, <- IH.
      rewrite (fps_mult_ext (fps_tail (f * g)) (fps_scale (c f 0) (fps_tail g) + fps_tail f * g)
                 h h n (fun k _ => fps_tail_mult_coef f g k) (fun k _ => idpath)).
      rewrite fps_mult_plus_r_coef, fps_mult_scale_l_coef. cring_paths.
  Qed.

  (** * 2. Constants and the indeterminate *)

  (** A constant multiplies coefficientwise. *)
  Lemma fps_const_mult (a : R) (f : fps R) (n : nat) : c (fps_const a * f) n = a * c f n.
  Proof.
    refine (sum_range_shift _ n @ _).
    rewrite (sum_range_zeros _ n (fun j _ => ring_mult_0_l _)), nat_sub_zero_r.
    exact (monoid_unit_r _).
  Qed.

  Lemma fps_mult_one_l_coef (f : fps R) (n : nat) : c (1 * f) n = c f n.
  Proof. exact (fps_const_mult one f n @ monoid_unit_l _). Qed.

  Lemma fps_mult_one_r_coef (f : fps R) (n : nat) : c (f * 1) n = c f n.
  Proof. exact (fps_mult_comm_coef n f one @ fps_mult_one_l_coef f n). Qed.

  (** [z · f] is the shift: [[z⁰] (z · f) = 0] and
      [[z^(n+1)] (z · f) = f_n]. *)
  Lemma fps_var_mult_coef (f : fps R) (n : nat) : c (fps_var * f) n = c (fps_shift f) n.
  Proof.
    destruct n as [| n].
    - rewrite fps_mult_zero. exact (ring_mult_0_l _).
    - rewrite fps_mult_succ_l. change (0 * c f (S n) + c (1 * f) n = c f n).
      rewrite ring_mult_0_l, fps_mult_one_l_coef. exact (monoid_unit_l _).
  Qed.

  (** * 3. The commutative ring *)

  Context `{Funext}.

  Global Instance iscommutativering_fps : IsCommutativeRing (fps R).
  Proof.
    snrefine (Build_IsCommutativeRing _ _ _ _ _ _
      (Build_IsRing _ _ _ _ _ _
        (Build_IsAbGroup _ _ _ _
          (Build_IsGroup _ _ _ _
            (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ ishset_fps _) _ _) _ _) _)
        (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ ishset_fps _) _ _) _ _) _);
      try exact _; intros; apply fps_path; intro n.
    - exact (sg_assoc _ _ _).
    - exact (monoid_unit_l _).
    - exact (monoid_unit_r _).
    - exact (group_inv_l _).
    - exact (group_inv_r _).
    - exact (abgroup_comm _ _).
    - exact (fps_mult_assoc_coef n _ _ _)^.
    - exact (fps_mult_one_l_coef _ n).
    - exact (fps_mult_one_r_coef _ n).
    - exact (fps_mult_plus_l_coef _ _ _ n).
    - exact (fps_mult_plus_r_coef _ _ _ n).
    - exact (fps_mult_comm_coef n _ _).
  Qed.

  Global Instance isringhom_fps_const : IsRingHom (fps_const (R := R)).
  Proof.
    constructor.
    - intros a b. apply fps_path. intros [| n]; [reflexivity | exact (monoid_unit_l _)^].
    - intros a b. apply fps_path. intro n. refine (_ @ (fps_const_mult a _ n)^).
      destruct n; [reflexivity | exact (ring_mult_0_r _)^].
    - reflexivity.
  Qed.

  Lemma fps_var_mult (f : fps R) : fps_var * f = fps_shift f.
  Proof. apply fps_path. exact (fps_var_mult_coef f). Qed.

  Lemma fps_const_mult_scale (a : R) (f : fps R) : fps_const a * f = fps_scale a f.
  Proof. apply fps_path. exact (fps_const_mult a f). Qed.

  (** [f = f_0 + z · tail f]. *)
  Theorem fps_head_tail (f : fps R) : f = fps_const (c f 0) + fps_var * fps_tail f.
  Proof.
    rewrite fps_var_mult. apply fps_path. intros [| n].
    - exact (monoid_unit_r _)^.
    - exact (monoid_unit_l _)^.
  Qed.

End Laws.

(** * 4. Examples *)

Example fps_const_mult_int
  : fps_coef (fps_const (int_of_nat 2) * fps_geom : fps Int) 4 = int_of_nat 2 := idpath.

Example fps_var_mult_int : fps_coef (fps_var * fps_geom : fps Int) 0 = 0 := idpath.
