(** The exponential and logarithmic series, and the uniqueness lemma
    the laws of [FpsExpLaws.v] go by. Over any commutative ring the
    geometric series [geom = Σ zⁿ] satisfies [geom · (1 − z) = 1] and
    [geom' = geom²] ([fps_geom_mult_one_minus_var], [fps_deriv_geom]).
    Over a decidable field of characteristic zero, where every
    [of_nat (S n)] is invertible: a series is determined by its
    derivative and its constant term ([fps_eq_of_deriv]); in particular
    [f' = 0] gives [f = f_0] ([fps_deriv_eq_zero]); and [X' = a · X]
    has at most one solution with a given constant term
    ([fps_linear_ode_unique]), since [X_(n+1) = (aX)_n / (n + 1)] reads
    [X] only up to [n]. [exp] has [[zⁿ] exp = 1/n!]
    ([fps_exp_coef_factorial]) and [exp' = exp] ([fps_deriv_exp]);
    [lg = Σ_(n≥1) zⁿ/n], the book's [log 1/(1 − z)], has [lg' = geom]
    ([fps_deriv_lg]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third and
    fourth paragraphs (logarithms and exponentials "defined by their
    usual expansions"; rendered 2026-11-17), and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 20–21. Departure: the book takes a field [K] without naming
    its characteristic and displays no coefficient; Quince takes a
    decidable field of characteristic zero and defines [[zⁿ] exp]
    recursively, [e_(n+1) = e_n / (n + 1)].

    Contents:
    1. The geometric series
    2. Determined by the derivative
    3. The exponential and the logarithm
    4. Examples over the rationals

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Bool Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field RangeSum
  OrderedRing CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsField.
From Quince.Algebra Require Import RationalsToField.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsDeriv
  FpsDerivLaws.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

(** * 1. The geometric series *)

Section Geom.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  Lemma sum_range_ones (m : nat) : sum_range (fun _ => 1) m = of_nat (A := R) m.
  Proof.
    induction m as [| m IH].
    - reflexivity.
    - change (sum_range (fun _ => 1) m + 1 = 1 + of_nat (A := R) m).
      rewrite IH. cring_paths.
  Qed.

  Lemma fps_deriv_geom_coef (n : nat)
    : c (fps_deriv fps_geom) n = c (fps_geom * fps_geom : fps R) n.
  Proof.
    change (of_nat (S n) * 1 = sum_range (fun _ => 1 * 1) (S n)).
    refine (monoid_unit_r _ @ (sum_range_ones (S n))^ @ _).
    apply sum_range_ext. intros k _. exact (monoid_unit_l _)^.
  Qed.

  Context `{Funext}.

  (** [geom · (1 − z) = 1]. *)
  Lemma fps_geom_mult_one_minus_var : fps_geom * (1 - fps_var) = (1 : fps R).
  Proof.
    assert (e : fps_geom * (1 - fps_var) = fps_geom - fps_var * (fps_geom : fps R))
      by cring_paths.
    rewrite e, fps_var_mult. apply fps_path. intros [| n].
    - change (1 + - 0 = (1 : R)). cring_paths.
    - change (1 + - 1 = (0 : R)). cring_paths.
  Qed.

  (** [geom' = geom²]. *)
  Lemma fps_deriv_geom : fps_deriv fps_geom = fps_geom * (fps_geom : fps R).
  Proof. exact (fps_path _ _ fps_deriv_geom_coef). Qed.

End Geom.

Section Field.

  Context {F : Type} `{IsDecField F} `{!IsCharZero F}.

  Local Notation c := fps_coef.

  (** * 2. Determined by the derivative *)

  Lemma of_nat_succ_mult_inv (n : nat) : of_nat (S n) * / of_nat (S n) = (1 : F).
  Proof. exact (decfield_mult_inv _ (char_zero n)). Qed.

  (** [f_(n+1) = f'_n / (n + 1)]. *)
  Lemma fps_coef_succ_deriv (f : fps F) (n : nat)
    : c f (S n) = / of_nat (S n) * c (fps_deriv f) n.
  Proof.
    change (c f (S n) = / of_nat (S n) * (of_nat (S n) * c f (S n))).
    set (m := of_nat (S n) : F). set (x := c f (S n)).
    transitivity (m * / m * x).
    - unfold m. rewrite of_nat_succ_mult_inv. cring_paths.
    - cring_paths.
  Qed.

  (** Series with equal derivatives and constant terms are equal, on
      coefficients. *)
  Lemma fps_eq_of_deriv_coef (f g : fps F) (h : forall n, c (fps_deriv f) n = c (fps_deriv g) n)
    (h0 : c f 0 = c g 0) (n : nat) : c f n = c g n.
  Proof.
    destruct n as [| n].
    - exact h0.
    - rewrite !fps_coef_succ_deriv. exact (ap (mult _) (h n)).
  Qed.

  (** If [X' = a X], [Y' = a Y] and [X_0 = Y_0], then [X] and [Y]
      agree up to every [n]. *)
  Lemma fps_linear_ode_below (a X Y : fps F)
    (hX : forall n, c (fps_deriv X) n = c (a * X) n)
    (hY : forall n, c (fps_deriv Y) n = c (a * Y) n) (h0 : c X 0 = c Y 0)
    (n : nat) : forall k, (k <= n)%nat -> c X k = c Y k.
  Proof.
    induction n as [| n IH]; intros [| k] hk.
    - exact h0.
    - destruct (not_lt_zero_r _ hk).
    - exact h0.
    - rewrite !fps_coef_succ_deriv, hX, hY. apply (ap (mult _)).
      apply fps_mult_ext.
      + intros j _. reflexivity.
      + intros j hj. exact (IH j (leq_trans hj (leq_pred' hk))).
  Qed.

  Context `{Funext}.

  (** Series with equal derivatives and constant terms are equal. *)
  Theorem fps_eq_of_deriv (f g : fps F) (h : fps_deriv f = fps_deriv g) (h0 : c f 0 = c g 0)
    : f = g.
  Proof.
    apply fps_path. exact (fps_eq_of_deriv_coef f g (fun n => ap (fun X => c X n) h) h0).
  Qed.

  (** [f' = 0] gives [f = f_0]. *)
  Theorem fps_deriv_eq_zero (f : fps F) (h : fps_deriv f = 0) : f = fps_const (c f 0).
  Proof.
    apply fps_eq_of_deriv.
    - exact (h @ (fps_deriv_const _)^).
    - reflexivity.
  Qed.

  (** [X' = a X] has at most one solution with a given constant term. *)
  Theorem fps_linear_ode_unique (a X Y : fps F) (hX : fps_deriv X = a * X)
    (hY : fps_deriv Y = a * Y) (h0 : c X 0 = c Y 0)
    : X = Y.
  Proof.
    apply fps_path. intro n.
    exact (fps_linear_ode_below a X Y (fun m => ap (fun Z => c Z m) hX)
             (fun m => ap (fun Z => c Z m) hY) h0 n n (leq_refl _)).
  Qed.

  (** * 3. The exponential and the logarithm *)

  (** [e_0 = 1], [e_(n+1) = e_n / (n + 1)]. *)
  Fixpoint fps_exp_coef (n : nat) : F
    := match n with
       | O => 1
       | S n => / of_nat (S n) * fps_exp_coef n
       end.

  Definition fps_exp : fps F := Build_fps fps_exp_coef.

  (** [[zⁿ] exp = 1/n!], with [n!] the product [1 · 2 ⋯ n] in [F]. *)
  Lemma fps_exp_coef_factorial (n : nat)
    : prod_range (fun i => of_nat (S i)) n * c fps_exp n = (1 : F).
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_l _).
    - change (prod_range (fun i => of_nat (S i)) n * of_nat (S n)
              * (/ of_nat (S n) * c fps_exp n) = (1 : F)).
      set (m := of_nat (S n) : F). set (p := prod_range (fun i => of_nat (S i)) n : F).
      transitivity (m * / m * (p * c fps_exp n)).
      + cring_paths.
      + unfold m. rewrite of_nat_succ_mult_inv, IH. exact (monoid_unit_l _).
  Qed.

  Lemma fps_deriv_exp_coef (n : nat) : c (fps_deriv fps_exp) n = c fps_exp n.
  Proof.
    change (of_nat (S n) * (/ of_nat (S n) * c fps_exp n) = c fps_exp n).
    refine (sg_assoc _ _ _ @ _). rewrite of_nat_succ_mult_inv. exact (monoid_unit_l _).
  Qed.

  (** [exp' = exp]. *)
  Theorem fps_deriv_exp : fps_deriv fps_exp = fps_exp.
  Proof. exact (fps_path _ _ fps_deriv_exp_coef). Qed.

  (** [lg = Σ_(n≥1) zⁿ/n], the book's [log 1/(1 − z)]. *)
  Definition fps_lg : fps F
    := Build_fps (fun n => match n with O => 0 | S m => / of_nat (S m) end).

  Lemma fps_deriv_lg_coef (n : nat) : c (fps_deriv fps_lg) n = c fps_geom n.
  Proof. exact (of_nat_succ_mult_inv n). Qed.

  (** [lg' = geom]. *)
  Theorem fps_deriv_lg : fps_deriv fps_lg = fps_geom.
  Proof. exact (fps_path _ _ fps_deriv_lg_coef). Qed.

End Field.

(** * 4. Examples over the rationals *)

(** [[z³] exp = 1/6]. *)
Example fps_exp_coef_3 : Q_eqb (fps_coef (fps_exp : fps Q) 3) (frac 1 6 tt) = true
  := idpath.

(** [[z⁴] lg = 1/4]. *)
Example fps_lg_coef_4 : Q_eqb (fps_coef (fps_lg : fps Q) 4) (frac 1 4 tt) = true
  := idpath.
