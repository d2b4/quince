(** Absolute convergence of improper integrals: under [ExcludedMiddle],
    when [|f| ≤ g], [g] has the improper integral [L] over [[a, ∞)]
    ([improper_from_abs]) or over [(a, b]] ([improper_left_abs]), and
    [f] is integrable on the bounded intervals, then [f] has an improper
    integral there, of modulus at most [L] ([improper_from_abs_le],
    [improper_left_abs_le]). The proof compares [g - f], which lies
    between [0] and [g + g], with [g + g], and writes [f] as
    [g - (g - f)].

    Original: the comparison test for the improper integral of a
    function of either sign, a textbook step, written for the complex
    Gamma function (GammaComplex), whose integrand's parts change sign.

    Contents:
    1. The gap [g - f]
    2. Over [[a, ∞)]
    3. Over [(a, b]]

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Integral IntegralLinear Improper ImproperComparison ImproperLeft
  ImproperShift.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The gap [g - f] *)

(** [g - f], written with the operations [Riemann_integrable_plus] and
    [Riemann_integrable_scal] take. *)
Definition abs_gap (f g : R -> R) (y : R) : R := g y + -1 * f y.

Example abs_gap_zero (g : R -> R) (y : R) : abs_gap (fun _ => 0) g y = g y + -1 * 0 := idpath.

Lemma abs_gap_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (y : R) (h : Rabs (f y) ≤ g y) : 0 ≤ abs_gap f g y.
Proof. unfold abs_gap. pose proof (Rle_abs (f y)). linarith. Qed.

Lemma abs_gap_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (y : R) (h : Rabs (f y) ≤ g y) : abs_gap f g y ≤ g y + g y.
Proof.
  unfold abs_gap. pose proof (Rle_abs (- f y)) as h'. rewrite Rabs_Ropp in h'. linarith.
Qed.

(** [f] is [g] less the gap. *)
Lemma abs_gap_back `{ua : Univalence} (f g : R -> R) (y : R) : g y + -1 * abs_gap f g y = f y.
Proof. unfold abs_gap. cring_paths. Qed.

Lemma Rabs_le_neg `{lem : ExcludedMiddle} `{ua : Univalence}
  (x L : R) (h : Rabs x ≤ L) : -1 * L ≤ x.
Proof. pose proof (Rle_abs (- x)) as h'. rewrite Rabs_Ropp in h'. linarith. Qed.

Section Absolute.

  (** * 2. Over [[a, ∞)] *)

  Theorem improper_from_abs `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a L : R)
    (hfg : forall y, a ≤ y -> Rabs (f y) ≤ g y)
    (pf : forall b, a ≤ b -> Riemann_integrable f a b) (hg : is_improper_from g a L)
    : {l : R & is_improper_from f a l}.
  Proof.
    assert (ph : forall b, a ≤ b -> Riemann_integrable (abs_gap f g) a b).
    { intros b hb. exact (Riemann_integrable_plus _ _ a b (fst hg b hb)
                            (Riemann_integrable_scal (-1) f a b (pf b hb))). }
    destruct (improper_from_comparison (abs_gap f g) (fun y => g y + g y) a (L + L)
                (fun y hy => abs_gap_nonneg f g y (hfg y hy))
                (fun y hy => abs_gap_le f g y (hfg y hy)) ph (improper_from_plus g g a L L hg hg))
      as [m hm].
    exists (L + -1 * m).
    exact (improper_from_ext_on _ f a _ pf (fun y _ => abs_gap_back f g y)
             (improper_from_plus _ _ a _ _ hg (improper_from_scal (-1) _ a m hm))).
  Qed.

  Lemma improper_from_abs_le `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a L l : R)
    (hfg : forall y, a ≤ y -> Rabs (f y) ≤ g y)
    (hg : is_improper_from g a L) (hl : is_improper_from f a l)
    : Rabs l ≤ L.
  Proof.
    apply Rabs_le.
    - assert (e : - L = -1 * L) by cring_paths. rewrite e.
      exact (improper_from_le (fun y => -1 * g y) f a _ l
               (fun y hy => Rabs_le_neg _ _ (hfg y hy)) (improper_from_scal (-1) g a L hg) hl).
    - exact (improper_from_le f g a l L
               (fun y hy => Rle_trans _ _ _ (Rle_abs (f y)) (hfg y hy)) hl hg).
  Qed.

  (** * 3. Over [(a, b]] *)

  Theorem improper_left_abs `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (a b L : R) (ab : a < b)
    (hfg : forall y, a < y -> y ≤ b -> Rabs (f y) ≤ g y)
    (pf : forall c, a < c -> c ≤ b -> Riemann_integrable f c b) (hg : is_improper_left g a b L)
    : {l : R & is_improper_left f a b l}.
  Proof.
    assert (ph : forall c, a < c -> c ≤ b -> Riemann_integrable (abs_gap f g) c b).
    { intros c h1 h2. exact (Riemann_integrable_plus _ _ c b (fst hg c h1 h2)
                               (Riemann_integrable_scal (-1) f c b (pf c h1 h2))). }
    destruct (improper_left_comparison (abs_gap f g) (fun y => g y + g y) a b (L + L) ab
                (fun y h1 h2 => abs_gap_nonneg f g y (hfg y h1 h2))
                (fun y h1 h2 => abs_gap_le f g y (hfg y h1 h2)) ph
                (improper_left_plus g g a b L L hg hg))
      as [m hm].
    exists (L + -1 * m).
    exact (improper_left_ext_on _ f a b _ pf (fun y _ _ => abs_gap_back f g y)
             (improper_left_plus _ _ a b _ _ hg (improper_left_scal (-1) _ a b m hm))).
  Qed.

  Lemma improper_left_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (a b L l : R) (ab : a < b)
    (hfg : forall y, a < y -> y ≤ b -> Rabs (f y) ≤ g y)
    (hg : is_improper_left g a b L) (hl : is_improper_left f a b l)
    : Rabs l ≤ L.
  Proof.
    apply Rabs_le.
    - assert (e : - L = -1 * L) by cring_paths. rewrite e.
      exact (improper_left_le (fun y => -1 * g y) f a b _ l ab
               (fun y h1 h2 => Rabs_le_neg _ _ (hfg y h1 h2))
               (improper_left_scal (-1) g a b L hg) hl).
    - exact (improper_left_le f g a b l L ab
               (fun y h1 h2 => Rle_trans _ _ _ (Rle_abs (f y)) (hfg y h1 h2)) hl hg).
  Qed.

End Absolute.
