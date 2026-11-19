(** The sequence of Kneser's proof of the fundamental theorem of algebra: the Kneser
    Lemma, applied to the translates of a monic [f], gives points with
    [|f (z i)| < q ^ i * c] and [|z (i + 1) - z i| ^ n < q ^ i * c] ([kneser_seq]). A
    limit of points whose values tend to zero is a root ([root_of_limit]), and the
    bound on the differences has a geometric form ([root_bound]).

    Original, following H. Geuvers, F. Wiedijk and J. Zwanenburg, "A Constructive
    Proof of the Fundamental Theorem of Algebra without Using the Rationals",
    authors' preprint of the TYPES 2000 paper, Lemma 5 (pp. 11-12), read on the
    rendered pages, their (3) and (4).

    Contents:
    1. A root from values tending to zero
    2. The roots of the bounds
    3. The sequence

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations RangeSum CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Polynomial PolyEval PolyDegree
  PolyTranslate.
From Quince.Analysis Require Import Sequences Complex ComplexModulus ComplexCauchy.
From Quince.Complex Require Import CLimit KneserTop.
Local Open Scope hierarchy_scope.

(** * 1. A root from values tending to zero *)

Lemma root_of_limit `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (u : nat -> C) (L : C) (a : nat -> R) (c : R)
  (hu : C_cv u L) (hf : C_continuous_at f L) (ha : Un_cv a 0) (hc : 0 < c)
  (h : forall i, Cmod (f (u i)) < a i * c)
  : f L = 0.
Proof.
  destruct (dec_paths (f L) 0) as [e | ne]; [exact e | apply Empty_rec].
  pose proof (Cmod_pos _ ne) as he.
  assert (h0 : 0 < Cmod (f L) / 2) by linarith.
  assert (hs : Cmod (f L) / 2 / c * c = Cmod (f L) / 2).
  { assert (e : Cmod (f L) / 2 / c * c = Cmod (f L) / 2 * (c / c)) by cring_paths.
    rewrite e, (Rinv_l _ (Rlt_neq _ hc)), Rmult_1_r. reflexivity. }
  pose proof (Rdiv_pos _ _ h0 hc) as hd.
  pose proof (hf _ h0) as A. pose proof (ha _ hd) as B.
  strip_truncations.
  destruct A as [d [d0 A]].
  pose proof (hu d d0) as D. strip_truncations.
  destruct D as [N1 D]. destruct B as [N2 B].
  pose proof (D (N1 + N2)%nat (leq_add_r _ _)) as D1.
  pose proof (B (N1 + N2)%nat (leq_add_l _ _)) as B1.
  pose proof (h (N1 + N2)%nat) as H1.
  set (n := (N1 + N2)%nat) in *.
  pose proof (Rle_abs (a n)) as B2.
  assert (B3 : a n < Cmod (f L) / 2 / c).
  { assert (e : a n - 0 = a n) by cring_paths.
    unfold Rdist in B1. rewrite e in B1. linarith. }
  pose proof (Rmult_lt_compat_r _ _ _ hc B3) as B4.
  rewrite hs in B4.
  assert (T : Cmod (f L) ≤ Cmod (f (u n)) + Cmod (f (u n) + - f L)).
  { pose proof (Cmod_triangle (f (u n)) (- (f (u n) + - f L))) as K.
    assert (e : f (u n) + - (f (u n) + - f L) = f L) by cring_paths.
    rewrite e, Cmod_neg in K. exact K. }
  destruct (dec_paths (u n) L) as [e | ne'].
  - rewrite e in H1. linarith.
  - pose proof (A (u n) ne' D1). linarith.
Qed.

(** * 2. The roots of the bounds *)

Lemma root_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (x g r q c : R) (i n : nat) (hg : 0 < g) (hr : 0 < r)
  (eg : pow g (S n) = c) (er : pow r (S n) = q) (hx : pow x (S n) < pow q i * c) (x0 : 0 ≤ x)
  : x ≤ g * pow r i.
Proof.
  destruct (Rle_lt_dec x (g * pow r i)) as [l | l]; [exact l | apply Empty_rec].
  pose proof (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hg (pow_lt r i hr))) as P0.
  pose proof (pow_lt_base _ _ n P0 l) as K.
  rewrite pow_mult_distrib, eg in K.
  assert (E : pow (pow r i) (S n) = pow q i).
  { rewrite <- er, <- !pow_mult, nat_mul_comm. reflexivity. }
  rewrite E in K.
  assert (e : c * pow q i = pow q i * c) by cring_paths.
  rewrite e in K. linarith.
Qed.

Lemma root_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence}
    (r q : R) (n : nat) (er : pow r (S n) = q) (q1 : q < 1) : r < 1.
Proof.
  destruct (Rle_lt_dec 1 r) as [l | l]; [apply Empty_rec | exact l].
  pose proof (pow_R1_Rle r (S n) l) as K.
  rewrite er in K. linarith.
Qed.

(** * 3. The sequence *)

Section Seq.

  Context `{Funext}.

  Definition kneser_point `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (q : R) (c : R) (i : nat) : Type
    := {w : C & Cmod (eval P w) < pow q i * c}.

  Lemma kneser_seq_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (P : poly (R := C)) (hP : IsMonicDeg P (S n)) (q : R)
      (K : forall (F : poly (R := C)), IsMonicDeg F (S n) -> forall c : R, Cmod (eval F 0) < c
      -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval F z) < q * c)%hierarchy)%type})
      (c : R) (i : nat) (s : kneser_point P q c i)
    : {s' : kneser_point P q c (S i) & pow (Cmod (s'.1 + - s.1)) (S n) < pow q i * c}.
  Proof.
    destruct s as [w hw].
    assert (h0 : Cmod (eval (ptranslate w P) 0) < pow q i * c).
    { rewrite eval_ptranslate.
      assert (e : (0 : C) + w = w) by cring_paths.
      rewrite e. exact hw. }
    destruct (K _ (ismonicdeg_ptranslate w P _ hP) _ h0) as [y [h1 h2]].
    rewrite eval_ptranslate in h2.
    assert (h3 : Cmod (eval P (y + w)) < pow q (S i) * c).
    { assert (e : pow q (S i) * c = q * (pow q i * c)).
      { rewrite pow_S. cring_paths. }
      rewrite e. exact h2. }
    refine ((y + w; h3); _).
    assert (e : y + w + - w = y) by cring_paths.
    cbn. rewrite e. exact h1.
  Qed.

  Lemma kneser_point_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (q : R) (c : R) (hc : Cmod (eval P 0) < c)
      : Cmod (eval P 0) < pow q O * c.
  Proof. rewrite pow_0, Rmult_1_l. exact hc. Qed.

  Fixpoint kneser_seq `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (P : poly (R := C)) (hP : IsMonicDeg P (S n)) (q : R)
      (K : forall (F : poly (R := C)), IsMonicDeg F (S n) -> forall c : R, Cmod (eval F 0) < c
      -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval F z) < q * c)%hierarchy)%type})
      (c : R) (hc : Cmod (eval P 0) < c) (i : nat) : kneser_point P q c i
    := match i with
       | O => exist (fun w => Cmod (eval P w) < pow q O * c) 0 (kneser_point_0 P q c hc)
       | S j => (kneser_seq_step n P hP q K c j (kneser_seq n P hP q K c hc j)).1
       end.

  Example kneser_seq_0 `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (P : poly (R := C)) (hP : IsMonicDeg P (S n)) (q : R)
      (K : forall (F : poly (R := C)), IsMonicDeg F (S n) -> forall c : R, Cmod (eval F 0) < c
      -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval F z) < q * c)%hierarchy)%type})
      (c : R) (hc : Cmod (eval P 0) < c) : (kneser_seq n P hP q K c hc O).1 = 0 := idpath.

  Lemma kneser_seq_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (P : poly (R := C)) (hP : IsMonicDeg P (S n)) (q : R)
      (K : forall (F : poly (R := C)), IsMonicDeg F (S n) -> forall c : R, Cmod (eval F 0) < c
      -> {z : C & ((pow (Cmod z) (S n) < c) * (Cmod (eval F z) < q * c)%hierarchy)%type})
      (c : R) (hc : Cmod (eval P 0) < c) (k : nat)
    : sum_range (fun i => (kneser_seq n P hP q K c hc (S i)).1 + - (kneser_seq n P hP q K c hc i).1) k = (kneser_seq n P hP q K c hc k).1.
  Proof.
    induction k as [| k IH].
    - reflexivity.
    - change (sum_range (fun i => (kneser_seq n P hP q K c hc (S i)).1 + - (kneser_seq n P hP q K c hc i).1) k
        + ((kneser_seq n P hP q K c hc (S k)).1 + - (kneser_seq n P hP q K c hc k).1) = (kneser_seq n P hP q K c hc (S k)).1).
      rewrite IH. cring_paths.
  Qed.

End Seq.
