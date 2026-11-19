(** The fundamental theorem of algebra as a value, with no [ExcludedMiddle] while [R]
    is [Reals/Axioms]: a monic
    polynomial of positive degree has a root ([fta_monic]), so does a polynomial with a
    nonzero top coefficient ([fta]), and so does one with any nonzero coefficient past
    the constant ([fta_nonconstant]).

    Original, following H. Geuvers, F. Wiedijk and J. Zwanenburg, "A Constructive
    Proof of the Fundamental Theorem of Algebra without Using the Rationals",
    authors' preprint of the TYPES 2000 paper, Lemma 5 (pp. 11-12) and Theorem 1
    (pp. 12-13), read on the rendered pages. As in their Lemma 5, the Kneser Lemma applied to the
    translates of [f] gives [|f (z i)| < q ^ i * c] and
    [|z (i + 1) - z i| ^ n < q ^ i * c], and the limit of [z] is a root. Where they
    bound the differences of [z] directly, here their moduli are compared with a
    geometric series, and [C_sum_cv_abs] gives the limit. Their Theorem 1 goes through
    their Lemma 6, reversal and an induction on length, since they cannot know that the
    top coefficient is apart from zero. Here paths in [C] are decidable, so the top
    nonzero coefficient is found and divided out, and that coefficient is unique, so a
    mere bound on the degree is enough for a value. That decision, like [Rle_lt_dec] in
    [KneserSeq], is free only while [R] is [Reals/Axioms]; on the cuts it comes from
    [R_archimedean_field], which takes [ExcludedMiddle]. There [fta] still gives a root
    as a value, where [CFta.fta_estimate] gives one merely, but no longer without
    [ExcludedMiddle]; that needs the apartness form of their Theorem 1.

    Contents:
    1. The monic case
    2. The general case

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Ring DecField CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Polynomial PolyRing PolyEval PolyDegree
  PolyRoots.
From Quince.Analysis Require Import Sequences Series AbsoluteSeries PowLimit Complex
  ComplexModulus ComplexSeries.
From Quince.Complex Require Import CDerivative CDerivativeRational KneserTop Kneser KneserSeq.
Local Open Scope hierarchy_scope.

Section Fta.

  Context `{Funext}.

  (** * 1. The monic case *)

  (** GWZ's Lemma 5. *)
  Theorem fta_monic `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (n : nat) (hP : IsMonicDeg P (S n))
    : {z : C & eval P z = 0}.
  Proof.
    destruct (kneser_lemma n) as [q [[q0 q1] K]].
    assert (hc : Cmod (eval P 0) < Cmod (eval P 0) + 1) by linarith.
    set (c := Cmod (eval P 0) + 1) in hc.
    assert (c0 : 0 < c) by (pose proof (Cmod_nonneg (eval P 0)); unfold c; linarith).
    set (s := kneser_seq n P hP q K c hc).
    pose (y := fun i => (s (S i)).1 + - (s i).1).
    assert (hy : forall i, pow (Cmod (y i)) (S n) < pow q i * c).
    { exact (fun i => (kneser_seq_step n P hP q K c i (s i)).2). }
    destruct (R_pos_root n q q0) as [r [r0 er]].
    destruct (R_pos_root n c c0) as [g [g0 eg]].
    pose proof (root_lt_1 r q n er q1) as r1.
    assert (ar : Rabs r < 1) by (rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ r0)); exact r1).
    assert (hb : forall i, Rabs (Cmod (y i)) ≤ g * Rabs (pow r i)).
    { intro i.
      rewrite (Rabs_pos_eq _ (Cmod_nonneg _)), (Rabs_pos_eq _ (Rlt_le_incl _ _ (pow_lt r i r0))).
      exact (root_bound _ g r q c i n g0 r0 eg er (hy i) (Cmod_nonneg _)). }
    destruct (sum_cv_compare (fun i => Cmod (y i)) (fun i => g * Rabs (pow r i)) hb _
      (infinite_sum_scal g _ _ (geometric_abs r ar))) as [t ht].
    destruct (C_sum_cv_abs y t ht) as [L hL].
    refine (L; root_of_limit (eval P) (fun i => (s (S i)).1) L (fun i => pow q (S i)) c _ _ _ c0
      (fun i => (s (S i)).2)).
    - intros eps he. pose proof (hL eps he) as B. strip_truncations.
      destruct B as [N B]. refine (tr (N; fun k l => _)).
      pose proof (B k l) as B1.
      unfold Csum in B1. rewrite (kneser_seq_sum n P hP q K c hc (S k)) in B1. exact B1.
    - exact (C_derivable_continuous _ _ _ (C_derivable_eval P L).2).
    - exact (Un_cv_shift_S _ _ (pow_lt_1_zero_pos q q0 q1)).
  Qed.

  (** * 2. The general case *)

  Theorem fta `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (n : nat) (hd : deg_lt P (S (S n))) (hc : pcoeff P (S n) <> 0)
    : {z : C & eval P z = 0}.
  Proof.
    pose proof (decfield_inv_l _ hc) as I.
    assert (hm : IsMonicDeg (const (/ pcoeff P (S n)) * P) (S n)).
    { rewrite const_mult. refine (_, deg_lt_scalar _ _ _ hd).
      rewrite pcoeff_scalar. exact I. }
    destruct (fta_monic _ n hm) as [z ez].
    refine (z; _).
    rewrite eval_mult, eval_const in ez.
    transitivity (pcoeff P (S n) * (/ pcoeff P (S n) * eval P z)).
    - transitivity ((/ pcoeff P (S n) * pcoeff P (S n)) * eval P z).
      + rewrite I. cring_paths.
      + cring_paths.
    - rewrite ez. cring_paths.
  Qed.

  (** The index of the top nonzero coefficient, past the constant. *)
  Local Definition top_index `{lem : ExcludedMiddle} `{ua : Univalence} (P : poly (R := C)) : Type
    := {m : nat & ((pcoeff P (S m) <> 0) * deg_lt P (S (S m)))%type}.

  Lemma top_index_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (m m' : nat) (h : pcoeff P (S m') <> 0)
    (hd : deg_lt P (S (S m))) : (m' <= m)%nat.
  Proof.
    destruct (leq_dichotomy m' m) as [l | l]; [exact l | apply Empty_rec].
    exact (h (deg_lt_pcoeff _ _ _ hd (leq_succ l))).
  Qed.

  Local Instance ishprop_top_index `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) : IsHProp (top_index P).
  Proof.
    apply hprop_allpath. intros [m [a b]] [m' [a' b']].
    srapply path_sigma_hprop.
    exact (leq_antisym (top_index_le P m' m a b') (top_index_le P m m' a' b)).
  Qed.

  Lemma top_index_search `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (k d : nat) (hk : pcoeff P (S k) <> 0)
    : deg_lt P d -> top_index P.
  Proof.
    induction d as [| d IH]; intro hd.
    - exact (Empty_rec (hk (hd (S k)))).
    - destruct (dec_paths (pcoeff P d) 0) as [e | ne].
      + apply IH. intros [| j].
        * rewrite nat_add_zero_r. exact e.
        * rewrite nat_add_succ_r. exact (hd j).
      + destruct d as [| m].
        * exact (Empty_rec (hk (hd k))).
        * exact (m; (ne, hd)).
  Qed.

  (** GWZ's Theorem 1, with a root as a value: some coefficient past the constant is
      nonzero. *)
  Theorem fta_nonconstant `{lem : ExcludedMiddle} `{ua : Univalence}
      (P : poly (R := C)) (k : nat) (hk : pcoeff P (S k) <> 0)
    : {z : C & eval P z = 0}.
  Proof.
    assert (T : top_index P).
    { pose proof (deg_bound P) as B. strip_truncations.
      exact (top_index_search P k B.1 hk B.2). }
    exact (fta P T.1 (snd T.2) (fst T.2)).
  Qed.

End Fta.

(** The coefficient of [var] at one is one, so [var] is nonconstant. *)
Example fta_nonconstant_var `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} : {z : C & eval var z = 0}
  := fta_nonconstant var O (fun e => Rlt_neq _ Rlt_0_1 (ap Re e)).
