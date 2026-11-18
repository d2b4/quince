(** Darboux sums under the operations the integral respects: a lower
    sum of [f] is one of any [g] above [f] on the interval, and an
    upper sum of [g] one of any [f] below; negation exchanges lower and
    upper sums; a non-negative scalar multiplies them; sums on
    adjacent intervals concatenate; and a lower sum splits exactly at
    any point of its interval, as an upper sum does in
    Analysis/DarbouxSums.

    Original; nothing is copied.

    Contents:
    1. Pointwise order
    2. Negation and non-negative scalars
    3. Concatenation and splitting

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import DarbouxSums.
Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Pointwise order *)

Lemma lower_sum_mono (f g : R -> R) (a b s : R) : (forall y, a ≤ y -> y ≤ b -> f y ≤ g y)
  -> lower_sum f a b s -> lower_sum g a b s.
Proof.
  intros hfg h. revert hfg. induction h as [a | a c b m s ac hm h IH]; intro hfg.
  - exact (lower_nil a).
  - pose proof (lower_sum_le _ _ _ _ h) as cb.
    refine (lower_cons a c b m s ac (fun y h1 h2 => Rle_trans _ _ _ (hm y h1 h2) _) _).
    + exact (hfg y h1 (Rle_trans _ _ _ h2 cb)).
    + exact (IH (fun y h1 h2 => hfg y (Rle_trans _ _ _ ac h1) h2)).
Qed.

Lemma upper_sum_mono (f g : R -> R) (a b S : R) : (forall y, a ≤ y -> y ≤ b -> f y ≤ g y)
  -> upper_sum g a b S -> upper_sum f a b S.
Proof.
  intros hfg h. revert hfg. induction h as [a | a c b M S ac hM h IH]; intro hfg.
  - exact (upper_nil a).
  - pose proof (upper_sum_le _ _ _ _ h) as cb.
    refine (upper_cons a c b M S ac (fun y h1 h2 => Rle_trans _ _ _ _ (hM y h1 h2)) _).
    + exact (hfg y h1 (Rle_trans _ _ _ h2 cb)).
    + exact (IH (fun y h1 h2 => hfg y (Rle_trans _ _ _ ac h1) h2)).
Qed.

Lemma lower_sum_ext (f g : R -> R) (a b s : R) : (forall y, f y = g y)
  -> lower_sum f a b s -> lower_sum g a b s.
Proof. intro p. exact (lower_sum_mono f g a b s (fun y _ _ => inr (p y))). Qed.

Lemma upper_sum_ext (f g : R -> R) (a b S : R) : (forall y, f y = g y)
  -> upper_sum f a b S -> upper_sum g a b S.
Proof. intro p. exact (upper_sum_mono g f a b S (fun y _ _ => inr (p y)^)). Qed.

(** * 2. Negation and non-negative scalars *)

Lemma lower_sum_opp (f : R -> R) (a b s : R)
  : lower_sum f a b s -> upper_sum (fun y => - f y) a b (- s).
Proof.
  intro h. induction h as [a | a c b m s ac hm h IH].
  - exact (upper_sum_eq _ _ _ _ _ Ropp_0^ (upper_nil a)).
  - refine (upper_sum_eq _ _ _ _ _ _ (upper_cons a c b (- m) (- s) ac
              (fun y h1 h2 => Ropp_le_contravar _ _ (hm y h1 h2)) IH)).
    cring_paths.
Qed.

Lemma upper_sum_opp (f : R -> R) (a b S : R)
  : upper_sum f a b S -> lower_sum (fun y => - f y) a b (- S).
Proof.
  intro h. induction h as [a | a c b M S ac hM h IH].
  - exact (lower_sum_eq _ _ _ _ _ Ropp_0^ (lower_nil a)).
  - refine (lower_sum_eq _ _ _ _ _ _ (lower_cons a c b (- M) (- S) ac
              (fun y h1 h2 => Ropp_le_contravar _ _ (hM y h1 h2)) IH)).
    cring_paths.
Qed.

Lemma lower_sum_scal (k : R) (f : R -> R) (a b s : R) : 0 ≤ k
  -> lower_sum f a b s -> lower_sum (fun y => k * f y) a b (k * s).
Proof.
  intros hk h. induction h as [a | a c b m s ac hm h IH].
  - refine (lower_sum_eq _ _ _ 0 _ _ (lower_nil a)). cring_paths.
  - refine (lower_sum_eq _ _ _ _ _ _ (lower_cons a c b (k * m) (k * s) ac
              (fun y h1 h2 => Rmult_le_compat_l _ _ _ hk (hm y h1 h2)) IH)).
    cring_paths.
Qed.

Lemma upper_sum_scal (k : R) (f : R -> R) (a b S : R) : 0 ≤ k
  -> upper_sum f a b S -> upper_sum (fun y => k * f y) a b (k * S).
Proof.
  intros hk h. induction h as [a | a c b M S ac hM h IH].
  - refine (upper_sum_eq _ _ _ 0 _ _ (upper_nil a)). cring_paths.
  - refine (upper_sum_eq _ _ _ _ _ _ (upper_cons a c b (k * M) (k * S) ac
              (fun y h1 h2 => Rmult_le_compat_l _ _ _ hk (hM y h1 h2)) IH)).
    cring_paths.
Qed.

(** * 3. Concatenation and splitting *)

Lemma lower_sum_concat (f : R -> R) (a c b s t : R)
  : lower_sum f a c s -> lower_sum f c b t -> lower_sum f a b (s + t).
Proof.
  intros h1 h2. revert h2. induction h1 as [a | a v c m s av hm h IH]; intro h2.
  - exact (lower_sum_eq _ _ _ _ _ (Rplus_0_l t)^ h2).
  - refine (lower_sum_eq _ _ _ _ _ _ (lower_cons a v b m (s + t) av hm (IH h2))). cring_paths.
Qed.

Lemma upper_sum_concat (f : R -> R) (a c b S T : R)
  : upper_sum f a c S -> upper_sum f c b T -> upper_sum f a b (S + T).
Proof.
  intros h1 h2. revert h2. induction h1 as [a | a v c M S av hM h IH]; intro h2.
  - exact (upper_sum_eq _ _ _ _ _ (Rplus_0_l T)^ h2).
  - refine (upper_sum_eq _ _ _ _ _ _ (upper_cons a v b M (S + T) av hM (IH h2))). cring_paths.
Qed.

Lemma lower_sum_split (f : R -> R) (a b s c : R) : lower_sum f a b s -> a ≤ c -> c ≤ b
  -> {s1 : R & {s2 : R & prod (prod (lower_sum f a c s1) (lower_sum f c b s2)) (s = s1 + s2)}}.
Proof.
  intro h. induction h as [a | a v b m s av hm h IH]; intros ac cb.
  - exists 0, 0. rewrite (Rle_antisym _ _ ac cb).
    refine (lower_nil c, lower_nil c, _). cring_paths.
  - destruct (Rle_lt_dec c v) as [cv | vc].
    + exists (m * (c - a)), (m * (v - c) + s).
      refine (lower_sum_one f a c m ac (fun y h1 h2 => hm y h1 (Rle_trans _ _ _ h2 cv)),
              lower_cons c v b m s cv (fun y h1 h2 => hm y (Rle_trans _ _ _ ac h1) h2) h, _).
      cring_paths.
    + destruct (IH (Rlt_le_incl _ _ vc) cb) as [s1 [s2 [[h1 h2] p]]].
      exists (m * (v - a) + s1), s2.
      refine (lower_cons a v c m s1 av hm h1, h2, _).
      rewrite p. cring_paths.
Qed.

Example lower_sum_concat_const (c : R)
  : lower_sum (fun _ => c) 0 2 (c * (1 - 0) + c * (2 - 1)).
Proof.
  pose proof (Rlt_le_incl _ _ Rlt_0_1) as h01.
  refine (lower_sum_concat _ 0 1 2 _ _ (lower_sum_const c 0 1 h01) (lower_sum_const c 1 2 _)).
  exact (Rle_plus_nonneg 1 1 h01).
Qed.

End Classical.
