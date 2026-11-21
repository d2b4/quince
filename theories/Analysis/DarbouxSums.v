(** Lower and upper Darboux sums: [lower_sum f a b s] records a
    partition of [a, b] into pieces [[a, c]], each with a constant [m]
    below [f] on it, whose weighted sum [m (c - a) + ...] is [s];
    [upper_sum] is the same with constants above [f]. The constants
    need not be the infimum and supremum, so no supremum on a piece is
    taken. An upper sum splits exactly at any point of its interval,
    and from that every lower sum is below every upper sum, by
    induction on the lower sum, with no common refinement.

    Original. The Darboux sums of the textbook theory, in an inductive
    form; nothing is copied.

    Contents:
    1. Lower and upper sums
    2. Constants, bounds and degenerate intervals
    3. Splitting an upper sum
    4. Lower sums are below upper sums

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
Local Open Scope hierarchy_scope.

(** * 1. Lower and upper sums *)

Inductive lower_sum (f : R -> R) : R -> R -> R -> Type :=
| lower_nil (a : R) : lower_sum f a a 0
| lower_cons (a c b m s : R) : a ≤ c -> (forall y, a ≤ y -> y ≤ c -> m ≤ f y)
    -> lower_sum f c b s -> lower_sum f a b (m * (c - a) + s).

Inductive upper_sum (f : R -> R) : R -> R -> R -> Type :=
| upper_nil (a : R) : upper_sum f a a 0
| upper_cons (a c b M S : R) : a ≤ c -> (forall y, a ≤ y -> y ≤ c -> f y ≤ M)
    -> upper_sum f c b S -> upper_sum f a b (M * (c - a) + S).

Arguments lower_nil {f} a.
Arguments lower_cons {f} a c b m s _ _ _.
Arguments upper_nil {f} a.
Arguments upper_cons {f} a c b M S _ _ _.

Lemma lower_sum_eq (f : R -> R) (a b s s' : R) : s = s' -> lower_sum f a b s -> lower_sum f a b s'.
Proof. intro p. exact (transport (lower_sum f a b) p). Qed.

Lemma upper_sum_eq (f : R -> R) (a b S S' : R) : S = S' -> upper_sum f a b S -> upper_sum f a b S'.
Proof. intro p. exact (transport (upper_sum f a b) p). Qed.

Lemma lower_sum_le (f : R -> R) (a b s : R) : lower_sum f a b s -> a ≤ b.
Proof.
  intro h. induction h as [a | a c b m s ac _ _ IH]; [exact (Rle_refl a) |].
  exact (Rle_trans _ _ _ ac IH).
Qed.

Lemma upper_sum_le (f : R -> R) (a b S : R) : upper_sum f a b S -> a ≤ b.
Proof.
  intro h. induction h as [a | a c b M S ac _ _ IH]; [exact (Rle_refl a) |].
  exact (Rle_trans _ _ _ ac IH).
Qed.

(** * 2. Constants, bounds and degenerate intervals *)

(** One piece with constant [m]. *)
Lemma lower_sum_one `{ua : Univalence}
  (f : R -> R) (a b m : R) : a ≤ b -> (forall y, a ≤ y -> y ≤ b -> m ≤ f y)
  -> lower_sum f a b (m * (b - a)).
Proof.
  intros hab hm. refine (lower_sum_eq _ _ _ _ _ _ (lower_cons a b b m 0 hab hm (lower_nil b))).
  cring_paths.
Qed.

Lemma upper_sum_one `{ua : Univalence}
  (f : R -> R) (a b M : R) : a ≤ b -> (forall y, a ≤ y -> y ≤ b -> f y ≤ M)
  -> upper_sum f a b (M * (b - a)).
Proof.
  intros hab hM. refine (upper_sum_eq _ _ _ _ _ _ (upper_cons a b b M 0 hab hM (upper_nil b))).
  cring_paths.
Qed.

Example lower_sum_const `{ua : Univalence}
  (c a b : R) (hab : a ≤ b) : lower_sum (fun _ => c) a b (c * (b - a))
  := lower_sum_one _ a b c hab (fun _ _ _ => Rle_refl c).

(** An upper sum on [[a, c]] is at least [m (c - a)] for [m] below [f]. *)
Lemma upper_sum_ge_const `{ua : Univalence} (f : R -> R) (a c S m : R) : upper_sum f a c S
  -> (forall y, a ≤ y -> y ≤ c -> m ≤ f y) -> m * (c - a) ≤ S.
Proof.
  intro h. induction h as [a | a v c M S av hM h IH]; intro hm.
  - right. cring_paths.
  - pose proof (upper_sum_le _ _ _ _ h) as vc.
    pose proof (Rle_trans _ _ _ (hm a (Rle_refl a) (Rle_trans _ _ _ av vc))
                  (hM a (Rle_refl a) av)) as mM.
    assert (va : 0 ≤ v - a).
    { refine (Rle_rewrite_l (x := a - a) _ (Rplus_le_compat_r _ _ _ av)). cring_paths. }
    refine (Rle_rewrite_l (x := m * (v - a) + m * (c - v)) _ _); [cring_paths |].
    refine (Rplus_le_compat _ _ _ _ (Rmult_le_compat_r _ _ _ va mM) _).
    exact (IH (fun y h1 h2 => hm y (Rle_trans _ _ _ av h1) h2)).
Qed.

Lemma upper_sum_nonneg_degenerate `{ua : Univalence}
  (f : R -> R) (a S : R) : upper_sum f a a S -> 0 ≤ S.
Proof.
  intro h. refine (Rle_rewrite_l (x := f a * (a - a)) _ (upper_sum_ge_const f a a S (f a) h _)).
  - cring_paths.
  - intros y h1 h2. rewrite (Rle_antisym _ _ h2 h1). exact (Rle_refl _).
Qed.

(** A lower sum bounds the function below on its interval, and an upper
    sum bounds it above. *)
Lemma lower_sum_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b s : R) (hs : lower_sum f a b s)
  : {m : R & forall y, a ≤ y -> y ≤ b -> m ≤ f y}.
Proof.
  induction hs as [a | a c b m s hac hm hs [m' IH]].
  - exists (f a). intros y p q. rewrite (Rle_antisym _ _ q p). exact (Rle_refl _).
  - destruct (Rle_lt_dec m m') as [l | l]; [exists m | exists m']; intros y p q;
      destruct (Rle_lt_dec y c) as [yc | cy].
    + exact (hm y p yc).
    + exact (Rle_trans _ _ _ l (IH y (Rlt_le_incl _ _ cy) q)).
    + exact (Rle_trans _ _ _ (Rlt_le_incl _ _ l) (hm y p yc)).
    + exact (IH y (Rlt_le_incl _ _ cy) q).
Qed.

Lemma upper_sum_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b S : R) (hS : upper_sum f a b S)
  : {M : R & forall y, a ≤ y -> y ≤ b -> f y ≤ M}.
Proof.
  induction hS as [a | a c b M S hac hM hS [M' IH]].
  - exists (f a). intros y p q. rewrite (Rle_antisym _ _ q p). exact (Rle_refl _).
  - destruct (Rle_lt_dec M M') as [l | l]; [exists M' | exists M]; intros y p q;
      destruct (Rle_lt_dec y c) as [yc | cy].
    + exact (Rle_trans _ _ _ (hM y p yc) l).
    + exact (IH y (Rlt_le_incl _ _ cy) q).
    + exact (hM y p yc).
    + exact (Rle_trans _ _ _ (IH y (Rlt_le_incl _ _ cy) q) (Rlt_le_incl _ _ l)).
Qed.

(** * 3. Splitting an upper sum *)

Lemma upper_sum_split `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b S c : R) : upper_sum f a b S -> a ≤ c -> c ≤ b
  -> {S1 : R & {S2 : R & prod (prod (upper_sum f a c S1) (upper_sum f c b S2)) (S = S1 + S2)}}.
Proof.
  intro h. induction h as [a | a v b M S av hM h IH]; intros ac cb.
  - exists 0, 0. rewrite (Rle_antisym _ _ ac cb).
    refine (upper_nil c, upper_nil c, _). cring_paths.
  - destruct (Rle_lt_dec c v) as [cv | vc].
    + exists (M * (c - a)), (M * (v - c) + S).
      refine (upper_sum_one f a c M ac (fun y h1 h2 => hM y h1 (Rle_trans _ _ _ h2 cv)),
              upper_cons c v b M S cv (fun y h1 h2 => hM y (Rle_trans _ _ _ ac h1) h2) h, _).
      cring_paths.
    + destruct (IH (Rlt_le_incl _ _ vc) cb) as [S1 [S2 [[h1 h2] p]]].
      exists (M * (v - a) + S1), S2.
      refine (upper_cons a v c M S1 av hM h1, h2, _).
      rewrite p. cring_paths.
Qed.

(** * 4. Lower sums are below upper sums *)

Theorem lower_le_upper `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a b s S : R)
  : lower_sum f a b s -> upper_sum f a b S -> s ≤ S.
Proof.
  intro h. revert S. induction h as [a | a c b m s ac hm h IH]; intros S hS.
  - exact (upper_sum_nonneg_degenerate f a S hS).
  - destruct (upper_sum_split f a b S c hS ac (lower_sum_le _ _ _ _ h)) as [S1 [S2 [[h1 h2] p]]].
    refine (Rle_rewrite_r p^ (Rplus_le_compat _ _ _ _ _ (IH S2 h2))).
    exact (upper_sum_ge_const f a c S1 m h1 hm).
Qed.

Example lower_le_upper_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c a b : R) (hab : a ≤ b) : c * (b - a) ≤ c * (b - a)
  := lower_le_upper (fun _ => c) a b _ _ (lower_sum_const c a b hab)
       (upper_sum_one _ a b c hab (fun _ _ _ => Rle_refl c)).
