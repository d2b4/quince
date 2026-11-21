(** Cosine sums: a list of pairs [(a, k)] stands for
    [Σ a cos (k y)] ([cosine_sum]). Cosine sums are closed under sums
    ([cosine_sum_app]) and products ([cosine_sum_mult]), by
    [cos u cos v = (cos (u + v) + cos (u - v)) / 2] ([cos_mult_cos]), so
    a polynomial in [cos y] is a cosine sum ([polyfun_cosine_sum]), by
    induction on [IsPolyFun].

    Original; textbook statements. Moved here from
    Statistics/CharFnPolynomial on 2026-11-01 (S22-3).

    Contents:
    1. Cosine sums
    2. Products of cosine sums
    3. Examples

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import TrigSeries TrigIdentities PolyFun.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Cosine sums *)

(** [(a, k) :: l] stands for [a cos (k y) + Σ l]. *)
Fixpoint cosine_sum `{lem : ExcludedMiddle} `{ua : Univalence} (l : list (R * R)) (y : R) : R
  := match l with
     | nil => 0
     | (a, k) :: l' => a * cos (k * y) + cosine_sum l' y
     end.

Lemma cosine_sum_app `{lem : ExcludedMiddle} `{ua : Univalence} (l1 l2 : list (R * R)) (y : R)
  : cosine_sum (l1 ++ l2) y = cosine_sum l1 y + cosine_sum l2 y.
Proof.
  induction l1 as [|[a k] l1 IH]; cbn.
  - cring_paths.
  - rewrite IH. cring_paths.
Qed.

(** Each term of [l] multiplied by [a cos (k y)], as two terms. *)
Fixpoint cos_scale `{lem : ExcludedMiddle} `{ua : Univalence}
  (a k : R) (l : list (R * R)) : list (R * R)
  := match l with
     | nil => nil
     | (a', k') :: l' => (/ 2 * (a * a'), k + k') :: (/ 2 * (a * a'), k - k') :: cos_scale a k l'
     end.

Fixpoint cos_pairs `{lem : ExcludedMiddle} `{ua : Univalence} (l1 l2 : list (R * R)) : list (R * R)
  := match l1 with
     | nil => nil
     | (a, k) :: l1' => cos_scale a k l2 ++ cos_pairs l1' l2
     end.

(** * 2. Products of cosine sums *)

Section Products.

  Lemma cos_mult_cos `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : R) : cos u * cos v = / 2 * cos (u + v) + / 2 * cos (u - v).
  Proof.
    pose proof (snd (sin_cos_plus u v)) as p. pose proof (snd (sin_cos_plus u (- v))) as m.
    rewrite (fst (sin_cos_neg v)), (snd (sin_cos_neg v)) in m.
    change (u - v) with (u + - v). rewrite p, m.
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  Lemma cosine_sum_scale `{lem : ExcludedMiddle} `{ua : Univalence}
    (a k : R) (l : list (R * R)) (y : R)
    : cosine_sum (cos_scale a k l) y = a * cos (k * y) * cosine_sum l y.
  Proof.
    induction l as [|[a' k'] l IH]; cbn.
    - cring_paths.
    - rewrite IH.
      assert (e1 : (k + k') * y = k * y + k' * y) by cring_paths.
      assert (e2 : (k - k') * y = k * y - k' * y) by cring_paths.
      rewrite e1, e2.
      transitivity (a * a' * (cos (k * y) * cos (k' * y)) + a * cos (k * y) * cosine_sum l y).
      + rewrite cos_mult_cos. cring_paths.
      + cring_paths.
  Qed.

  Lemma cosine_sum_mult `{lem : ExcludedMiddle} `{ua : Univalence} (l1 l2 : list (R * R)) (y : R)
    : cosine_sum l1 y * cosine_sum l2 y = cosine_sum (cos_pairs l1 l2) y.
  Proof.
    induction l1 as [|[a k] l1 IH]; cbn.
    - cring_paths.
    - rewrite cosine_sum_app, cosine_sum_scale, <- IH. cring_paths.
  Qed.

  (** A polynomial in [cos y] is a cosine sum. *)
  Lemma polyfun_cosine_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (q : R -> R) (hq : IsPolyFun q)
    : {l : list (R * R) & forall y, q (cos y) = cosine_sum l y}.
  Proof.
    induction hq as [c | | f g _ [l1 e1] _ [l2 e2] | f g _ [l1 e1] _ [l2 e2]].
    - exists ((c, 0) :: nil). intro y. cbn. assert (z : 0 * y = 0) by cring_paths.
      rewrite z, cos_0. cring_paths.
    - exists ((1, 1) :: nil). intro y. cbn. assert (z : 1 * y = y) by cring_paths.
      rewrite z. cring_paths.
    - exists (l1 ++ l2). intro y. rewrite cosine_sum_app, e1, e2. reflexivity.
    - exists (cos_pairs l1 l2). intro y. rewrite <- cosine_sum_mult, e1, e2. reflexivity.
  Qed.

End Products.

(** * 3. Examples *)

(** A one-term cosine sum is its term. *)
Example cosine_sum_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (a k y : R) : cosine_sum ((a, k) :: nil) y = a * cos (k * y) + 0
  := idpath.

(** [cos_scale] makes two terms of each, with the sum and difference
    of the frequencies. *)
Example cos_scale_one `{lem : ExcludedMiddle} `{ua : Univalence} (a k a' k' : R)
  : cos_scale a k ((a', k') :: nil)
    = (/ 2 * (a * a'), k + k') :: (/ 2 * (a * a'), k - k') :: nil
  := idpath.

Example cos_pairs_nil `{lem : ExcludedMiddle} `{ua : Univalence}
  (l : list (R * R)) : cos_pairs nil l = nil := idpath.
