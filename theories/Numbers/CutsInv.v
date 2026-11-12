(** The reciprocal of a positive Dedekind cut. For [x] above zero, a
    rational [q] is a lower bound of [1 / x] when merely [q ≤ 0] or
    [q b < 1] for some upper bound [b] of [x], and [r] is an upper
    bound when [r] is positive and [r a > 1] for some positive lower
    bound [a] of [x]. Locatedness reduces to locatedness of [x] at the
    reciprocals [1 / r < 1 / q].

    Original. The cut is the reciprocal the HoTT Book defines for
    [x > 0] in its proof of Theorem 11.2.4 (first edition, p. 380),
    restated: the Book's lower cut [(q > 0) ⇒ ∃ r, U_x(r) ∧ q r < 1] is
    here the disjunction [q ≤ 0] or [q b < 1], equivalent since the
    order of the rationals is decidable, and its upper cut's lower
    bound is here asked to be positive, which [r > 0] and [r a > 1]
    force. Only the positive case is here; the negative case and the
    theorem are CutsConstructiveField's. Cited for the definition only;
    the proofs are written fresh.

    Contents:
    1. Reciprocals on the rationals
    2. Bounds of a positive cut
    3. The reciprocal cut

    Layer: Numbers.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsOrder
 RationalsOrderedField RationalsTactic RationalsMinMax Linarith Cuts CutsAdd CutsOrder.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Reciprocals on the rationals *)

Lemma Q_Qneq_of_pos (b : Q) : 0 < b -> Logic.not (Qeq b 0).
Proof. intros p h. exact (match Q_pos_ne_zero b p (Qeq_paths _ _ h) with end). Qed.

Lemma Q_inv_mult_cancel (b : Q) : 0 < b -> / b * b = 1.
Proof. intro p. apply Qeq_paths. field. exact (Q_Qneq_of_pos b p). Qed.

Lemma Q_mult_lt_one_of_inv (q b : Q) : 0 < b -> q < / b -> q * b < 1.
Proof. intros p h. exact (Q_lt_rewrite_r (Q_inv_mult_cancel b p) (Q_mult_lt_r b q (/ b) p h)). Qed.

Lemma Q_lt_inv_of_mult (q b : Q) : 0 < b -> q * b < 1 -> q < / b.
Proof.
  intros p h. pose proof (Q_mult_lt_r (/ b) _ _ (Q_inv_pos b p) h) as h'.
  refine (Q_lt_rewrite_l _ (Q_lt_rewrite_r (Q_mult_1_l (/ b)) h')).
  apply Qeq_paths. field. exact (Q_Qneq_of_pos b p).
Qed.

Lemma Q_gt_one_of_inv (r a : Q) : 0 < a -> / a < r -> 1 < r * a.
Proof. intros p h. exact (Q_lt_rewrite_l (Q_inv_mult_cancel a p) (Q_mult_lt_r a _ r p h)). Qed.

Lemma Q_inv_lt_of_gt_one (r a : Q) : 0 < a -> 1 < r * a -> / a < r.
Proof.
  intros p h. pose proof (Q_mult_lt_r (/ a) _ _ (Q_inv_pos a p) h) as h'.
  refine (Q_lt_rewrite_l (Q_mult_1_l (/ a)) (Q_lt_rewrite_r _ h')).
  apply Qeq_paths. field. exact (Q_Qneq_of_pos a p).
Qed.

Lemma Q_inv_lt_inv (q r : Q) : 0 < q -> q < r -> / r < / q.
Proof.
  intros pq h. pose proof (Q_lt_trans _ _ _ pq h) as pr.
  pose proof (strict_ordered_ring_mult_pos _ _ (Q_inv_pos q pq) (Q_inv_pos r pr)) as pqr.
  refine (Q_lt_rewrite_l _ (Q_lt_rewrite_r _ (Q_mult_lt_r _ q r pqr h)));
    apply Qeq_paths; field; split; apply Q_Qneq_of_pos; assumption.
Qed.

(** * 2. Bounds of a positive cut *)

Section Positive.

  Context (x : Cut) (px : cut_lt cut_zero x).

  Lemma pos_upper (b : Q) : upper x b -> 0 < b.
  Proof.
    intro u. refine (Trunc_rec _ px). intros [q [uq lq]].
    exact (Q_lt_trans 0 q b uq (lower_lt_upper x q b lq u)).
  Qed.

  Lemma pos_lower : merely {a : Q & prod (lower x a) (0 < a)}.
  Proof. refine (Trunc_functor (-1) _ px). intros [q [uq lq]]. exact (q; (lq, uq)). Qed.

  (** * 3. The reciprocal cut *)

  Definition inv_lower (q : Q) : HProp
    := Build_HProp (merely ((q ≤ 0) + {b : Q & prod (upper x b) (q * b < 1)})).

  Definition inv_upper (r : Q) : HProp
    := Build_HProp (merely (prod (0 < r) {a : Q & prod (prod (lower x a) (0 < a)) (1 < r * a)})).

  Definition cut_inv_pos : Cut.
  Proof.
    snapply (Build_Cut inv_lower inv_upper).
    - exact (tr (0; tr (inl (Q_le_refl 0)))).
    - refine (Trunc_functor (-1) _ pos_lower). intros [a [la pa]].
      pose proof (Q_inv_pos a pa) as ia.
      assert (ia1 : / a < / a + 1) by linarith. assert (ia0 : 0 < / a + 1) by linarith.
      exists (/ a + 1). exact (tr (ia0, (a; ((la, pa), Q_gt_one_of_inv _ a pa ia1)))).
    - intro q. split.
      + intro h. refine (Trunc_rec _ h). intros [n | [b [ub m]]].
        * refine (Trunc_functor (-1) _ (cut_upper_inhabited x)). intros [b ub].
          pose proof (pos_upper b ub) as pb.
          assert (b1 : b < b + 1) by linarith. assert (pb1 : 0 < b + 1) by linarith.
          exists (/ (b + 1)). split.
          { exact (Q_le_lt_trans _ _ _ n (Q_inv_pos _ pb1)). }
          { exact (tr (inr (b; (ub, Q_mult_lt_one_of_inv _ b pb
                       (Q_inv_lt_inv _ _ pb b1))))). }
        * pose proof (pos_upper b ub) as pb.
          pose proof (Q_lt_inv_of_mult q b pb m) as qi.
          apply tr. exists (Q_mid q (/ b)). split.
          { exact (Q_mid_lt_l _ _ qi). }
          { exact (tr (inr (b; (ub, Q_mult_lt_one_of_inv _ b pb (Q_mid_lt_r _ _ qi))))). }
      + intro h. refine (Trunc_rec _ h). intros [r [p h']].
        refine (Trunc_functor (-1) _ h'). intros [n | [b [ub m]]].
        * left. exact (Q_lt_le _ _ (Q_lt_le_trans _ _ _ p n)).
        * right. exact (b; (ub, Q_lt_trans _ _ _ (Q_mult_lt_r b q r (pos_upper b ub) p) m)).
    - intro r. split.
      + intro h. refine (Trunc_rec _ h). intros [pr [a [[la pa] m]]].
        pose proof (Q_inv_lt_of_gt_one r a pa m) as ar.
        apply tr. exists (Q_mid (/ a) r). split.
        { exact (Q_mid_lt_r _ _ ar). }
        { refine (tr (Q_lt_trans _ _ _ (Q_inv_pos a pa) (Q_mid_lt_l _ _ ar), (a; ((la, pa), _)))).
          exact (Q_gt_one_of_inv _ a pa (Q_mid_lt_l _ _ ar)). }
      + intro h. refine (Trunc_rec _ h). intros [q [p h']].
        refine (Trunc_functor (-1) _ h'). intros [pq [a [[la pa] m]]].
        exact (Q_lt_trans _ _ _ pq p, (a; ((la, pa), Q_lt_trans _ _ _ m (Q_mult_lt_r a q r pa p)))).
    - intros q hl hu. refine (Trunc_rec _ hu). intros [pq [a [[la pa] m]]].
      refine (Trunc_rec _ hl). intros [n | [b [ub m']]].
      + exact (Q_lt_not_le _ _ pq n).
      + pose proof (Q_mult_lt_l q a b pq (lower_lt_upper x a b la ub)) as k.
        exact (Q_lt_irrefl 1 (Q_lt_trans _ _ _ (Q_lt_trans _ _ _ m k) m')).
    - intros q r p. destruct (Q_le_lt_dec q 0) as [n | pq].
      + exact (tr (inl (tr (inl n)))).
      + pose proof (Q_lt_trans _ _ _ pq p) as pr.
        refine (Trunc_rec _ (cut_located x (/ r) (/ q) (Q_inv_lt_inv q r pq p))).
        intros [l | u].
        * refine (Trunc_functor (-1) _ (fst (cut_lower_rounded x (/ r)) l)). intros [a [ra la]].
          pose proof (Q_lt_trans _ _ _ (Q_inv_pos r pr) ra) as pa.
          right. exact (tr (pr, (a; ((la, pa), Q_lt_rewrite_r (Q_mult_comm a r) (Q_gt_one_of_inv a r pr ra))))).
        * refine (Trunc_functor (-1) _ (fst (cut_upper_rounded x (/ q)) u)). intros [b [bq ub]].
          left. refine (tr (inr (b; (ub, Q_lt_rewrite_r _ (Q_mult_lt_l q b (/ q) pq bq))))).
          apply Qeq_paths. field. exact (Q_Qneq_of_pos q pq).
  Defined. (* data: its value is computed with *)

  Example cut_inv_pos_lower_zero : lower cut_inv_pos 0 := tr (inl (Q_le_refl 0)).

End Positive.
