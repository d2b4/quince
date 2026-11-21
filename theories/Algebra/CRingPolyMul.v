(** Products of lists of signed monomials up to [zperm]: [poly_mul] is
    associative and respects permutations and [zperm] in each argument,
    and with each monomial sorted ([cpoly_equiv]) it respects the
    relation and is commutative ([cpoly_equiv_mul],
    [cpoly_equiv_mul_comm]).

    Original: the textbook argument that sorted, cancelled lists of
    signed monomials are normal forms of commutative-ring terms, over
    [Algebra/CRingZperm] and [Combinatorics/NatNormalComplete]'s
    argument for the semiring case. Split from
    [Algebra/CRingNormalComplete] on 2026-11-12 (S4-24).

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List ListLength CRingNormal.
From Quince.Combinatorics Require Import MonomialOrder Permutation NatNormalComplete.
From Quince.Algebra Require Import CRingZperm.

Local Open Scope list_scope.

Lemma sign_mul_negb_l (a b : Bool) : sign_mul (negb a) b = negb (sign_mul a b).
Proof. destruct a, b; reflexivity. Qed.

Lemma sign_mul_negb_r (a b : Bool) : sign_mul a (negb b) = negb (sign_mul a b).
Proof. destruct a; reflexivity. Qed.

Lemma poly_mul_app_l (p p' q : list cterm)
  : poly_mul (p ++ p') q = poly_mul p q ++ poly_mul p' q.
Proof.
  induction p as [| t p IH]; cbn; [reflexivity |].
  rewrite IH. apply app_assoc.
Qed.

Lemma poly_mul_nil_r (p : list cterm) : poly_mul p nil = nil.
Proof.
  induction p as [| t p IH]; [reflexivity | exact IH].
Qed.

Lemma term_mul_assoc (t u v : cterm) : term_mul (term_mul t u) v = term_mul t (term_mul u v).
Proof.
  destruct t as [a m], u as [b n], v as [c k]. unfold term_mul; cbn.
  refine (ap011 pair _ (app_assoc m n k)^).
  destruct a, b, c; reflexivity.
Qed.

Lemma poly_mul_map (t : cterm) (q r : list cterm)
  : poly_mul (list_map (term_mul t) q) r = list_map (term_mul t) (poly_mul q r).
Proof.
  induction q as [| u q IH]; cbn; [reflexivity |].
  rewrite list_map_app, IH, <- list_map_compose.
  apply (ap (fun x => x ++ _)).
  apply list_map_homotopic. intro v. exact (term_mul_assoc t u v).
Qed.

Lemma poly_mul_assoc (p q r : list cterm)
  : poly_mul (poly_mul p q) r = poly_mul p (poly_mul q r).
Proof.
  induction p as [| t p IH]; cbn; [reflexivity |].
  rewrite poly_mul_app_l, poly_mul_map, IH. reflexivity.
Qed.

Lemma perm_poly_mul_l {p p' : list cterm} (r : Permutation p p') (q : list cterm)
  : Permutation (poly_mul p q) (poly_mul p' q).
Proof.
  induction r as [| t p p' r IH | t t' p | p p' p'' r IH r' IH']; cbn.
  - apply perm_nil.
  - exact (perm_app_head _ IH).
  - rewrite !app_assoc. exact (perm_app_tail (perm_app_comm _ _) _).
  - exact (perm_trans IH IH').
Qed.

Lemma perm_poly_mul_r (p : list cterm) {q q' : list cterm} (r : Permutation q q')
  : Permutation (poly_mul p q) (poly_mul p q').
Proof.
  induction p as [| t p IH]; cbn; [apply perm_nil |].
  exact (perm_app (perm_map _ r) IH).
Qed.

(** The products of an opposite pair with a list cancel. *)
Lemma zperm_cancel_maps (s : Bool) (m : list nat) (q x : list cterm)
  : zperm (list_map (term_mul (negb s, m)) q ++ list_map (term_mul (s, m)) q ++ x) x.
Proof.
  induction q as [| [b n] q IH]; [exact (zperm_refl x) |].
  cbn. refine (zp_trans _ (zp_trans (zp_cancel (sign_mul s b) (m ++ n) _) IH)).
  unfold term_mul; cbn. rewrite sign_mul_negb_l.
  apply zp_perm, perm_skip.
  exact (perm_sym (perm_cons_app _ _ _)).
Qed.

Lemma zperm_poly_mul_l {p p' : list cterm} (r : zperm p p') (q : list cterm)
  : zperm (poly_mul p q) (poly_mul p' q).
Proof.
  induction r as [p p' r | s m p | p p' r IH | p p' p'' r IH r' IH'].
  - exact (zp_perm (perm_poly_mul_l r q)).
  - cbn. apply zperm_cancel_maps.
  - exact (zp_sym IH).
  - exact (zp_trans IH IH').
Qed.

Lemma zperm_poly_mul_r (p : list cterm) {q q' : list cterm} (r : zperm q q')
  : zperm (poly_mul p q) (poly_mul p q').
Proof.
  induction r as [q q' r | s m q | q q' r IH | q q' q'' r IH r' IH'].
  - exact (zp_perm (perm_poly_mul_r p r)).
  - induction p as [| [a k] p IHp]; [exact (zperm_refl nil) |].
    cbn. refine (zp_trans _ (zperm_app_head _ IHp)).
    unfold term_mul at 1 2; cbn. rewrite sign_mul_negb_r.
    exact (zp_cancel _ _ _).
  - exact (zp_sym IH).
  - exact (zp_trans IH IH').
Qed.

Lemma map_tsort_poly_mul_l (p q : list cterm)
  : list_map tsort (poly_mul (list_map tsort p) q) = list_map tsort (poly_mul p q).
Proof.
  induction p as [| t p IH]; cbn; [reflexivity |].
  rewrite !list_map_app, IH, <- !list_map_compose.
  apply (ap (fun x => x ++ _)).
  apply list_map_homotopic. intro u. unfold tsort, term_mul; cbn.
  exact (ap (pair _) (csort_nat_app_l _ _)).
Qed.

Lemma map_tsort_poly_mul_r (p q : list cterm)
  : list_map tsort (poly_mul p (list_map tsort q)) = list_map tsort (poly_mul p q).
Proof.
  induction p as [| t p IH]; cbn; [reflexivity |].
  rewrite !list_map_app, IH, <- !list_map_compose.
  apply (ap (fun x => x ++ _)).
  apply list_map_homotopic. intro u. unfold tsort, term_mul; cbn.
  exact (ap (pair _) (csort_nat_app_r _ _)).
Qed.

(** Two lists of terms are the same polynomial when, each monomial
    sorted, they are related by [zperm]. *)
Definition cpoly_equiv (p q : list cterm) : Type := zperm (list_map tsort p) (list_map tsort q).

(** [x·y - y·x = 0]. *)
Example cpoly_equiv_example : cpoly_equiv [(true, [0, 1]), (false, [1, 0])]%nat nil
  := zp_trans (zp_perm (perm_swap _ _ nil)) (zp_cancel true _ nil).

Lemma cpoly_equiv_mul {p p' q q' : list cterm} (r : cpoly_equiv p p') (r' : cpoly_equiv q q')
  : cpoly_equiv (poly_mul p q) (poly_mul p' q').
Proof.
  unfold cpoly_equiv in *.
  rewrite <- (map_tsort_poly_mul_l p q), <- (map_tsort_poly_mul_l p' q').
  rewrite <- (map_tsort_poly_mul_r _ q), <- (map_tsort_poly_mul_r _ q').
  apply zperm_map_tsort.
  exact (zp_trans (zperm_poly_mul_l r _) (zperm_poly_mul_r _ r')).
Qed.

(** [u·t] for [u] in [q] and [t] in [t :: p], up to order. *)
Lemma perm_poly_mul_cons (q : list cterm) (t : cterm) (p : list cterm)
  : Permutation (poly_mul q (t :: p)) (list_map (fun u => term_mul u t) q ++ poly_mul q p).
Proof.
  induction q as [| u q IH]; cbn; [apply perm_nil |].
  apply perm_skip.
  refine (perm_trans (perm_app_head _ IH) _).
  rewrite !app_assoc. exact (perm_app_tail (perm_app_comm _ _) _).
Qed.

Lemma tsort_term_mul_comm (t u : cterm) : tsort (term_mul t u) = tsort (term_mul u t).
Proof.
  destruct t as [a m], u as [b n]. unfold tsort, term_mul; cbn.
  refine (ap011 pair _ (csort_nat_app_comm m n)).
  destruct a, b; reflexivity.
Qed.

Lemma cpoly_equiv_mul_comm (p q : list cterm) : cpoly_equiv (poly_mul p q) (poly_mul q p).
Proof.
  unfold cpoly_equiv. apply zp_perm.
  induction p as [| t p IH]; cbn.
  - rewrite poly_mul_nil_r. apply perm_nil.
  - refine (perm_trans _ (perm_map _ (perm_sym (perm_poly_mul_cons q t p)))).
    rewrite !list_map_app. refine (perm_app _ IH).
    rewrite <- !list_map_compose.
    rewrite (list_map_homotopic (fun u => tsort_term_mul_comm t u)).
    apply perm_refl.
Qed.

Lemma perm_poly_mul_app_r (p q r : list cterm)
  : Permutation (poly_mul p (q ++ r)) (poly_mul p q ++ poly_mul p r).
Proof.
  induction p as [| t p IH]; cbn; [apply perm_nil |].
  rewrite list_map_app.
  refine (perm_trans (perm_app_head _ IH) _).
  rewrite <- !app_assoc. apply perm_app_head.
  rewrite !app_assoc. apply perm_app_tail. apply perm_app_comm.
Qed.

Lemma list_map_term_mul_one (q : list cterm) : list_map (term_mul (true, nil)) q = q.
Proof.
  induction q as [| u q IH]; [reflexivity | exact (ap (cons u) IH)].
Qed.
