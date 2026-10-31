(** The order on ordinal notations below ε₀ ([CantorNormalForm]) is
    irreflexive and transitive but not well-founded on all terms
    ([cnf_lt_not_wf], [not_iswellfounded_cnf_lt]), since terms out of
    normal form descend forever. Restricted to normal forms it is
    well-founded ([cnf_LT_accessible], [iswellfounded_cnf_LT]), so it
    carries transfinite induction ([cnf_nf_ind]).

    The accessibility proof goes through a stronger statement
    ([cnf_cons_accessible]): when [a] is accessible, so is every normal
    [cnf_cons a n b], by strong induction on [n] and, inside it,
    induction on the accessibility of the tail [b], which lies below
    ω^a. Structural induction on terms then finishes.

    Original, following Castéran et al., *Hydras & Co.*, version of 19
    February 2024, chapter 4: Exercise 4.4 ([lt] not well-founded),
    p. 87; [Acc_strong] and [Acc_implies_Acc_strong], p. 88; Theorem
    [nf_Acc] and Corollary [T1_wf], p. 89. The proofs here are written
    fresh.

    Contents:
    1. A strict order, not well-founded on all terms
    2. Well-foundedness on normal forms

    Layer: Logic.
    Dependencies: CantorNormalForm; OrderTheory WellFounded; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.OrderTheory Require Import WellFounded.
From Quince.Logic Require Import CantorNormalForm.

Local Open Scope nat_scope.

(** * 1. A strict order, not well-founded on all terms *)

Lemma cnf_ltb_irrefl (x : cnf) : cnf_ltb x x = false.
Proof.
  induction x as [|a IHa n b IHb]; [reflexivity|].
  cbn. rewrite IHa.
  destruct (dec_paths a a) as [_|h]; [|destruct (h idpath)].
  destruct (dec (n < n)) as [h|_]; [destruct (lt_irrefl _ h)|].
  destruct (dec_paths n n) as [_|h]; [exact IHb|destruct (h idpath)].
Qed.

Lemma cnf_lt_irrefl (x : cnf) : ~ cnf_lt x x.
Proof.
  intro h. exact (false_ne_true ((cnf_ltb_irrefl x)^ @ h)).
Qed.

Lemma cnf_lt_zero (x : cnf) : ~ cnf_lt x cnf_zero.
Proof.
  destruct x; exact false_ne_true.
Qed.

Lemma cnf_lt_cons_exponent {a n b a' n' b'}
  : cnf_lt a a' -> cnf_lt (cnf_cons a n b) (cnf_cons a' n' b').
Proof.
  unfold cnf_lt; cbn. intro h. rewrite h. reflexivity.
Qed.

Lemma cnf_lt_cons_coeff {a n b n' b'}
  : n < n' -> cnf_lt (cnf_cons a n b) (cnf_cons a n' b').
Proof.
  unfold cnf_lt; cbn. intro l. rewrite cnf_ltb_irrefl.
  destruct (dec_paths a a) as [_|h]; [|destruct (h idpath)].
  destruct (dec (n < n')) as [_|h]; [reflexivity|destruct (h l)].
Qed.

Lemma cnf_lt_cons_tail {a n b b'}
  : cnf_lt b b' -> cnf_lt (cnf_cons a n b) (cnf_cons a n b').
Proof.
  unfold cnf_lt; cbn. intro l. rewrite cnf_ltb_irrefl.
  destruct (dec_paths a a) as [_|h]; [|destruct (h idpath)].
  destruct (dec (n < n)) as [h|_]; [destruct (lt_irrefl _ h)|].
  destruct (dec_paths n n) as [_|h]; [exact l|destruct (h idpath)].
Qed.

(** Every comparison of two nonzero terms is one of the three cases. *)
Lemma cnf_lt_cons_inv {a n b a' n' b'}
  : cnf_lt (cnf_cons a n b) (cnf_cons a' n' b')
    -> cnf_lt a a' + ((a = a') * ((n < n') + ((n = n') * cnf_lt b b'))).
Proof.
  unfold cnf_lt; cbn.
  destruct (cnf_ltb a a'); [intros _; left; reflexivity|].
  destruct (dec_paths a a') as [p|_]; [|intro h; destruct (false_ne_true h)].
  destruct (dec (n < n')) as [l|_]; [intros _; right; exact (p, inl l)|].
  destruct (dec_paths n n') as [q|_]; [intro h; right; exact (p, inr (q, h))|].
  intro h; destruct (false_ne_true h).
Qed.

Lemma cnf_lt_trans (x y z : cnf) : cnf_lt x y -> cnf_lt y z -> cnf_lt x z.
Proof.
  revert y z; induction x as [|a IHa n b IHb];
    intros [|a' n' b'] [|a'' n'' b''] h1 h2;
    try destruct (cnf_lt_zero _ h1); try destruct (cnf_lt_zero _ h2);
    try reflexivity.
  destruct (cnf_lt_cons_inv h1) as [l1 | [p1 m1]];
    destruct (cnf_lt_cons_inv h2) as [l2 | [p2 m2]].
  - exact (cnf_lt_cons_exponent (IHa _ _ l1 l2)).
  - destruct p2. exact (cnf_lt_cons_exponent l1).
  - destruct p1. exact (cnf_lt_cons_exponent l2).
  - destruct p1, p2.
    destruct m1 as [k1 | [q1 t1]]; destruct m2 as [k2 | [q2 t2]].
    + exact (cnf_lt_cons_coeff (lt_trans k1 k2)).
    + destruct q2. exact (cnf_lt_cons_coeff k1).
    + destruct q1. exact (cnf_lt_cons_coeff k2).
    + destruct q1, q2. exact (cnf_lt_cons_tail (IHb _ _ t1 t2)).
Qed.

(** Exercise 4.4: on all terms the order descends forever, along
    ω > 1+ω > 1+1+ω > ⋯, none of them past the first in normal form. *)
Fixpoint cnf_descending (k : nat) : cnf
  := match k with
     | 0 => cnf_omega
     | S k => cnf_cons cnf_zero 0 (cnf_descending k)
     end.

Example cnf_descending_two
  : cnf_descending 2 = cnf_cons cnf_zero 0 (cnf_cons cnf_zero 0 cnf_omega)
  := idpath.

Lemma cnf_lt_not_wf
  : {f : nat -> cnf & forall k, cnf_lt (f (S k)) (f k)}.
Proof.
  exists cnf_descending. intro k. induction k as [|k IHk].
  - reflexivity.
  - exact (cnf_lt_cons_tail IHk).
Qed.

Lemma not_iswellfounded_cnf_lt : ~ IsWellFounded cnf_lt.
Proof.
  intro wf. destruct cnf_lt_not_wf as [f hf].
  assert (h : forall x, Accessible cnf_lt x -> forall k, x = f k -> Empty).
  { intros x hx. induction hx as [x _ IH]. intros k p.
    destruct p^. exact (IH (f (S k)) (hf k) (S k) idpath). }
  exact (h (f 0) (well_founded (f 0)) 0 idpath).
Qed.

(** * 2. Well-foundedness on normal forms *)

Lemma cnf_nf_cons_inv {a n b}
  : cnf_nf (cnf_cons a n b) = true
    -> (cnf_nf a = true) * (cnf_nf b = true) * (cnf_below b a = true).
Proof.
  cbn. destruct (cnf_nf a), (cnf_nf b), (cnf_below b a); intro h;
    try exact (idpath, idpath, idpath); destruct (false_ne_true h).
Qed.

Definition cnf_nf_exponent {a n b} (h : cnf_nf (cnf_cons a n b) = true)
  : cnf_nf a = true := fst (fst (cnf_nf_cons_inv h)).

Definition cnf_nf_tail {a n b} (h : cnf_nf (cnf_cons a n b) = true)
  : cnf_nf b = true := snd (fst (cnf_nf_cons_inv h)).

Lemma cnf_zero_accessible : Accessible cnf_LT cnf_zero.
Proof.
  apply acc. intros x [[_ h] _]. destruct (cnf_lt_zero _ h).
Qed.

(** Castéran's strengthened predicate (p. 88): when [a] is accessible,
    so is every normal term with leading exponent [a]. *)
Lemma cnf_cons_accessible (a : cnf) (ha : Accessible cnf_LT a)
  : forall n b, cnf_nf (cnf_cons a n b) = true
    -> Accessible cnf_LT (cnf_cons a n b).
Proof.
  induction ha as [a _ IHa].
  (* The tail of a normal term with leading exponent [a] is below ω^a,
     so accessible. *)
  assert (htail : forall n b, cnf_nf (cnf_cons a n b) = true
                  -> Accessible cnf_LT b).
  { intros n [|c k d] h; [exact cnf_zero_accessible|].
    destruct (cnf_nf_cons_inv h) as [[hna hnb] hbel].
    apply IHa; [|exact hnb].
    exact (cnf_nf_exponent hnb, hbel, hna). }
  (* Strong induction on the coefficient. *)
  refine (@wf_ind nat lt iswellfounded_lt_nat _ _).
  intros n Hn b h.
  pose proof (htail n b h) as hacc. revert h.
  induction hacc as [b _ IHb]. intro hb.
  apply acc. intros [|a' m c] [[hc l] _]; [exact cnf_zero_accessible|].
  destruct (cnf_lt_cons_inv l) as [l' | [p [k | [q t]]]].
  - apply IHa; [|exact hc].
    exact (cnf_nf_exponent hc, l', cnf_nf_exponent hb).
  - destruct p. exact (Hn m k c hc).
  - destruct p, q. apply IHb; [|exact hc].
    exact (cnf_nf_tail hc, t, cnf_nf_tail hb).
Qed.

(** Theorem [nf_Acc] (p. 89). A term not in normal form has nothing
    below it, so every term is accessible. *)
Theorem cnf_LT_accessible (a : cnf) : Accessible cnf_LT a.
Proof.
  induction a as [|a IHa n b _]; [exact cnf_zero_accessible|].
  apply acc. intros x hx.
  exact (accessible_below (cnf_cons_accessible a IHa n b (snd hx)) x hx).
Qed.

(** Corollary [T1_wf] (p. 89). *)
Global Instance iswellfounded_cnf_LT : IsWellFounded cnf_LT
  := cnf_LT_accessible.

(** Transfinite induction below ε₀. *)
Definition cnf_nf_ind (P : cnf -> Type)
  (step : forall a, cnf_nf a = true -> (forall b, cnf_LT b a -> P b) -> P a)
  : forall a, cnf_nf a = true -> P a
  := wf_ind cnf_LT (fun a => cnf_nf a = true -> P a)
       (fun a IH ha => step a ha (fun b hb => IH b hb (fst (fst hb)))).
