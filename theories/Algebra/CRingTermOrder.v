(** The order [term_leb] on signed monomials, and sorted lists of
    them: [term_leb] is a total order, so [sort_terms] is canonical on
    permutations ([sort_terms_perm]), and inserting an opposite pair, a
    negative and a positive term with one monomial, into a sorted list
    does not change what [ccancel] leaves ([ccancel_insert_pair]).
    [Algebra/CRingZperm] builds the normal form of a list up to
    permutation and cancelling on these.

    Original: the textbook argument that sorted, cancelled lists of
    signed monomials are normal forms of commutative-ring terms, over
    [Combinatorics/MonomialOrder]'s orders. Split from
    [Algebra/CRingNormalComplete] on 2026-11-12 (S4-24).

    Contents:
    1. The order on terms
    2. Sorted lists, and cancelling an inserted pair

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import MonomialOrder Permutation.
From Quince.Algebra Require Import CRingNormal.

Local Open Scope list_scope.

(** Case on a boolean [t], keeping [H : t = true] or [H : t = false]. *)
Local Ltac case_b t H := let x := fresh in remember t as x eqn:H; destruct x.

(** * 1. The order on terms *)

Lemma term_leb_total (t u : cterm) : term_leb t u = false -> term_leb u t = true.
Proof.
  destruct t as [s m], u as [s' m']. unfold term_leb; cbn.
  destruct (mono_eqb_cases m m') as [[e q] | [e q]]; rewrite e.
  - destruct q. rewrite e. destruct s, s'; cbn; intro p; try reflexivity; discriminate.
  - destruct (mono_eqb_cases m' m) as [[e' q'] | [e' q']].
    + elim (q q'^).
    + rewrite e'. exact (mono_leb_total m m').
Qed.

Lemma term_leb_antisym (t u : cterm) : term_leb t u = true -> term_leb u t = true -> t = u.
Proof.
  destruct t as [s m], u as [s' m']. unfold term_leb; cbn.
  destruct (mono_eqb_cases m m') as [[e q] | [e q]]; rewrite e.
  - destruct q. rewrite e. destruct s, s'; cbn; intros p p';
      try reflexivity; discriminate.
  - destruct (mono_eqb_cases m' m) as [[e' q'] | [e' q']].
    + elim (q q'^).
    + rewrite e'. intros p p'. elim (q (mono_leb_antisym m m' p p')).
Qed.

Lemma term_leb_trans (t u v : cterm)
  : term_leb t u = true -> term_leb u v = true -> term_leb t v = true.
Proof.
  destruct t as [s1 m1], u as [s2 m2], v as [s3 m3]. unfold term_leb; cbn.
  destruct (mono_eqb_cases m1 m2) as [[e r] | [e r]]; rewrite e;
    destruct (mono_eqb_cases m2 m3) as [[e' r'] | [e' r']]; rewrite e'.
  - destruct r, r'. rewrite e. destruct s1, s2, s3; cbn; intros p q; try reflexivity; discriminate.
  - destruct r. rewrite e'. intros _ q. exact q.
  - destruct r'. rewrite e. intros p _. exact p.
  - intros p q. destruct (mono_eqb_cases m1 m3) as [[e'' r''] | [e'' r'']]; rewrite e''.
    + destruct r''. elim (r (mono_leb_antisym m1 m2 p q)).
    + exact (mono_leb_trans m1 m2 m3 p q).
Qed.

Lemma sort_terms_perm {p q : list cterm} (r : Permutation p q) : sort_terms p = sort_terms q.
Proof.
  exact (sort_by_perm term_leb term_leb_total term_leb_antisym term_leb_trans r).
Qed.

(** A negative term comes before the positive one with its monomial. *)
Example term_leb_example
  : (term_leb (false, [0]) (true, [0]), term_leb (true, [0]) (false, [0]),
     term_leb (true, [0]) (false, [1]))%nat = (true, false, true)
  := idpath.

(** * 2. Sorted lists, and cancelling an inserted pair *)

Fixpoint tsorted (p : list cterm) : Type
  := match p with
     | nil => Unit
     | t :: p' => for_all (fun u => term_leb t u = true) p' * tsorted p'
     end.

Example tsorted_example : tsorted [(false, [0]), (true, [0]), (true, [0, 1])]%nat
  := ((idpath, (idpath, tt)), ((idpath, tt), (tt, tt))).

Lemma for_all_impl {A : Type} {P Q : A -> Type} (f : forall a, P a -> Q a) (l : list A)
  : for_all P l -> for_all Q l.
Proof.
  induction l as [| a l IH]; cbn; [trivial |].
  intros [x y]. exact (f a x, IH y).
Qed.

Lemma for_all_insert_term (P : cterm -> Type) (t : cterm) (p : list cterm)
  : P t -> for_all P p -> for_all P (insert_term t p).
Proof.
  intros x y.
  exact (perm_for_all P (perm_sym (perm_ins_by term_leb t p)) (x, y)).
Qed.

Lemma tsorted_insert (t : cterm) (p : list cterm) : tsorted p -> tsorted (insert_term t p).
Proof.
  induction p as [| u p IH]; cbn; [intros _; exact (tt, tt) |].
  intros [x y]. case_b (term_leb t u) e; cbn.
  - refine ((e, _), (x, y)).
    exact (for_all_impl (fun v q => term_leb_trans t u v e q) p x).
  - refine (_, IH y).
    exact (for_all_insert_term _ t p (term_leb_total t u e) x).
Qed.

Lemma tsorted_sort (p : list cterm) : tsorted (sort_terms p).
Proof.
  induction p as [| t p IH]; [exact tt |].
  exact (tsorted_insert t _ IH).
Qed.

Lemma for_all_ccancel (P : cterm -> Type) (p : list cterm) : for_all P p -> for_all P (ccancel p).
Proof.
  induction p as [| t p IH]; cbn; [trivial |].
  intros [x y]. pose proof (IH y) as z.
  destruct (ccancel p) as [| u r]; [exact (x, tt) |].
  destruct (cterm_opposite t u); [exact (snd z) | exact (x, z)].
Qed.

Lemma insert_term_head (t : cterm) (p : list cterm)
  : for_all (fun u => term_leb t u = true) p -> insert_term t p = t :: p.
Proof.
  destruct p as [| u p]; cbn; [reflexivity |].
  intros [x _]. rewrite x. reflexivity.
Qed.

Lemma term_leb_neg_pos (m : list nat) : term_leb (false, m) (true, m) = true.
Proof. unfold term_leb; cbn. rewrite mono_eqb_refl. reflexivity. Qed.

Lemma term_leb_pos_neg (m : list nat) : term_leb (true, m) (false, m) = false.
Proof. unfold term_leb; cbn. rewrite mono_eqb_refl. reflexivity. Qed.

Lemma term_leb_refl (t : cterm) : term_leb t t = true.
Proof. destruct t as [s m]. unfold term_leb; cbn. rewrite mono_eqb_refl. destruct s; reflexivity. Qed.

Lemma cterm_opposite_neg_pos (m : list nat) : cterm_opposite (false, m) (true, m) = true.
Proof. unfold cterm_opposite; cbn. rewrite mono_eqb_refl. reflexivity. Qed.

(** A term between [(false, m)] and [(true, m)], but not after [(true, m)], is [(false, m)]. *)
Lemma term_between (m : list nat) (u : cterm)
  : term_leb (false, m) u = true -> term_leb (true, m) u = false -> u = (false, m).
Proof.
  destruct u as [s m']. unfold term_leb; cbn.
  destruct (mono_eqb_cases m m') as [[e q] | [e q]]; rewrite e.
  - destruct q. destruct s; intros p p'; [discriminate | reflexivity].
  - intros p p'. rewrite p in p'. discriminate.
Qed.

(** After [(true, m)] cancels nothing, [(false, m)] cancels it. *)
Lemma ccancel_step_pair (m : list nat) (r : list cterm)
  : for_all (fun u => term_leb (true, m) u = true) r ->
    ccancel ((false, m) :: (true, m) :: r) = ccancel r.
Proof.
  intro x. pose proof (for_all_ccancel _ r x) as y. cbn.
  destruct (ccancel r) as [| v r'].
  - rewrite (cterm_opposite_neg_pos m). reflexivity.
  - case_b (cterm_opposite (true, m) v) e.
    + destruct v as [s m']. unfold cterm_opposite in e; cbn in e.
      destruct (mono_eqb_cases m m') as [[e' q] | [e' q]]; rewrite e' in e;
        [| discriminate].
      destruct q, s; [discriminate |].
      pose proof ((term_leb_pos_neg m)^ @ fst y) as z. discriminate.
    + cbn. rewrite (cterm_opposite_neg_pos m). reflexivity.
Qed.

Theorem ccancel_insert_pair (m : list nat) (p : list cterm)
  : tsorted p -> ccancel (insert_term (false, m) (insert_term (true, m) p)) = ccancel p.
Proof.
  induction p as [| u p IH]; intro sp.
  - cbn. rewrite (term_leb_neg_pos m). cbn. rewrite (cterm_opposite_neg_pos m). reflexivity.
  - destruct sp as [x y].
    case_b (term_leb (false, m) u) e1; case_b (term_leb (true, m) u) e2.
    + (* both terms go before [u] *)
      cbn. rewrite e2. cbn. rewrite (term_leb_neg_pos m).
      refine (ccancel_step_pair m (u :: p) _).
      exact (e2, for_all_impl (fun v q => term_leb_trans _ u v e2 q) p x).
    + (* [u] is [(false, m)] *)
      pose proof (term_between m u e1 e2) as q. destruct q^.
      cbn. rewrite (term_leb_pos_neg m). cbn. rewrite e1.
      rewrite <- (insert_term_head (false, m) (insert_term (true, m) p)).
      * cbn [ccancel]. rewrite (IH y). reflexivity.
      * exact (for_all_insert_term _ (true, m) p (term_leb_neg_pos m) x).
    + rewrite (term_leb_trans _ _ u (term_leb_neg_pos m) e2) in e1. discriminate.
    + (* both terms go after [u] *)
      cbn. rewrite e2. cbn. rewrite e1. cbn [ccancel].
      rewrite (IH y). reflexivity.
Qed.
