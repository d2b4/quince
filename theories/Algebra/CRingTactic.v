(** A tactic for identities in commutative rings. Under an environment
    of values, an expression of [CRingNormal] denotes an element of a
    commutative ring, and each step of normalising preserves the
    denotation: expanding products by distributivity, sorting monomials
    by commutativity of multiplication, sorting terms by commutativity
    of addition, and cancelling [x + -x]. So two expressions with the
    same normal form denote the same element. The tactic [cring_paths]
    collects the atoms of both sides of [x = y], reifies each side, and
    compares normal forms by computation. Unlike Rocq's [ring] it needs
    no decidable or Prop-valued equality.

    Original. The reflective method is that of Rocq Stdlib's [ring]
    (Ring_polynom, rocq-stdlib 9.1.0), whose correctness lemma
    [ring_correct] plays the part of [cnorm_sound]; nothing is copied.

    Contents:
    1. Denotation
    2. Soundness
    3. The tactic

    Layer: Algebra.
    Dependencies: CRingNormal, AbHom; Hierarchy Operations, Notations,
    Monoid, Ring; HoTT Basics, Types, Spaces.Nat, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Algebra Require Import AbHom CRingNormal.

Local Open Scope list_scope.

(** * 1. Denotation *)

Section Denote.

  Context {A : Type} `{IsCommutativeRing A} (env : list A).

  Local Open Scope hierarchy_scope.

  Fixpoint clookup (l : list A) (n : nat) : A :=
    match l, n with nil, _ => 0 | a :: _, O => a | _ :: l, S n => clookup l n end.

  Fixpoint cdenote (e : cexpr) : A :=
    match e with
    | cvar n => clookup env n | czero => 0 | cone => 1
    | cadd e1 e2 => cdenote e1 + cdenote e2 | cmul e1 e2 => cdenote e1 * cdenote e2
    | cneg e => - cdenote e
    end.

  Example cdenote_neg (n : nat) : cdenote (cneg (cvar n)) = - clookup env n := idpath.

  Fixpoint mono_denote (m : list nat) : A :=
    match m with nil => 1 | i :: m => clookup env i * mono_denote m end.

  Definition term_denote (t : cterm) : A := if fst t then mono_denote (snd t) else - mono_denote (snd t).

  Fixpoint poly_denote (p : list cterm) : A :=
    match p with nil => 0 | t :: p => term_denote t + poly_denote p end.

  Example poly_denote_single (n : nat) : poly_denote [(true, [n])] = clookup env n * 1 + 0 := idpath.

  (** * 2. Soundness *)

  Lemma cplus_swap (a b c : A) : a + (b + c) = b + (a + c).
  Proof. rewrite !(sg_assoc (op := plus)), (abgroup_comm a b). reflexivity. Qed.

  Lemma cmult_swap (a b c : A) : a * (b * c) = b * (a * c).
  Proof. rewrite !(sg_assoc (op := mult)), (cring_mult_comm a b). reflexivity. Qed.

  Lemma poly_denote_app (p q : list cterm) : poly_denote (p ++ q) = poly_denote p + poly_denote q.
  Proof.
    induction p as [| t p IH]; cbn [app poly_denote].
    - exact (monoid_unit_l _)^.
    - exact (ap (plus _) IH @ sg_assoc (op := plus) _ _ _).
  Qed.

  Lemma poly_denote_neg (p : list cterm) : poly_denote (poly_neg p) = - poly_denote p.
  Proof.
    induction p as [| [s m] p IH]; cbn [poly_neg list_map poly_denote].
    - exact group_inv_unit^.
    - refine (ap011 plus _ IH @ (ab_inv_op _ _)^). unfold term_denote. cbn.
      destruct s; [reflexivity | exact (group_inv_inv _)^].
  Qed.

  Lemma mono_denote_app (m1 m2 : list nat) : mono_denote (m1 ++ m2) = mono_denote m1 * mono_denote m2.
  Proof.
    induction m1 as [| i m1 IH]; cbn [app mono_denote].
    - exact (monoid_unit_l _)^.
    - exact (ap (mult _) IH @ sg_assoc (op := mult) _ _ _).
  Qed.

  Lemma term_denote_mul (t u : cterm) : term_denote (term_mul t u) = term_denote t * term_denote u.
  Proof.
    destruct t as [s m], u as [s' m']. unfold term_denote, term_mul, sign_mul. cbn.
    rewrite mono_denote_app.
    destruct s, s'; cbn.
    - reflexivity.
    - exact (ring_neg_mult_r _ _)^.
    - exact (ring_neg_mult_l _ _)^.
    - rewrite ring_neg_mult_l, ring_neg_mult_r. exact (ring_neg_neg _)^.
  Qed.

  Lemma poly_denote_map_mul (t : cterm) (q : list cterm)
    : poly_denote (list_map (term_mul t) q) = term_denote t * poly_denote q.
  Proof.
    induction q as [| u q IH]; cbn [list_map poly_denote].
    - exact (ring_mult_0_r _)^.
    - rewrite term_denote_mul, IH. exact (ring_distr_l _ _ _)^.
  Qed.

  Lemma poly_denote_mul (p q : list cterm) : poly_denote (poly_mul p q) = poly_denote p * poly_denote q.
  Proof.
    induction p as [| t p IH]; cbn [poly_mul poly_denote].
    - exact (ring_mult_0_l _)^.
    - rewrite poly_denote_app, poly_denote_map_mul, IH. exact (ring_distr_r _ _ _)^.
  Qed.

  Lemma to_poly_sound (e : cexpr) : poly_denote (to_poly e) = cdenote e.
  Proof.
    induction e as [n | | | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e IH]; cbn [to_poly cdenote].
    - exact (monoid_unit_r _ @ monoid_unit_r _).
    - reflexivity.
    - exact (monoid_unit_r _).
    - rewrite poly_denote_app, IH1, IH2. reflexivity.
    - rewrite poly_denote_mul, IH1, IH2. reflexivity.
    - rewrite poly_denote_neg, IH. reflexivity.
  Qed.

  Lemma mono_denote_insert (i : nat) (m : list nat)
    : mono_denote (cinsert_nat i m) = clookup env i * mono_denote m.
  Proof.
    induction m as [| j m IH]; cbn [cinsert_nat]; [reflexivity |].
    destruct (cnat_leb i j); [reflexivity |]. cbn [mono_denote]. rewrite IH. exact (cmult_swap _ _ _).
  Qed.

  Lemma mono_denote_sort (m : list nat) : mono_denote (csort_nat m) = mono_denote m.
  Proof.
    induction m as [| i m IH]; [reflexivity |]. cbn [csort_nat mono_denote].
    rewrite mono_denote_insert, IH. reflexivity.
  Qed.

  Lemma poly_denote_sort_mono (p : list cterm)
    : poly_denote (list_map (fun t => (fst t, csort_nat (snd t))) p) = poly_denote p.
  Proof.
    induction p as [| [s m] p IH]; [reflexivity |]. cbn [list_map poly_denote].
    rewrite IH. unfold term_denote. cbn. rewrite mono_denote_sort. reflexivity.
  Qed.

  Lemma poly_denote_insert (t : cterm) (p : list cterm)
    : poly_denote (insert_term t p) = term_denote t + poly_denote p.
  Proof.
    induction p as [| u p IH]; cbn [insert_term]; [reflexivity |].
    destruct (term_leb t u); [reflexivity |]. cbn [poly_denote]. rewrite IH. exact (cplus_swap _ _ _).
  Qed.

  Lemma poly_denote_sort (p : list cterm) : poly_denote (sort_terms p) = poly_denote p.
  Proof.
    induction p as [| t p IH]; [reflexivity |]. cbn [sort_terms poly_denote].
    rewrite poly_denote_insert, IH. reflexivity.
  Qed.

  Lemma cterm_opposite_cancel (t u : cterm) (r : A)
    : cterm_opposite t u = true -> term_denote t + (term_denote u + r) = r.
  Proof.
    destruct t as [s m], u as [s' m']. unfold cterm_opposite. cbn.
    remember (mono_eqb m m') as b eqn:q; destruct b; [| discriminate]. destruct (mono_eqb_eq m m' q).
    intro p. refine (sg_assoc (op := plus) _ _ _ @ _ @ monoid_unit_l r). apply (ap (fun w => w + r)).
    unfold term_denote. destruct s, s'; cbn in *; try discriminate.
    - exact (group_inv_r _).
    - exact (group_inv_l _).
  Qed.

  Lemma poly_denote_cancel (p : list cterm) : poly_denote (ccancel p) = poly_denote p.
  Proof.
    induction p as [| t p IH]; [reflexivity |]. cbn [ccancel poly_denote].
    destruct (ccancel p) as [| u r]; cbn [poly_denote] in *.
    - rewrite <- IH. reflexivity.
    - remember (cterm_opposite t u) as b eqn:q. destruct b.
      + rewrite <- IH. exact (cterm_opposite_cancel t u _ q)^.
      + cbn [poly_denote]. rewrite IH. reflexivity.
  Qed.

  Theorem cnormalize_sound (e : cexpr) : poly_denote (cnormalize e) = cdenote e.
  Proof.
    unfold cnormalize. rewrite poly_denote_cancel, poly_denote_sort, poly_denote_sort_mono.
    exact (to_poly_sound e).
  Qed.

  Theorem cnorm_sound (e1 e2 : cexpr) : cnormalize e1 = cnormalize e2 -> cdenote e1 = cdenote e2.
  Proof. intro p. exact ((cnormalize_sound e1)^ @ ap poly_denote p @ cnormalize_sound e2). Qed.

End Denote.

(** * 3. The tactic *)

Ltac cring_add_atom x l :=
  lazymatch l with
  | @nil _ => constr:(cons x l)
  | @cons _ x _ => l
  | @cons _ ?y ?l' => let l'' := cring_add_atom x l' in constr:(cons y l'')
  end.

Ltac cring_atoms e l :=
  lazymatch e with
  | plus ?a ?b => let l := cring_atoms a l in cring_atoms b l
  | mult ?a ?b => let l := cring_atoms a l in cring_atoms b l
  | neg ?a => cring_atoms a l
  | zero => l
  | one => l
  | _ => cring_add_atom e l
  end.

Ltac cring_index x l :=
  lazymatch l with
  | @cons _ x _ => constr:(O)
  | @cons _ _ ?l' => let n := cring_index x l' in constr:(S n)
  end.

Ltac cring_reify e l :=
  lazymatch e with
  | plus ?a ?b => let r1 := cring_reify a l in let r2 := cring_reify b l in constr:(cadd r1 r2)
  | mult ?a ?b => let r1 := cring_reify a l in let r2 := cring_reify b l in constr:(cmul r1 r2)
  | neg ?a => let r := cring_reify a l in constr:(cneg r)
  | zero => constr:(czero)
  | one => constr:(cone)
  | _ => let n := cring_index e l in constr:(cvar n)
  end.

(** Proves [x = y] when both sides are equal as polynomials in their atoms. *)
Ltac cring_paths :=
  lazymatch goal with
  | |- @paths ?A ?x ?y =>
      let l := cring_atoms x (@nil A) in
      let l := cring_atoms y l in
      let e1 := cring_reify x l in
      let e2 := cring_reify y l in
      refine (cnorm_sound (A := A) l e1 e2 _); vm_compute; exact idpath
  end.

Local Open Scope hierarchy_scope.

Example cring_paths_square {A : Type} `{IsCommutativeRing A} (x y : A)
  : (x + y) * (x + y) = x * x + (1 + 1) * x * y + y * y.
Proof. cring_paths. Qed.

Example cring_paths_cross {A : Type} `{IsCommutativeRing A} (a b s t : A)
  : (a * t - b * s) * (s * t) = a * (s * t) * t - s * (b * (t * s)).
Proof. cring_paths. Qed.
