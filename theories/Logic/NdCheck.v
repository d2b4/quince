(** A checker for natural-deduction derivations. A code in [nat]
    names one rule of [nd], the codes of the derivations above it, and
    the codes, in the enumerations of [FormEnum], of the formulas and
    the term the rule does not determine from its conclusion. The
    checker [chk], given a fuel bound, decodes a code and checks it
    against a sequent, comparing formulas by their decidable equality
    ([FormDec]). Every sequent it accepts is derivable ([chk_sound]);
    [NdEnum] shows that every derivable sequent is accepted.

    Original, following Forster, Kirst and Wehr, "Completeness
    theorems for first-order logic analysed in constructive type
    theory (extended version)", arXiv 2006.04399v2, Fact 6, p. 6
    (derivability is enumerable). The paper does not give the
    enumeration; this checker is the repository's own.

    Contents:
    1. Booleans from decisions, and codes
    2. The checker
    3. Soundness

    Layer: Logic.
    Dependencies: Logic Syntax, NaturalDeduction, FormEnum, FormDec;
    Combinatorics Maybe; Hierarchy FinSets, List, DiagonalSum, Lattice;
    HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List DiagonalSum Lattice.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax NaturalDeduction FormEnum FormDec.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Booleans from decisions, and codes *)

Definition bool_of_dec {P : Type} (d : Decidable P) : Bool
  := match d with inl _ => true | inr _ => false end.

Example bool_of_dec_example : bool_of_dec (dec_paths 2 2) = true := idpath.

Lemma bool_of_dec_true {P : Type} (d : Decidable P) (e : bool_of_dec d = true) : P.
Proof.
  destruct d as [p|np]; [exact p | exact (Empty_rec (false_ne_true e))].
Defined. (* data: the witness is the result *)

Lemma bool_of_dec_of {P : Type} (d : Decidable P) (p : P) : bool_of_dec d = true.
Proof.
  destruct d as [q|np]; [reflexivity | exact (Empty_rec (np p))].
Qed.

Definition is_clas (m : ndmode) : Bool := match m with clas => true | intu => false end.

Example is_clas_intu : is_clas intu = false := idpath.

Lemma is_clas_true (m : ndmode) (e : is_clas m = true) : m = clas.
Proof.
  destruct m; [exact (Empty_rec (false_ne_true e)) | reflexivity].
Qed.

(** Six numbers in one code; [diag_pair] reads them back. *)
Definition code6 (t x y z u v : nat) : nat
  := pair_code t (pair_code x (pair_code y (pair_code z (pair_code u v)))).

Example code6_zero : code6 0 0 0 0 0 0 = 0 := idpath.

Lemma diag_pair_code (a b : nat) : diag_pair (pair_code a b) = (a, b).
Proof.
  exact (diag_pair_surjective a b).
Qed.

(** * 2. The checker *)

Section Check.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}
    (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg)) (m : ndmode).

  (** The formula, or the term, a code names, passed on to [K]. *)
  Definition with_form {k : nat} (c : nat) (K : form Sg k -> Bool) : Bool
    := match fenum fe pe (m := k) c with inl a => K a | inr _ => false end.

  Definition with_term {k : nat} (c : nat) (K : term Sg k -> Bool) : Bool
    := match tenum fe (m := k) c with inl s => K s | inr _ => false end.

  (** A check of a sequent at every scope, by a code. *)
  Definition Oracle : Type := forall k : nat, nat -> list (form Sg k) -> form Sg k -> Bool.

  (** One rule: [t] names it, [x], [y], [z] the codes of the
      derivations above, [u] and [v] the formulas or term it needs. *)
  Definition rule (r : Oracle) {n : nat} (t x y z u v : nat)
    (Γ : list (form Sg n)) (φ : form Sg n) : Bool
    := match t with
       | 0 => bool_of_dec (inlist_dec φ Γ)
       | 1 => with_form u (fun a => with_form v (fun b =>
                andb (bool_of_dec (dec_paths φ (fimp a b))) (r n x (a :: Γ) b)))
       | 2 => with_form u (fun a => andb (r n x Γ (fimp a φ)) (r n y Γ a))
       | 3 => r n x Γ fbot
       | 4 => with_form u (fun a => with_form v (fun b =>
                andb (bool_of_dec (dec_paths φ (fand a b))) (andb (r n x Γ a) (r n y Γ b))))
       | 5 => with_form v (fun b => r n x Γ (fand φ b))
       | 6 => with_form u (fun a => r n x Γ (fand a φ))
       | 7 => with_form u (fun a => with_form v (fun b =>
                andb (bool_of_dec (dec_paths φ (forr a b))) (r n x Γ a)))
       | 8 => with_form u (fun a => with_form v (fun b =>
                andb (bool_of_dec (dec_paths φ (forr a b))) (r n x Γ b)))
       | 9 => with_form u (fun a => with_form v (fun b =>
                andb (r n x Γ (forr a b)) (andb (r n y (a :: Γ) φ) (r n z (b :: Γ) φ))))
       | 10 => with_form (k := S n) u (fun a =>
                 andb (bool_of_dec (dec_paths φ (fall a))) (r (S n) x (ctx_shift Γ) a))
       | 11 => with_form (k := S n) u (fun a => with_term v (fun s =>
                 andb (bool_of_dec (dec_paths φ (finst a s))) (r n x Γ (fall a))))
       | 12 => with_form (k := S n) u (fun a => with_term v (fun s =>
                 andb (bool_of_dec (dec_paths φ (fex a))) (r n x Γ (finst a s))))
       | 13 => with_form (k := S n) u (fun a =>
                 andb (r n x Γ (fex a)) (r (S n) y (a :: ctx_shift Γ) (fshift φ)))
       | 14 => andb (is_clas m) (with_form u (fun a => with_form v (fun b =>
                 bool_of_dec (dec_paths φ (fimp (fimp (fimp a b) a) a)))))
       | _ => false
       end.

  (** A code read as six numbers, checked by [rule]. *)
  Definition rule_code (r : Oracle) : Oracle
    := fun k c Γ φ =>
         let '(t, c1) := diag_pair c in
         let '(x, c2) := diag_pair c1 in
         let '(y, c3) := diag_pair c2 in
         let '(z, c4) := diag_pair c3 in
         let '(u, v) := diag_pair c4 in
         rule r t x y z u v Γ φ.

  Fixpoint chk (d : nat) : Oracle
    := match d with
       | 0 => fun _ _ _ _ => false
       | S d => rule_code (chk d)
       end.

  Lemma chk_code (d : nat) {k : nat} (t x y z u v : nat) (Γ : list (form Sg k)) (φ : form Sg k)
    : chk (S d) k (code6 t x y z u v) Γ φ = rule (chk d) t x y z u v Γ φ.
  Proof.
    change (rule_code (chk d) k (code6 t x y z u v) Γ φ = rule (chk d) t x y z u v Γ φ).
    unfold rule_code, code6. rewrite !diag_pair_code. reflexivity.
  Qed.

End Check.

(** The code [0] is the hypothesis rule, at every fuel above [0]. *)
Example chk_hypothesis `{Funext}
  : chk (Sg := rel_sig) (H0 := fun a : Empty => match a with end)
      (fun _ => nothing) (fun _ => just tt) intu 1 0 0 (fbot :: nil) fbot = true
  := idpath.

(** * 3. Soundness *)

Section Sound.

  Context `{Funext} {Sg : FolSig} `{DecidablePaths (fol_func Sg)}
    `{DecidablePaths (fol_pred Sg)}
    (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg)) (m : ndmode).

  Lemma with_form_true {k : nat} (c : nat) (K : form Sg k -> Bool)
    (e : with_form fe pe c K = true) : {a : form Sg k & K a = true}.
  Proof.
    unfold with_form in e. destruct (fenum fe pe c) as [a|u].
    - exact (a; e).
    - exact (Empty_rec (false_ne_true e)).
  Defined. (* data: the formula is the result *)

  Lemma with_term_true {k : nat} (c : nat) (K : term Sg k -> Bool)
    (e : with_term fe c K = true) : {s : term Sg k & K s = true}.
  Proof.
    unfold with_term in e. destruct (tenum fe c) as [s|u].
    - exact (s; e).
    - exact (Empty_rec (false_ne_true e)).
  Defined. (* data: the term is the result *)

  Lemma rule_sound (r : Oracle)
    (hr : forall k c (Γ : list (form Sg k)) φ, r k c Γ φ = true -> nd m Γ φ)
    {n : nat} (t x y z u v : nat) (Γ : list (form Sg n)) (φ : form Sg n)
    (e : rule fe pe m r t x y z u v Γ φ = true) : nd m Γ φ.
  Proof.
    destruct t as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|t]]]]]]]]]]]]]]];
      cbv beta iota delta [rule] in e.
    - exact (nd_ax (bool_of_dec_true _ e)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_form_true _ _ e1) as [b e2].
      destruct (andb_true _ _ e2) as [e3 e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_impI (hr _ _ _ _ e4)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (andb_true _ _ e1) as [e2 e3].
      exact (nd_impE (hr _ _ _ _ e2) (hr _ _ _ _ e3)).
    - exact (nd_botE (hr _ _ _ _ e)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_form_true _ _ e1) as [b e2].
      destruct (andb_true _ _ e2) as [e3 e4]. destruct (andb_true _ _ e4) as [e5 e6].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_andI (hr _ _ _ _ e5) (hr _ _ _ _ e6)).
    - destruct (with_form_true _ _ e) as [b e1]. exact (nd_andE1 (hr _ _ _ _ e1)).
    - destruct (with_form_true _ _ e) as [a e1]. exact (nd_andE2 (hr _ _ _ _ e1)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_form_true _ _ e1) as [b e2].
      destruct (andb_true _ _ e2) as [e3 e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_orI1 (hr _ _ _ _ e4)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_form_true _ _ e1) as [b e2].
      destruct (andb_true _ _ e2) as [e3 e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_orI2 (hr _ _ _ _ e4)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_form_true _ _ e1) as [b e2].
      destruct (andb_true _ _ e2) as [e3 e4]. destruct (andb_true _ _ e4) as [e5 e6].
      exact (nd_orE (hr _ _ _ _ e3) (hr _ _ _ _ e5) (hr _ _ _ _ e6)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (andb_true _ _ e1) as [e2 e3].
      refine (transport (nd m Γ) (bool_of_dec_true _ e2)^ _).
      exact (nd_allI (hr _ _ _ _ e3)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_term_true _ _ e1) as [s e2].
      destruct (andb_true _ _ e2) as [e3 e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_allE s (hr _ _ _ _ e4)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (with_term_true _ _ e1) as [s e2].
      destruct (andb_true _ _ e2) as [e3 e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e3)^ _).
      exact (nd_exI s (hr _ _ _ _ e4)).
    - destruct (with_form_true _ _ e) as [a e1]. destruct (andb_true _ _ e1) as [e2 e3].
      exact (nd_exE (hr _ _ _ _ e2) (hr _ _ _ _ e3)).
    - destruct (andb_true _ _ e) as [e1 e2].
      destruct (with_form_true _ _ e2) as [a e3]. destruct (with_form_true _ _ e3) as [b e4].
      refine (transport (nd m Γ) (bool_of_dec_true _ e4)^ _).
      exact (nd_peirce a b (is_clas_true m e1)).
    - exact (Empty_rec (false_ne_true e)).
  Qed.

  Theorem chk_sound (d : nat) {n : nat} (c : nat) (Γ : list (form Sg n)) (φ : form Sg n)
    (e : chk fe pe m d n c Γ φ = true) : nd m Γ φ.
  Proof.
    revert n c Γ φ e. induction d as [|d IH]; intros n c Γ φ e.
    - exact (Empty_rec (false_ne_true e)).
    - change (rule_code fe pe m (chk fe pe m d) n c Γ φ = true) in e.
      unfold rule_code in e.
      destruct (diag_pair c) as [t c1]. destruct (diag_pair c1) as [x c2].
      destruct (diag_pair c2) as [y c3]. destruct (diag_pair c3) as [z c4].
      destruct (diag_pair c4) as [u v].
      exact (rule_sound (chk fe pe m d) IH t x y z u v Γ φ e).
  Qed.

End Sound.
