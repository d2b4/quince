(** Diophantine equations weakly Σ₁-representable in Q. A polynomial
    ([dpoly]) is built from constants, variables, [+] and [×]; it
    becomes a term [p*] of arithmetic ([dp_term]) denoting its value
    ([teval_dp_term]). An equation [p = q] over [m] unknowns and [n]
    parameters is solvable at [v] ([dio_solvable]) exactly when Q
    derives [∃…∃ p* = q*] at the numerals of [v] ([dio_weak_repr]):
    forward by Σ₁-completeness ([sigma1_complete_positive]), backward
    by soundness for positive sentences ([sigma1_sound_positive]). So
    every Diophantine relation is weakly Σ₁-represented by a [Σ₁]
    formula ([diophantine_weak_repr]).

    Original, following Kirst and Hermes, "Synthetic undecidability
    and incompleteness of first-order axiom systems in Coq", J. Autom.
    Reason. 67:13 (2023), section 4, pp. 9-11 (polynomials, [p*],
    [φ_{p,q}], Facts 20 to 25), and Kirst and Peters, "Gödel's theorem
    without tears", CSL 2023, LIPIcs 252, p. 30:12 (weak
    Σ₁-representability, used in the proof of Fact 34).

    Contents:
    1. Polynomials
    2. Solvability and its formula
    3. Weak representability

    Layer: Logic.
    Dependencies: Logic RobinsonFriedman, SigmaCompleteness,
    RobinsonBounded, RobinsonLeibniz, RobinsonChurch, RobinsonModel,
    Robinson, TarskiModel, Syntax; TypeTheory Binding, Substitution;
    Hierarchy FinSets, FinBlocks; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax TarskiModel Robinson RobinsonModel RobinsonChurch
  RobinsonLeibniz RobinsonBounded SigmaCompleteness RobinsonFriedman.

Local Open Scope nat_scope.

(** * 1. Polynomials *)

Inductive dpoly (n : nat) : Type :=
| dp_cst : nat -> dpoly n
| dp_var : Fin n -> dpoly n
| dp_add : dpoly n -> dpoly n -> dpoly n
| dp_mul : dpoly n -> dpoly n -> dpoly n.

Arguments dp_cst {n} k.
Arguments dp_var {n} i.
Arguments dp_add {n} p q.
Arguments dp_mul {n} p q.

Fixpoint dp_eval {n : nat} (p : dpoly n) (ν : Fin n -> nat) : nat
  := match p with
     | dp_cst k => k
     | dp_var i => ν i
     | dp_add p q => dp_eval p ν + dp_eval q ν
     | dp_mul p q => dp_eval p ν * dp_eval q ν
     end.

(** [x·x + 3] at [x := 2]. *)
Example dp_eval_square
  : dp_eval (dp_add (dp_mul (dp_var (inr tt : Fin 1)) (dp_var (inr tt : Fin 1))) (dp_cst 3))
      (fun _ => 2) = 7
  := idpath.

(** [p*]: constants become numerals. *)
Fixpoint dp_term {n : nat} (p : dpoly n) : term pa_sig n
  := match p with
     | dp_cst k => num k
     | dp_var i => tvar i
     | dp_add p q => tplus (dp_term p) (dp_term q)
     | dp_mul p q => tmult (dp_term p) (dp_term q)
     end.

Example dp_term_add (n : nat) (i : Fin n)
  : dp_term (dp_add (dp_var i) (dp_cst 1)) = tplus (tvar i) (tsucc tzero)
  := idpath.

Lemma teval_dp_term (A : HProp) {n : nat} (p : dpoly n) (ν : Fin n -> nat)
  : teval nat_model A (dp_term p) ν = dp_eval p ν.
Proof.
  induction p as [k | i | p IHp q IHq | p IHp q IHq].
  - exact (teval_num A k ν).
  - reflexivity.
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** * 2. Solvability and its formula *)

(** [p = q] has a solution in the [m] unknowns, the [n] parameters
    given by [v]. *)
Definition dio_solvable {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat) : Type
  := merely {w : Fin m -> nat & dp_eval p (fin_app m n w v) = dp_eval q (fin_app m n w v)}.

Example dio_solvable_even
  : dio_solvable (m := 1) (n := 1)
      (dp_var (inl (inr tt) : Fin 2)) (dp_mul (dp_cst 2) (dp_var (inr tt : Fin 2)))
      (fun _ => 6)
  := tr ((fun _ => 3); idpath).

Definition dio_matrix {k : nat} (p q : dpoly k) : form pa_sig k
  := feq (dp_term p) (dp_term q).

Example dio_matrix_cst : dio_matrix (k := 0) (dp_cst 0) (dp_cst 1) = feq tzero (tsucc tzero)
  := idpath.

(** [φ_{p,q}]: the unknowns bound by [m] existential quantifiers. *)
Definition dio_form {m n : nat} (p q : dpoly (m + n)) : form pa_sig n
  := fexs m (dio_matrix p q).

Example dio_form_one (p q : dpoly (1 + 0))
  : dio_form (m := 1) p q = fex (feq (dp_term p) (dp_term q))
  := idpath.

(** Numerals for an assignment. *)
Definition nums {n : nat} (v : Fin n -> nat) : Fin n -> term pa_sig 0
  := fun i => num (v i).

Example nums_one : nums (n := 1) (fun _ => 1) (inr tt) = tsucc tzero := idpath.

Lemma fpositive_fsubst {m : nat} (φ : form pa_sig m) {n : nat} (σ : Fin m -> term pa_sig n)
  : fpositive φ -> fpositive (fsubst φ σ).
Proof.
  revert n σ.
  induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                 | m φ IH | m φ IH]; intros n σ h; cbn in h |- *.
  - exact tt.
  - exact tt.
  - exact h.
  - exact (IHφ _ σ (fst h), IHψ _ σ (snd h)).
  - exact (IHφ _ σ (fst h), IHψ _ σ (snd h)).
  - exact h.
  - exact (IH _ _ h).
Qed.

Lemma fpositive_fexs (k : nat) {n : nat} (ψ : form pa_sig (k + n))
  : fpositive ψ -> fpositive (fexs k ψ).
Proof.
  revert ψ. induction k as [|k IH]; intros ψ h.
  - exact h.
  - exact (IH (fex ψ) h).
Qed.

Lemma fin_app_compose {X Y : Type} (f : X -> Y) (a b : nat) (u : Fin a -> X) (v : Fin b -> X)
  (k : Fin (a + b))
  : f (fin_app a b u v k) = fin_app a b (f o u) (f o v) k.
Proof.
  revert k. refine (fin_split_ind a b _ _ _).
  - intro i. exact (ap f (fin_app_l a b u v i) @ (fin_app_l a b _ _ i)^).
  - intro j. exact (ap f (fin_app_r a b u v j) @ (fin_app_r a b _ _ j)^).
Qed.

(** * 3. Weak representability *)

Section Repr.

  Context `{Funext}.

  Lemma teval_nums (A : HProp) {n : nat} (v : Fin n -> nat) (ρ : Fin 0 -> nat)
    : (fun i => teval nat_model A (nums v i) ρ) = v.
  Proof.
    apply path_forall. intro i. exact (teval_num A (v i) ρ).
  Qed.

  (** At the numerals of [w] and [v], the matrix holds in ℕ exactly
      when [w] solves [p = q] at [v]. *)
  Lemma nsat_dio_matrix {m n : nat} (p q : dpoly (m + n)) (w : Fin m -> nat)
    (v : Fin n -> nat)
    : nsat (dio_matrix p q) (fin_app m n w v)
      <-> dp_eval p (fin_app m n w v) = dp_eval q (fin_app m n w v).
  Proof.
    exact (fun s => (teval_dp_term _ p _)^ @ s @ teval_dp_term _ q _,
           fun e => teval_dp_term _ p _ @ e @ (teval_dp_term _ q _)^).
  Qed.

  (** Solvability is derivability of [φ_{p,q}] at the numerals. *)
  Theorem dio_weak_repr {m n : nat} (p q : dpoly (m + n)) (v : Fin n -> nat)
    : dio_solvable p q v <-> tprv robinson (fsubst (dio_form p q) (nums v)).
  Proof.
    pose (ρ := fun i : Fin 0 => Empty_rec (T := nat) i).
    split.
    - intro s. strip_truncations. destruct s as [w e].
      refine (tprv_fexs robinson m _ (nums v) (nums w) _).
      pose (σ := fin_app m n (nums w) (nums v)).
      refine (sigma1_complete_positive 0 (fsubst (dio_matrix p q) σ)
                (delta1_fsubst _ σ (delta1_feq _ _)) (fpositive_fsubst (dio_matrix p q) σ tt) ρ _).
      apply (snd (nsat_fsubst _ σ ρ)).
      assert (r : (fun x => teval nat_model (Build_HProp Empty) (σ x) ρ) = fin_app m n w v).
      { apply path_forall. intro x. unfold σ.
        refine (fin_app_compose (fun t => teval nat_model (Build_HProp Empty) t ρ) m n _ _ x
                @ _).
        exact (ap10 (ap011 (fin_app m n) (teval_nums _ w ρ) (teval_nums _ v ρ)) x). }
      rewrite r. exact (snd (nsat_dio_matrix p q w v) e).
    - intro t.
      pose proof (sigma1_sound_positive _
                    (fpositive_fsubst _ (nums v) (fpositive_fexs m (dio_matrix p q) tt)) t ρ)
        as s.
      pose proof (fst (nsat_fsubst _ (nums v) ρ) s) as s'.
      rewrite (teval_nums _ v ρ) in s'.
      pose proof (nsat_fexs m (dio_matrix p q) v s') as h. strip_truncations.
      destruct h as [w h]. exact (tr (w; fst (nsat_dio_matrix p q w v) h)).
  Qed.

  (** A relation on [n] numbers is Diophantine when it is the
      solvability of one equation with [n] parameters. *)
  Definition IsDiophantine {n : nat} (R : (Fin n -> nat) -> Type) : Type
    := {m : nat & {p : dpoly (m + n) & {q : dpoly (m + n) &
         forall v, R v <-> dio_solvable p q v}}}.

  Example isdiophantine_solvable {m n : nat} (p q : dpoly (m + n))
    : IsDiophantine (dio_solvable p q)
    := (m; (p; (q; fun v => (idmap, idmap)))).

  (** Diophantine relations are weakly Σ₁-representable in Q, by a
      positive formula. *)
  Theorem diophantine_weak_repr {n : nat} (R : (Fin n -> nat) -> Type) (h : IsDiophantine R)
    : {φ : form pa_sig n & (sigma1 φ * fpositive φ
         * forall v, R v <-> tprv robinson (fsubst φ (nums v)))%type}.
  Proof.
    destruct h as [m [p [q h]]].
    exists (dio_form p q). refine ((_, _), _).
    - exact (m; (dio_matrix p q; (delta1_feq _ _, idpath))).
    - exact (fpositive_fexs m (dio_matrix p q) tt).
    - intro v. exact (iff_compose (h v) (dio_weak_repr p q v)).
  Qed.

End Repr.
