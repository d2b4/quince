(** Robinson arithmetic over the first-order syntax of [Logic/Syntax].
    The signature [pa_sig] has zero, successor, addition and
    multiplication, and equality as its one predicate. The syntax has
    no built-in equality, so Q ([robinson]) carries the equality axioms
    (reflexivity, symmetry, transitivity, congruence for the three
    operations) beside its own: injectivity of the successor, the
    successor never zero, the defining equations of addition and
    multiplication, and case distinction. A theory is an [HProp]
    predicate on closed formulas; [tprv T φ] is classical derivability
    of [φ] from finitely many members of [T]. A consistent theory whose
    derivability is semi-decidable is a formal system
    ([isformalsystem_theory]). Q proves [t = t] for each closed term
    ([q_refl]) and refutes [n + 1 = 0] for each numeral
    ([q_succ_neq_zero]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18, section 2.3, p. 30:5 (terms,
    formulas, numerals, and the axioms of PA and Q in prose), and the
    first paragraph of section 5, p. 30:9 (the formal system of an
    axiomatisation).

    Contents:
    1. The signature and numerals
    2. The axioms of Q
    3. Theories and their formal systems
    4. Two facts Q proves

    Layer: Logic.
    Dependencies: Syntax, NaturalDeduction, TarskiSound, NdcTheoryLaws,
    SyntheticComputability, FormalSystem; TypeTheory Binding,
    Substitution; Hierarchy FinSets, List; HoTT Basics, Types,
    Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Logic Require Import Syntax NaturalDeduction TarskiSound NdcTheoryLaws.
From Quince.Logic Require Import SyntheticComputability FormalSystem.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The signature and numerals *)

Inductive pa_func := pa_zero | pa_succ | pa_plus | pa_mult.
Inductive pa_pred := pa_eq.

Definition pa_sig : FolSig
  := Build_FolSig pa_func
       (fun f => match f with pa_zero => 0 | pa_succ => 1 | _ => 2 end)
       pa_pred (fun _ => 2).

(** The two arguments of a binary symbol: the outer variable [inl _]
    first. *)
Definition sub2 {n : nat} (a b : term pa_sig n) : Fin 2 -> term pa_sig n
  := fun i => match i with inl _ => a | inr _ => b end.

Definition tzero {n : nat} : term pa_sig n
  := top (Sg := term_sig pa_sig) pa_zero (fun i => Empty_rec i).

Definition tsucc {n : nat} (t : term pa_sig n) : term pa_sig n
  := top (Sg := term_sig pa_sig) pa_succ (fun _ => t).

Definition tplus {n : nat} (s t : term pa_sig n) : term pa_sig n
  := top (Sg := term_sig pa_sig) pa_plus (sub2 s t).

Definition tmult {n : nat} (s t : term pa_sig n) : term pa_sig n
  := top (Sg := term_sig pa_sig) pa_mult (sub2 s t).

Fixpoint num {n : nat} (k : nat) : term pa_sig n
  := match k with 0 => tzero | S k => tsucc (num k) end.

Definition feq {n : nat} (a b : term pa_sig n) : form pa_sig n
  := fatom (Sg := pa_sig) pa_eq (sub2 a b).

Definition fiff {n : nat} (φ ψ : form pa_sig n) : form pa_sig n
  := fand (fimp φ ψ) (fimp ψ φ).

Example num_two : num (n := 0) 2 = tsucc (tsucc tzero) := idpath.

Example feq_num : feq (n := 0) (num 1) tzero = fatom (Sg := pa_sig) pa_eq (sub2 (num 1) tzero)
  := idpath.

Section Closed.

  Context `{Funext}.

  Lemma subst_tzero {m n : nat} (σ : Fin m -> term pa_sig n) : subst tzero σ = tzero.
  Proof.
    unfold tzero. cbn. apply ap. apply path_forall. intros [].
  Qed.

  (** A numeral is closed. *)
  Lemma subst_num (k : nat) {m n : nat} (σ : Fin m -> term pa_sig n) : subst (num k) σ = num k.
  Proof.
    induction k as [| k IH].
    - exact (subst_tzero σ).
    - cbn. unfold tsucc. apply ap. apply path_forall. intro i. exact IH.
  Qed.

  Lemma fsubst_feq {m n : nat} (a b : term pa_sig m) (σ : Fin m -> term pa_sig n)
    : fsubst (feq a b) σ = feq (subst a σ) (subst b σ).
  Proof.
    unfold feq. cbn. apply ap. apply path_forall. intros [[[] | []] | []]; reflexivity.
  Qed.

End Closed.

(** * 2. The axioms of Q *)

Definition v0 {n : nat} : term pa_sig (S n) := tvar var0.
Definition v1 {n : nat} : term pa_sig (S (S n)) := tvar var1.
Definition v2 {n : nat} : term pa_sig (S (S (S n))) := tvar ((inl (inl (inr tt))) : Fin (S (S (S n)))).
Definition v3 {n : nat} : term pa_sig (S (S (S (S n)))) := tvar ((inl (inl (inl (inr tt)))) : Fin (S (S (S (S n))))).

(** Equality first, then Q's own axioms; addition and multiplication
    recur on their first argument. *)
Inductive q_ax :=
| q_refl_ax | q_sym_ax | q_trans_ax
| q_succ_cong_ax | q_plus_cong_ax | q_mult_cong_ax
| q_succ_inj_ax | q_succ_zero_ax
| q_plus_zero_ax | q_plus_succ_ax | q_mult_zero_ax | q_mult_succ_ax
| q_cases_ax.

Definition q_axiom (a : q_ax) : form pa_sig 0
  := match a with
     | q_refl_ax => fall (feq v0 v0)
     | q_sym_ax => fall (fall (fimp (feq v1 v0) (feq v0 v1)))
     | q_trans_ax => fall (fall (fall (fimp (feq v2 v1) (fimp (feq v1 v0) (feq v2 v0)))))
     | q_succ_cong_ax => fall (fall (fimp (feq v1 v0) (feq (tsucc v1) (tsucc v0))))
     | q_plus_cong_ax => fall (fall (fall (fall
         (fimp (feq v3 v2) (fimp (feq v1 v0) (feq (tplus v3 v1) (tplus v2 v0)))))))
     | q_mult_cong_ax => fall (fall (fall (fall
         (fimp (feq v3 v2) (fimp (feq v1 v0) (feq (tmult v3 v1) (tmult v2 v0)))))))
     | q_succ_inj_ax => fall (fall (fimp (feq (tsucc v1) (tsucc v0)) (feq v1 v0)))
     | q_succ_zero_ax => fall (fneg (feq (tsucc v0) tzero))
     | q_plus_zero_ax => fall (feq (tplus tzero v0) v0)
     | q_plus_succ_ax => fall (fall (feq (tplus (tsucc v1) v0) (tsucc (tplus v1 v0))))
     | q_mult_zero_ax => fall (feq (tmult tzero v0) tzero)
     | q_mult_succ_ax => fall (fall (feq (tmult (tsucc v1) v0) (tplus v0 (tmult v1 v0))))
     | q_cases_ax => fall (forr (feq v0 tzero) (fex (feq v1 (tsucc v0))))
     end.

(** * 3. Theories and their formal systems *)

Definition theory : Type := form pa_sig 0 -> HProp.

Definition robinson : theory := fun φ => hexists (fun a => q_axiom a = φ).

Definition tprv (T : theory) (φ : form pa_sig 0) : HProp
  := Build_HProp (merely (NdcTheory (fun ψ => T ψ) φ)).

Example tprv_robinson_refl : tprv robinson (q_axiom q_refl_ax)
  := tr ((q_axiom q_refl_ax :: nil);
         (fun ψ i => match i with
                     | inl p => tr (q_refl_ax; p)
                     | inr e => Empty_rec e
                     end,
          nd_ax (inlist_here _ nil))).

Section Theory.

  Context `{Funext} (T : theory).

  Lemma tprv_ax {φ : form pa_sig 0} (a : T φ) : tprv T φ.
  Proof.
    exact (tr (ndc_ax (A := fun ψ => T ψ) a)).
  Qed.

  Lemma tprv_mono (T' : theory) (h : forall φ, T φ -> T' φ) {φ : form pa_sig 0}
    : tprv T φ -> tprv T' φ.
  Proof.
    apply Trunc_functor. exact (ndc_mono h).
  Qed.

  Lemma tprv_mp {φ ψ : form pa_sig 0} : tprv T (fimp φ ψ) -> tprv T φ -> tprv T ψ.
  Proof.
    intros p q. strip_truncations. exact (tr (ndc_mp p q)).
  Qed.

  Lemma tprv_rule1 {φ ψ : form pa_sig 0}
    (r : forall Γ, nd clas Γ φ -> nd clas Γ ψ) : tprv T φ -> tprv T ψ.
  Proof.
    apply Trunc_functor. exact (ndc_rule1 r).
  Qed.

  Lemma tprv_nil {φ : form pa_sig 0} (d : nd clas nil φ) : tprv T φ.
  Proof.
    exact (tr (nil; (fun ψ i => Empty_rec i, d))).
  Qed.

  (** Contraposition: from [φ → ψ] and [¬ψ], [¬φ]. *)
  Lemma tprv_contra {φ ψ : form pa_sig 0}
    : tprv T (fimp φ ψ) -> tprv T (fneg ψ) -> tprv T (fneg φ).
  Proof.
    intros p q. refine (tprv_mp (tprv_mp (tprv_nil _) p) q).
    apply nd_impI, nd_impI, nd_impI.
    refine (nd_impE (nd_ax (inlist_there _ (inlist_here _ _))) _).
    exact (nd_impE (nd_ax (inlist_there _ (inlist_there _ (inlist_here _ _))))
             (nd_ax (inlist_here _ _))).
  Qed.

  Lemma tprv_allE {φ : form pa_sig 1} (t : term pa_sig 0)
    : tprv T (fall φ) -> tprv T (finst φ t).
  Proof.
    exact (tprv_rule1 (fun Γ => nd_allE t)).
  Qed.

  (** A consistent theory with a semi-decidable derivability is a
      formal system, with negation [φ → ⊥]. *)
  Definition isformalsystem_theory (hcons : tprv T fbot -> Empty)
    (hsemi : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f})
    : IsFormalSystem (form pa_sig 0) fneg (tprv T).
  Proof.
    constructor.
    - exact hsemi.
    - intros φ p q. exact (hcons (tprv_mp q p)).
  Defined. (* data: its semi-decider is the given one *)

End Theory.

(** * 4. Two facts Q proves *)

Section RobinsonFacts.

  Context `{Funext}.

  Lemma tprv_q_axiom (T : theory) (hQ : forall φ, robinson φ -> T φ) (a : q_ax)
    : tprv T (q_axiom a).
  Proof.
    apply tprv_ax, hQ. exact (tr (a; idpath)).
  Qed.

  Lemma q_refl (T : theory) (hQ : forall φ, robinson φ -> T φ) (t : term pa_sig 0)
    : tprv T (feq t t).
  Proof.
    pose proof (tprv_allE T t (tprv_q_axiom T hQ q_refl_ax)) as p.
    unfold finst in p. rewrite fsubst_feq in p. exact p.
  Qed.

  Lemma q_succ_neq_zero (T : theory) (hQ : forall φ, robinson φ -> T φ) (k : nat)
    : tprv T (fneg (feq (num (S k)) tzero)).
  Proof.
    pose proof (tprv_allE T (num k) (tprv_q_axiom T hQ q_succ_zero_ax)) as p.
    exact (transport (fun φ => tprv T φ)
             (ap fneg (fsubst_feq (tsucc v0) tzero (inst_sub (num k))
                       @ ap (feq (tsucc (num k))) (subst_tzero _))) p).
  Qed.

End RobinsonFacts.
