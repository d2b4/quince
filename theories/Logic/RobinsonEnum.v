(** Theorem 29 of Kirst and Peters for every enumerable theory. The
    symbols of arithmetic have decidable equality and are enumerated,
    so derivability from an enumerable theory of arithmetic is
    semi-decidable ([tprv_semi_decidable], from [NdEnum]). Under [EPF]
    and [CTQ], every consistent enumerable theory containing Q has an
    independent sentence ([robinson_essentially_incomplete_enum]); Q's
    finitely many axioms are enumerable ([robinson_enumerator]), so Q
    itself, if consistent, is incomplete ([robinson_incomplete]).
    Consistency of Q is a hypothesis here; [RobinsonModel] proves it.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, 30:1-30:18: the enumerable deductive closure,
    p. 30:5, and Theorem 29, p. 30:11.

    Contents:
    1. The symbols of arithmetic
    2. Derivability from an enumerable theory
    3. Essential incompleteness of enumerable theories

    Layer: Logic.
    Dependencies: Robinson, RobinsonIncompleteness, Undecidability,
    NdEnum, FormEnum, FormDec, FormalSystem, SyntheticComputability,
    Syntax, TarskiSound; Combinatorics Maybe; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import Maybe.
From Quince.Logic Require Import Syntax TarskiSound SyntheticComputability FormalSystem.
From Quince.Logic Require Import FormEnum FormDec NdEnum.
From Quince.Logic Require Import Undecidability Robinson RobinsonIncompleteness.

Local Open Scope nat_scope.

(** * 1. The symbols of arithmetic *)

Definition pa_func_is (f g : pa_func) : Type
  := match f, g with
     | pa_zero, pa_zero | pa_succ, pa_succ | pa_plus, pa_plus | pa_mult, pa_mult => Unit
     | _, _ => Empty
     end.

Global Instance decidablepaths_pa_func : DecidablePaths (fol_func pa_sig).
Proof.
  intros f g. destruct f, g;
    first [ left; reflexivity
          | right; intro p; match type of p with ?l = _ => exact (transport (pa_func_is l) p tt) end ].
Defined. (* data: the decision is the result *)

Global Instance decidablepaths_pa_pred : DecidablePaths (fol_pred pa_sig).
Proof.
  intros [] []. left. reflexivity.
Defined. (* data: the decision is the result *)

Definition pa_fe (c : nat) : maybe (fol_func pa_sig)
  := match c with 0 => just pa_zero | 1 => just pa_succ | 2 => just pa_plus | _ => just pa_mult end.

Example pa_fe_one : pa_fe 1 = just pa_succ := idpath.

Definition pa_pe (c : nat) : maybe (fol_pred pa_sig) := just pa_eq.

Example pa_pe_zero : pa_pe 0 = just pa_eq := idpath.

Lemma pa_fe_hits (f : fol_func pa_sig) : Hits pa_fe f.
Proof.
  destruct f; [exact (tr (0; idpath)) | exact (tr (1; idpath))
              | exact (tr (2; idpath)) | exact (tr (3; idpath))].
Qed.

Lemma pa_pe_hits (P : fol_pred pa_sig) : Hits pa_pe P.
Proof.
  destruct P. exact (tr (0; idpath)).
Qed.

(** * 2. Derivability from an enumerable theory *)

Section Enumerable.

  Context `{Funext}.

  Theorem tprv_semi_decidable (T : theory) (e : nat -> option (form pa_sig 0))
    (he : enumerator (fun φ => T φ) e)
    : {f : form pa_sig 0 -> nat -> Bool & semi_decider (fun φ => tprv T φ) f}.
  Proof.
    exact (_; semi_decider_ndctheory pa_fe pa_pe pa_fe_hits pa_pe_hits (fun ψ => T ψ) e he).
  Defined. (* data: the semi-decider is the result *)

  (** Q's axioms, in the order of [q_ax]. *)
  Definition q_ax_of_nat (k : nat) : option q_ax
    := match k with
       | 0 => Some q_refl_ax | 1 => Some q_sym_ax | 2 => Some q_trans_ax
       | 3 => Some q_succ_cong_ax | 4 => Some q_plus_cong_ax | 5 => Some q_mult_cong_ax
       | 6 => Some q_succ_inj_ax | 7 => Some q_succ_zero_ax | 8 => Some q_plus_zero_ax
       | 9 => Some q_plus_succ_ax | 10 => Some q_mult_zero_ax | 11 => Some q_mult_succ_ax
       | 12 => Some q_cases_ax
       | _ => None
       end.

  Definition robinson_enum (k : nat) : option (form pa_sig 0)
    := match q_ax_of_nat k with Some a => Some (q_axiom a) | None => None end.

  Example robinson_enum_zero : robinson_enum 0 = Some (q_axiom q_refl_ax) := idpath.

  Lemma robinson_enumerator : enumerator (fun φ => robinson φ) robinson_enum.
  Proof.
    intro φ. split.
    - apply Trunc_rec. intros [a p]. destruct p. apply tr.
      destruct a;
        [ exact (0; idpath) | exact (1; idpath) | exact (2; idpath) | exact (3; idpath)
        | exact (4; idpath) | exact (5; idpath) | exact (6; idpath) | exact (7; idpath)
        | exact (8; idpath) | exact (9; idpath) | exact (10; idpath) | exact (11; idpath)
        | exact (12; idpath) ].
    - apply Trunc_rec. intros [k p]. unfold robinson_enum in p.
      destruct (q_ax_of_nat k) as [a|].
      + exact (tr (a; some_inj p)).
      + exact (Empty_rec (none_ne_some p)).
  Qed.

End Enumerable.

(** * 3. Essential incompleteness of enumerable theories *)

Section Essential.

  Context `{Funext} `{EPF} (ct : CTQ).

  (** Theorem 29: a consistent enumerable theory containing Q has an
      independent sentence. *)
  Theorem robinson_essentially_incomplete_enum (T : theory)
    (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
    (e : nat -> option (form pa_sig 0)) (he : enumerator (fun φ => T φ) e)
    : hexists (fun φ => fs_independent fneg (tprv T) φ).
  Proof.
    exact (robinson_essentially_incomplete ct T hQ hcons (tprv_semi_decidable T e he)).
  Qed.

  (** Q itself, if consistent, has an independent sentence. *)
  Corollary robinson_incomplete (hcons : tprv robinson fbot -> Empty)
    : hexists (fun φ => fs_independent fneg (tprv robinson) φ).
  Proof.
    exact (robinson_essentially_incomplete_enum robinson (fun φ h => h) hcons
             robinson_enum robinson_enumerator).
  Qed.

End Essential.
