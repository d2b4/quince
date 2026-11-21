(** Elementary representations in an interval (Definition 3.2), and
    the atoms of Diophantine logic represented in any interval
    [[a, a + 8[], for Lemma 3.3 ([DioElemIntervalRep]).

    An elementary representation in [[a, a + n[] ([drep_in]) is that of
    [DioElemNormal]'s [drep] with Definition 3.2's item (2) kept: the
    reference and every variable of the list lie in the interval
    ([iv], [dcs_vars]). Two valuations that agree on a list's variables
    satisfy it together ([dcs_sem_agree]); [vmerge] glues two
    valuations at a point. The atoms are [DioElemNormal]'s, whose
    variables lie in [[0, 8[], moved to [[a, a + 8[] ([drep_in_shift]).
    The source writes out the atom [xᵢ = xⱼ × xₖ] with eight variables
    and leaves the others to the reader; [DioElemNormal]'s use six or
    eight, and each is counted as eight here.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 3, Definition 3.2 and Lemma 3.3 with its
    proof, pp. 35:11-35:12.

    Contents:
    1. Intervals and the variables of a list
    2. Representations in an interval (Definition 3.2)
    3. Atoms, moved into any interval

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Logic Require Import DioElem DioElemNormal.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Intervals and the variables of a list *)

(** [x] lies in [[a, a + n[]. *)
Definition iv (a n x : nat) : Type := ((a <= x) * (x < a + n))%type.

Example iv_example : iv 2 3 4 := (leq_succ_r (leq_succ_r (leq_refl 2)), leq_refl 5).

(** Every variable of the constraint satisfies [P]; parameters are not
    variables. *)
Definition dc_vars (P : nat -> Type) (c : dcstr) : Type
  := match c with
     | dc_cst u _ | dc_par u _ => P u
     | dc_eq u v => P u * P v
     | dc_add u v w | dc_mul u v w => P u * (P v * P w)
     end.

Fixpoint dcs_vars (P : nat -> Type) (l : list dcstr) : Type
  := match l with
     | nil => Unit
     | c :: l => dc_vars P c * dcs_vars P l
     end.

Example dcs_vars_example
  : dcs_vars (fun x => x = 3) [dc_par 3 7, dc_eq 3 3] = ((3 = 3) * ((3 = 3) * (3 = 3) * Unit))%type
  := idpath.

Lemma dcs_vars_mono {P Q : nat -> Type} (f : forall x, P x -> Q x)
  : forall l, dcs_vars P l -> dcs_vars Q l.
Proof.
  intro l; induction l as [|c l IH]; intro h; [exact tt|].
  destruct h as [hc hl]. refine (_, IH hl).
  destruct c; cbn in *; repeat match goal with p : prod _ _ |- _ => destruct p end;
    repeat split; apply f; assumption.
Qed.

Lemma dcs_vars_app {P : nat -> Type} (l l' : list dcstr)
  (h : dcs_vars P l) (h' : dcs_vars P l') : dcs_vars P (l ++ l').
Proof.
  induction l as [|c l IH]; [exact h'|]. exact (fst h, IH (snd h)).
Qed.

Lemma dcs_vars_app_inv {P : nat -> Type} (l l' : list dcstr)
  (h : dcs_vars P (l ++ l')) : (dcs_vars P l * dcs_vars P l')%type.
Proof.
  induction l as [|c l IH]; [exact (tt, h)|].
  destruct h as [hc hl]. exact ((hc, fst (IH hl)), snd (IH hl)).
Qed.

Lemma dcs_vars_ren {P : nat -> Type} (f : nat -> nat) (l : list dcstr)
  (h : dcs_vars (fun x => P (f x)) l) : dcs_vars P (list_map (dc_ren f) l).
Proof.
  induction l as [|c l IH]; [exact tt|].
  destruct h as [hc hl]. refine (_, IH hl). destruct c; exact hc.
Qed.

(** Two valuations that agree on the variables of a list satisfy it
    together. *)
Lemma dcs_sem_agree {P : nat -> Type} (l : list dcstr) (φ φ' ν : nat -> nat)
  (hv : dcs_vars P l) (h : forall x, P x -> φ x = φ' x) (s : dcs_sem l φ ν)
  : dcs_sem l φ' ν.
Proof.
  induction l as [|c l IH]; [exact tt|].
  destruct hv as [hc hl], s as [sc sl]. refine (_, IH hl sl).
  destruct c; cbn in *; repeat match goal with p : prod _ _ |- _ => destruct p end;
    repeat match goal with q : P ?x |- _ => rewrite <- (h x q); clear q end;
    exact sc.
Qed.

(** The valuation that is [f] below [m] and [g] from [m] on. *)
Definition vmerge (m : nat) (f g : nat -> nat) (x : nat) : nat
  := match dec (x < m) with
     | inl _ => f x
     | inr _ => g x
     end.

Example vmerge_example : (vmerge 3 (fun _ => 1) (fun _ => 2) 2, vmerge 3 (fun _ => 1) (fun _ => 2) 3) = (1, 2)
  := idpath.

Lemma vmerge_lt {m x : nat} (f g : nat -> nat) (h : x < m) : vmerge m f g x = f x.
Proof.
  unfold vmerge. destruct (dec (x < m)) as [_|n]; [reflexivity | exact (Empty_rec (n h))].
Qed.

Lemma vmerge_ge {m x : nat} (f g : nat -> nat) (h : m <= x) : vmerge m f g x = g x.
Proof.
  unfold vmerge. destruct (dec (x < m)) as [l|_]; [|reflexivity].
  exact (Empty_rec (lt_irrefl x (lt_lt_leq_trans l h))).
Qed.

(** * 2. Representations in an interval (Definition 3.2) *)

(** A list whose variables and reference lie in [[a, a + n[], that some
    [φ] always satisfies, and whose reference some such [φ] sets to
    [0] exactly when [R] holds. *)
Definition drep_in (a n : nat) (R : (nat -> nat) -> Type) : Type
  := {l : list dcstr & {r : nat &
       ((iv a n r * dcs_vars (iv a n) l)
        * ((forall ν, {φ : nat -> nat & dcs_sem l φ ν})
           * (forall ν, R ν <-> hexists (fun φ => (φ r = 0) * dcs_sem l φ ν))))%type}}.

(** * 3. Atoms, moved into any interval *)

Lemma iv_shift (a n x : nat) (h : iv 0 n x) : iv a n (a + x).
Proof.
  exact (leq_add_r a x, nat_add_l_strictly_monotone a (snd h)).
Qed.

Lemma drep_in_shift {n : nat} {R : (nat -> nat) -> Type} (a : nat) (h : drep_in 0 n R)
  : drep_in a n R.
Proof.
  destruct h as [l [r [[hr hl] [sat spec]]]].
  exists (list_map (dc_ren (fun x => a + x)) l). exists (a + r).
  refine ((iv_shift a n r hr, dcs_vars_ren _ l (dcs_vars_mono (iv_shift a n) l hl)), _).
  pose (back := fun (φ : nat -> nat) (x : nat) => φ (x - a)).
  assert (eb : forall φ x, back φ (a + x) = φ x)
    by (intros φ x; exact (ap φ (nat_add_sub_cancel_l x a))).
  split.
  - intro ν. destruct (sat ν) as [φ hφ]. exists (back φ).
    rewrite dcs_sem_ren. exact (dcs_sem_ext l φ _ ν (fun x => (eb φ x)^) hφ).
  - intro ν. split.
    + intro x. pose proof (fst (spec ν) x) as m. strip_truncations.
      destruct m as [φ [z hφ]]. apply tr. exists (back φ).
      rewrite dcs_sem_ren. exact (eb φ r @ z, dcs_sem_ext l φ _ ν (fun x => (eb φ x)^) hφ).
    + intro m. apply (snd (spec ν)). refine (Trunc_functor (-1) _ m).
      intros [Φ [z hΦ]]. rewrite dcs_sem_ren in hΦ. exact (Φ o (fun x => a + x); (z, hΦ)).
Defined. (* data: the list and the reference are read off *)

(** The atoms of [DioElemNormal] use the variables [0] to [7]. *)
Definition drep_in_of_drep {R : (nat -> nat) -> Type} (h : drep R)
  (hr : iv 0 8 h.2.1) (hl : dcs_vars (iv 0 8) h.1) (a : nat) : drep_in a 8 R
  := drep_in_shift a (h.1; (h.2.1; ((hr, hl), h.2.2))).

Ltac iv_atom := cbn; repeat constructor.

Definition drep_in_cst (a i n : nat) : drep_in a 8 (fun ν => ν i = n).
Proof. apply (drep_in_of_drep (drep_cst i n)); iv_atom. Defined. (* data: the list is read off *)

Definition drep_in_eqv (a i j : nat) : drep_in a 8 (fun ν => ν i = ν j).
Proof. apply (drep_in_of_drep (drep_eqv i j)); iv_atom. Defined. (* data: the list is read off *)

Definition drep_in_add (a i j k : nat) : drep_in a 8 (fun ν => ν i = ν j + ν k).
Proof. apply (drep_in_of_drep (drep_add i j k)); iv_atom. Defined. (* data: the list is read off *)

Definition drep_in_mul (a i j k : nat) : drep_in a 8 (fun ν => ν i = ν j * ν k).
Proof. apply (drep_in_of_drep (drep_mul i j k)); iv_atom. Defined. (* data: the list is read off *)

(** [x₀ = x₁] in [[10, 18[]: the list of [df_rep_eq] moved up by [10]. *)
Example drep_in_eqv_example
  : ((drep_in_eqv 10 0 1).1, (drep_in_eqv 10 0 1).2.1)
    = ([dc_add 13 10 11, dc_add 12 10 14, dc_add 12 11 15, dc_par 14 0, dc_par 15 1], 13)
  := idpath.
