(** Diophantine functions: those whose graph, the value at variable
    [0], is a Diophantine relation ([Dfun]). Variables, constants,
    [+], [×] and renaming are Diophantine functions, and an equation
    between two is a Diophantine relation (Proposition 2.4); so are
    truth, falsity, [≤], [<] and [≠] (Proposition 2.5). [+] and [×]
    come from one construction ([dfun_bin]): the value is the atom's
    operation on two new variables, each the value of an argument.

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022),
    section 2.2, Definition 2.3, Propositions 2.4 and 2.5, pp.
    35:7-35:9.

    Contents:
    1. Diophantine functions (Proposition 2.4)
    2. Order and disequality (Proposition 2.5)

    Layer: Logic.
    Dependencies: Logic DioLogic; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Logic Require Import DioLogic.

Local Open Scope nat_scope.

(** * 1. Diophantine functions (Proposition 2.4) *)

(** Definition 2.3: the value is variable [0], the arguments the rest. *)
Definition Dfun (f : (nat -> nat) -> nat) : Type
  := Drel (fun ν => ν 0 = f (fun i => ν (S i))).

Example dfun_unfold (f : (nat -> nat) -> nat)
  : Dfun f = Drel (fun ν => ν 0 = f (fun i => ν (S i)))
  := idpath.

Definition dfun_var (i : nat) : Dfun (fun ν => ν i)
  := (df_eq 0 (S i); fun ν => (idmap, idmap)).

Example dfun_var_formula : (dfun_var 2).1 = df_eq 0 3 := idpath.

Definition dfun_cst (n : nat) : Dfun (fun _ => n)
  := (df_cst 0 n; fun ν => (idmap, idmap)).

Example dfun_cst_formula : (dfun_cst 4).1 = df_cst 0 4 := idpath.

Lemma dfun_ren {f : (nat -> nat) -> nat} (ρ : nat -> nat) (h : Dfun f)
  : Dfun (fun ν => f (ν o ρ)).
Proof.
  exact (drel_ren (vlift ρ) h).
Defined. (* data: the formula is renamed *)

Section Arith.

  Context `{Funext}.

  (** A binary operation read by an atom: [ν₀ = a ∘ b] with
      [a = f ν] and [b = g ν] under two new binders. *)
  Lemma dfun_bin (atom : nat -> nat -> nat -> dform) (op : nat -> nat -> nat)
    (hatom : forall i j k ν, df_sem (atom i j k) ν <-> ν i = op (ν j) (ν k))
    {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Dfun (fun ν => op (f ν) (g ν)).
  Proof.
    destruct hf as [A hA], hg as [B hB].
    pose (ρa := fun i => match i with 0 => 1 | S i => S (S (S i)) end).
    pose (ρb := fun i => match i with 0 => 0 | S i => S (S (S i)) end).
    exists (df_ex (df_ex (df_and (atom 2 1 0) (df_and (df_ren ρa A) (df_ren ρb B))))).
    intro ν. split.
    - intro s. cbn in s. strip_truncations. destruct s as [a s]. strip_truncations.
      destruct s as [b [s0 [sa sb]]].
      pose proof (fst (hA _) (fst (df_sem_ren ρa A _) sa)) as ea.
      pose proof (fst (hB _) (fst (df_sem_ren ρb B _) sb)) as eb.
      exact (fst (hatom 2%nat 1%nat 0%nat _) s0 @ ap011 op ea eb).
    - intro e. apply tr. exists (f (fun i => ν (S i))). apply tr. exists (g (fun i => ν (S i))).
      refine (snd (hatom 2%nat 1%nat 0%nat _) e, (_, _)).
      + apply (snd (df_sem_ren ρa A _)). exact (snd (hA _) idpath).
      + apply (snd (df_sem_ren ρb B _)). exact (snd (hB _) idpath).
  Defined. (* data: the formula is built *)

  Definition dfun_add {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Dfun (fun ν => f ν + g ν)
    := dfun_bin df_add nat_add (fun i j k ν => (idmap, idmap)) hf hg.

  Definition dfun_mul {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Dfun (fun ν => f ν * g ν)
    := dfun_bin df_mul nat_mul (fun i j k ν => (idmap, idmap)) hf hg.

  (** An equation between Diophantine functions. *)
  Lemma drel_feq {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Drel (fun ν => f ν = g ν).
  Proof.
    destruct hf as [A hA], hg as [B hB].
    pose (ρa := fun i => match i with 0 => 1 | S i => S (S i) end).
    pose (ρb := fun i => match i with 0 => 0 | S i => S (S i) end).
    exists (df_ex (df_ex (df_and (df_eq 1 0) (df_and (df_ren ρa A) (df_ren ρb B))))).
    intro ν. split.
    - intro s. cbn in s. strip_truncations. destruct s as [a s]. strip_truncations.
      destruct s as [b [s0 [sa sb]]].
      pose proof (fst (hA _) (fst (df_sem_ren ρa A _) sa)) as ea.
      pose proof (fst (hB _) (fst (df_sem_ren ρb B _) sb)) as eb.
      exact (ea^ @ s0 @ eb).
    - intro e. apply tr. exists (f ν). apply tr. exists (g ν).
      refine (e, (_, _)).
      + apply (snd (df_sem_ren ρa A _)). exact (snd (hA _) idpath).
      + apply (snd (df_sem_ren ρb B _)). exact (snd (hB _) idpath).
  Defined. (* data: the formula is built *)

  (** * 2. Order and disequality (Proposition 2.5) *)

  Definition drel_true : Drel (fun _ => Unit)
    := (df_eq 0 0; fun ν => (fun _ => tt, fun _ => idpath)).

  Definition drel_false : Drel (fun _ => Empty).
  Proof.
    exists (df_ex (df_and (df_cst 0 0) (df_cst 0 1))). intro ν. split.
    - intro s. cbn in s. strip_truncations. destruct s as [n [e0 e1]].
      exact (transport (fun j => match j with 0 => Unit | S _ => Empty end) (e0^ @ e1) tt).
    - exact Empty_rec.
  Defined. (* data: the formula is built *)

  Lemma drel_le {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Drel (fun ν => f ν <= g ν).
  Proof.
    refine (drel_equiv (R := fun ν => hexists (fun k => k + f ν = g ν)) _ _).
    - intro ν. split.
      + intro l. exact (tr (equiv_leq_add _ _ l)).
      + intro s. strip_truncations. exact ((equiv_leq_add _ _)^-1 s).
    - refine (drel_ex (fun k ν => k + f ν = g ν) _).
      exact (drel_feq (dfun_add (dfun_var 0) (dfun_ren S hf)) (dfun_ren S hg)).
  Defined. (* data: the formula is built *)

  Lemma drel_lt {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Drel (fun ν => f ν < g ν).
  Proof.
    refine (drel_equiv (R := fun ν => f ν + 1 <= g ν) _ (drel_le (dfun_add hf (dfun_cst 1)) hg)).
    intro ν. rewrite nat_add_comm. exact (idmap, idmap).
  Defined. (* data: the formula is built *)

  Lemma drel_neq {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
    : Drel (fun ν => f ν <> g ν).
  Proof.
    refine (drel_equiv (R := fun ν => hor (f ν < g ν) (g ν < f ν)) _
              (drel_or (drel_lt hf hg) (drel_lt hg hf))).
    intro ν. split.
    - intro n. exact (tr (fst neq_iff_lt_or_gt n)).
    - intro s. strip_truncations. exact (snd neq_iff_lt_or_gt s).
  Defined. (* data: the formula is built *)

End Arith.
