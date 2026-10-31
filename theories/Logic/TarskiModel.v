(** Tarski structures and satisfaction. A structure over a domain [D]
    interprets each function symbol as a function on [D] and each
    predicate symbol as a proposition-valued relation. Satisfaction of
    a formula under an assignment embeds the connectives into the
    metalogic, disjunction and the existential quantifier truncated, and
    reads [⊥] as a chosen proposition [A]: the empty one for a standard
    structure, any proposition that implies every formula for an
    exploding one.

    A structure is a Kripke model of [Logic/KripkeModel] with one world,
    the domain [D] at it and every step the identity; satisfaction is
    forcing there, as soon as [A] implies the existentials (forcing
    also holds an existential at a world forcing [⊥]). Results about
    forcing, soundness among them, transfer through this agreement.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory (extended
    version)", arXiv 2006.04399v2, Definition 9 (p. 7) for the [→, ∀,
    ⊥] fragment, extended to the whole language by the clauses of
    section 3.2 (p. 11), truncated, and the satisfaction relation
    relaxed at [⊥] to a proposition [A] as on p. 10.

    Contents:
    1. The one-world Kripke model
    2. Satisfaction
    3. Satisfaction is forcing

    Layer: Logic.
    Dependencies: Logic Syntax, KripkeModel; TypeTheory Binding;
    Hierarchy Operations, Orders, FinSets, FinSnoc; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Orders FinSets FinSnoc.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax KripkeModel.

Record TarskiStructure (Sg : FolSig) (D : Type) := {
  sfunc : forall f : fol_func Sg, (Fin (fol_func_arity f) -> D) -> D ;
  spred : forall P : fol_pred Sg, (Fin (fol_pred_arity P) -> D) -> HProp }.

Arguments sfunc {Sg D} M f xs : rename.
Arguments spred {Sg D} M P xs : rename.

Section Satisfaction.

  Context {Sg : FolSig} {D : Type} (M : TarskiStructure Sg D) (A : HProp).

  (** * 1. The one-world Kripke model *)

  Definition le_one : Le Unit := fun _ _ => Unit.

  Definition tarski_kripke : @KripkeInterp Sg Unit le_one
    := {| kdom := fun _ => D ;
          kdom_map := fun _ _ _ a => a ;
          kfunc := fun _ => sfunc M ;
          kpred := fun _ => spred M ;
          kbot := fun _ => A |}.

  Example tarski_kripke_dom (w : Unit) : kdom tarski_kripke w = D := idpath.

  Global Instance iskripkemodel_tarski : @IsKripkeModel Sg Unit le_one tarski_kripke.
  Proof.
    srapply Build_IsKripkeModel.
    - constructor.
      + intros x y. exact _.
      + intro x. exact tt.
      + intros x y z _ _. exact tt.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (fun _ _ _ _ _ p => p).
    - exact (fun _ _ _ a => a).
  Defined. (* data: the laws hold by computation *)

  (** * 2. Satisfaction *)

  (** Terms are evaluated as in the one-world model. *)
  Definition teval {m : nat} (t : term Sg m) (ρ : Fin m -> D) : D
    := keval tarski_kripke (w := tt) t ρ.

  Example teval_tvar {m : nat} (x : Fin m) (ρ : Fin m -> D) : teval (tvar x) ρ = ρ x
    := idpath.

  Fixpoint tsat {m : nat} (φ : form Sg m) : (Fin m -> D) -> Type
    := match φ with
       | @fbot _ _ => fun ρ => A
       | @fatom _ _ P ts => fun ρ => spred M P (fun i => teval (ts i) ρ)
       | @fimp _ _ φ ψ => fun ρ => tsat φ ρ -> tsat ψ ρ
       | @fand _ _ φ ψ => fun ρ => (tsat φ ρ * tsat ψ ρ)%type
       | @forr _ _ φ ψ => fun ρ => hor (tsat φ ρ) (tsat ψ ρ)
       | @fall _ _ φ => fun ρ => forall d : D, tsat φ (fin_snoc ρ d)
       | @fex _ _ φ => fun ρ => hexists (fun d : D => tsat φ (fin_snoc ρ d))
       end.

  Example tsat_fneg {m : nat} (φ : form Sg m) (ρ : Fin m -> D)
    : tsat (fneg φ) ρ = (tsat φ ρ -> A)
    := idpath.

  (** [A] gives every formula. *)
  Definition TExploding : Type
    := forall (m : nat) (φ : form Sg m) (ρ : Fin m -> D), A -> tsat φ ρ.

  (** * 3. Satisfaction is forcing *)

  Theorem tsat_kforce (hE : TExploding) {m : nat} (φ : form Sg m) (ρ : Fin m -> D)
    : tsat φ ρ <-> kforce tarski_kripke φ tt ρ.
  Proof.
    revert ρ.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; intro ρ; cbn.
    - exact (idmap, idmap).
    - exact (idmap, idmap).
    - split.
      + intros f [] _ a. exact (fst (IHψ ρ) (f (snd (IHφ ρ) a))).
      + intros f a. exact (snd (IHψ ρ) (f tt tt (fst (IHφ ρ) a))).
    - exact (fun a => (fst (IHφ ρ) (fst a), fst (IHψ ρ) (snd a)),
             fun a => (snd (IHφ ρ) (fst a), snd (IHψ ρ) (snd a))).
    - exact (Trunc_functor (-1) (functor_sum (fst (IHφ ρ)) (fst (IHψ ρ))),
             Trunc_functor (-1) (functor_sum (snd (IHφ ρ)) (snd (IHψ ρ)))).
    - split.
      + intros f [] _ d. exact (fst (IH _) (f d)).
      + intros f d. exact (snd (IH _) (f tt tt d)).
    - split.
      + intro e. refine (tr (inr _)). strip_truncations. destruct e as [d a].
        exact (tr (d; fst (IH _) a)).
      + intro e. strip_truncations. destruct e as [b | e].
        * exact (hE _ (fex φ) ρ b).
        * strip_truncations. destruct e as [d a]. exact (tr (d; snd (IH _) a)).
  Qed.

End Satisfaction.
