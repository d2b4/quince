(** The terms of a binding signature as the initial algebra of its
    signature functor, on families of sets indexed by scopes. The
    signature functor sends a family [X] to the family whose value at
    scope [n] is an operation [c] with, for each argument [i], an element
    of [X] at [n] extended by the variables [i] binds: the sum over
    operations of products of [X] shifted by the binding depths. The
    terms are the initial algebra of [V + Σ], where [V] is the family of
    variables [Fin n]: the structure map is [tvar] on a variable and
    [top] on an operation, and the morphism to another algebra is the
    fold by structural recursion, unique by induction on terms. By
    Lambek's lemma the structure map is an isomorphism; its inverse
    reads off a term's root.

    Original, following Fiore, Plotkin and Turi, "Abstract syntax and
    variable binding (extended abstract)", LICS 1999, section 2: the
    signature functor is their equation (10), and the terms the free
    Σ-algebra on the variables, their Theorem 2.1, read as the initial
    algebra of [V + Σ] as the same page does. They work in presheaves
    on finite sets and renamings; here the scopes are a discrete [nat],
    and renaming, the presheaf action, is [Binding]'s [rename].

    Contents:
    1. The signature functor on scope-indexed families
    2. The term algebra
    3. Initiality: the fold

    Layer: TypeTheory.
    Dependencies: Binding, TermSet; Categories Category, Iso, Functor,
    Terminal, FunctorAlgebra, ProductCategory; Hierarchy FinSets; HoTT
    Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Iso Functor Terminal FunctorAlgebra
  ProductCategory.
From Quince.TypeTheory Require Import Binding TermSet.

(** * 1. The signature functor on scope-indexed families *)

(** Families of sets indexed by scopes. *)
Definition ScopeFam `{Funext} : PreCategory := power_precategory nat hset_precategory.

Section SignatureFunctor.

  Context `{Funext} (Sg : BindingSig) `{IsHSet (sig_op Sg)}.

  (** An operation with its arguments, the [i]th in the scope extended
      by the variables it binds. *)
  Definition SigArgs (X : ScopeFam) (n : nat) : Type
    := {c : sig_op Sg & forall i : Fin (sig_arity c), X (sig_bind c i + n)%nat}.

  Definition sig_args_map {X Y : ScopeFam} (f : hom X Y) (n : nat) : SigArgs X n -> SigArgs Y n
    := functor_sigma idmap (fun c ts i => f _ (ts i)).

  Definition sig_functor : Functor ScopeFam ScopeFam.
  Proof.
    snapply (Build_Functor ScopeFam ScopeFam (fun X n => Build_HSet (SigArgs X n))
               (fun X Y f => sig_args_map f)).
    - exact _.
    - intro X. apply path_forall. intro n. apply path_forall. intros [c ts]. reflexivity.
    - intros X Y Z f g. apply path_forall. intro n. apply path_forall. intros [c ts].
      reflexivity.
  Defined. (* data: the functor of the algebras below, which the Examples compute *)

  (** [V + Σ]: a variable of the scope, or an operation. *)
  Definition vsig_functor : Functor ScopeFam ScopeFam.
  Proof.
    snapply (Build_Functor ScopeFam ScopeFam (fun X n => Build_HSet (Fin n + SigArgs X n))
               (fun X Y f n => functor_sum idmap (sig_args_map f n))).
    - exact _.
    - intro X. apply path_forall. intro n. apply path_forall. intros [x | [c ts]];
        reflexivity.
    - intros X Y Z f g. apply path_forall. intro n. apply path_forall. intros [x | [c ts]];
        reflexivity.
  Defined. (* data: the functor of the algebras below, which the Examples compute *)

  (** * 2. The term algebra *)

  Definition tm_fam : ScopeFam := fun n => Build_HSet (Tm Sg n).

  Definition tm_alg_map : hom (vsig_functor tm_fam) tm_fam
    := fun n x => match x with
                  | inl v => tvar v
                  | inr (c; ts) => top c ts
                  end.

  Definition tm_algebra : FunctorAlg vsig_functor := Build_FunctorAlg _ tm_fam tm_alg_map.

  (** * 3. Initiality: the fold *)

  Fixpoint tm_fold (Y : FunctorAlg vsig_functor) {n : nat} (t : Tm Sg n) : alg_carrier Y n
    := match t with
       | @tvar _ n x => alg_map Y n (inl x)
       | @top _ n c ts => alg_map Y n (inr (c; fun i => tm_fold Y (ts i)))
       end.

  Definition tm_fold_mor (Y : FunctorAlg vsig_functor) : AlgebraMor vsig_functor tm_algebra Y.
  Proof.
    refine (fun n => tm_fold Y (n := n); _).
    apply path_forall. intro n. apply path_forall. intros [x | [c ts]]; reflexivity.
  Defined. (* data: the fold, which the Examples compute *)

  (** Every algebra morphism out of the terms is the fold. *)
  Lemma tm_fold_unique (Y : FunctorAlg vsig_functor) (g : AlgebraMor vsig_functor tm_algebra Y)
    : tm_fold_mor Y = g.
  Proof.
    apply path_algebramor. apply path_forall. intro n. apply path_forall. intro t.
    induction t as [n x | n c ts IH].
    - exact (ap10 (apD10 g.2 n) (inl x))^.
    - exact (ap (fun ts' => alg_map Y n (inr (c; ts'))) (path_forall _ _ IH)
               @ (ap10 (apD10 g.2 n) (inr (c; ts)))^).
  Qed.

  Theorem isinitial_tm_algebra
    : IsInitial (C := functoralg_precategory vsig_functor) tm_algebra.
  Proof.
    exact (fun Y => Build_Contr _ (tm_fold_mor Y) (tm_fold_unique Y)).
  Defined. (* computes: Lambek's inverse in the Example below reduces through the fold *)

End SignatureFunctor.

Arguments tm_fold {_ Sg _} Y {n} t.

(** The size of a λ-term, its number of nodes, as a fold. *)
Definition lam_size_algebra `{Funext} : FunctorAlg (vsig_functor lam_sig).
Proof.
  refine (Build_FunctorAlg (C := ScopeFam) _ (fun _ => Build_HSet nat) (fun n x => _)).
  destruct x as [v | [c ts]].
  - exact 1%nat.
  - destruct c.
    + exact (S (ts (inl (inr tt)) + ts (inr tt))%nat).
    + exact (S (ts (inr tt))).
Defined. (* data: the Example below folds into it *)

Example tm_fold_lam_size `{Funext} : tm_fold lam_size_algebra lam_apply = 5%nat
  := idpath.

(** Lambek's inverse finds the root of [λx. λy. x y]: an abstraction. *)
Example lambek_tm_root `{Funext}
  : match iso_inv (lambek _ (isinitial_tm_algebra lam_sig)) 0%nat lam_apply with
    | inl _ => None
    | inr (c; _) => Some c
    end = Some false
  := idpath.
