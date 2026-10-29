(** The Cartesian cube category. A dimension term in [n] names is a
    name or an endpoint, in [Fin n + Bool]; dimension terms are a
    relative monad on [Fin], the unit naming a variable and the Kleisli
    extension substituting. The cube category is the opposite of its
    Kleisli category: a morphism from [m] to [n] is an [n]-tuple of
    terms in [m] names, and composition substitutes. Faces set a name
    to an endpoint, degeneracies forget a name, the diagonal identifies
    the last two; the hom-sets decide equality, [0] is terminal and
    [m + n] is the product of [m] and [n].

    Original, following Buchholtz and Morehouse, "Varieties of cubical
    sets", RAMiCS 2017, arXiv 1701.08189v2, Definition 2 (page 6): the
    cube category is the syntactic category of a theory, here with all
    structural rules and no operations; Angiuli et al., "Syntax and
    models of Cartesian cubical type theory", MSCS 31(4) (2021), page
    427: the free finite product category on a bipointed interval;
    Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), page 109,
    footnote 2: the Kleisli category of the monad [I + 2].

    Contents:
    1. Dimension terms and their relative monad
    2. The Cartesian cube category
    3. Faces, degeneracies and diagonals
    4. Decidable hom-sets
    5. The terminal object and binary products

    Layer: TypeTheory.
    Dependencies: SyntaxMonad; Categories Category, Functor,
    RelativeMonad, RelativeKleisli, Terminal, BinProduct; Hierarchy
    FinSets; Combinatorics FinArith; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeKleisli Terminal
  BinProduct.
From Quince.Combinatorics Require Import FinArith.
From Quince.TypeTheory Require Import SyntaxMonad.

(** * 1. Dimension terms and their relative monad *)

(** A name or an endpoint. *)
Definition dim_term (n : nat) : HSet := Build_HSet (Fin n + Bool).

(** Substitution of dimension terms for names. *)
Definition dim_bind {m n : nat} (f : Fin m -> Fin n + Bool) (r : Fin m + Bool) : Fin n + Bool
  := match r with inl i => f i | inr b => inr b end.

Example dim_bind_end {m n : nat} (f : Fin m -> Fin n + Bool) (b : Bool)
  : dim_bind f (inr b) = inr b
  := idpath.

Section CubeMonad.

  Context `{Funext}.

  Definition cube_relmonad : RelMonad fin_functor.
  Proof.
    snapply (Build_RelMonad scope_precategory hset_precategory fin_functor dim_term
               (fun n => inl) (fun m n f => dim_bind f)).
    - intros m n f. reflexivity.
    - intro m. apply path_forall. intros [i|b]; reflexivity.
    - intros l m n f g. apply path_forall. intros [i|b]; reflexivity.
  Defined. (* data: the cube category below composes with it *)

  Example cube_relmonad_ob (n : nat) : cube_relmonad n = dim_term n := idpath.

  (** * 2. The Cartesian cube category *)

  Definition cart_cube : PreCategory := opposite (rel_kleisli cube_relmonad).

  (** The context of [n] names. *)
  Definition cube (n : nat) : cart_cube := rkl (C := scope_precategory) n.

  (** A morphism from [m] to [n] is an [n]-tuple of terms in [m] names. *)
  Example cart_cube_hom (m n : nat) : hom (cube m) (cube n) = (Fin n -> Fin m + Bool)
    := idpath.

  (** [f] then [g] substitutes [f] into [g]. *)
  Example cart_cube_comp (l m n : nat) (f : Fin m -> Fin l + Bool) (g : Fin n -> Fin m + Bool)
    (x : Fin n)
    : @cat_comp cart_cube _ _ (cube l) (cube m) (cube n) f g x = dim_bind f (g x)
    := idpath.

  Example cart_cube_id (n : nat) (x : Fin n)
    : (cat_id (cube n) : Fin n -> Fin n + Bool) x = inl x
    := idpath.

  (** * 3. Faces, degeneracies and diagonals *)

  (** [fin_skip k] enumerates [Fin (S n)] without [k]. *)
  Fixpoint fin_skip {n : nat} : Fin (S n) -> Fin n -> Fin (S n)
    := match n with
       | O => fun _ j => match j with end
       | S n' => fun k j =>
           match k with
           | inr _ => inl j
           | inl k' => match j with
                       | inr _ => inr tt
                       | inl j' => inl (fin_skip k' j')
                       end
           end
       end.

  (** [fin_punch k j] is [j]'s position in [Fin (S n)] without [k], or
      [inr tt] at [k]. *)
  Fixpoint fin_punch {n : nat} : Fin (S n) -> Fin (S n) -> Fin n + Unit
    := match n with
       | O => fun _ _ => inr tt
       | S n' => fun k j =>
           match k, j with
           | inr _, inr _ => inr tt
           | inr _, inl j' => inl j'
           | inl _, inr _ => inl (inr tt)
           | inl k', inl j' => match fin_punch k' j' with
                               | inl i => inl (inl i)
                               | inr _ => inr tt
                               end
           end
       end.

  Lemma fin_punch_skip {n : nat} (k : Fin (S n)) (j : Fin n)
    : fin_punch k (fin_skip k j) = inl j.
  Proof.
    induction n as [|n IH].
    - destruct j.
    - destruct k as [k|[]].
      + destruct j as [j|[]].
        * cbn. rewrite IH. reflexivity.
        * reflexivity.
      + reflexivity.
  Qed.

  (** The face [x_k := e]. *)
  Definition cube_face (n : nat) (k : Fin (S n)) (e : Bool) : hom (cube n) (cube (S n))
    := fun j => match fin_punch k j with inl i => inl i | inr _ => inr e end.

  (** The degeneracy forgetting the name [k]. *)
  Definition cube_degen (n : nat) (k : Fin (S n)) : hom (cube (S n)) (cube n)
    := fun j => inl (fin_skip k j).

  (** The diagonal sending the last two names to one. *)
  Definition cube_diag (n : nat) : hom (cube (S n)) (cube (S (S n)))
    := fun j => match j with inl i => inl i | inr _ => inl (inr tt) end.

  (** The last face of the square at [1] is [(x_0, 1)]. *)
  Example cube_face_square
    : cube_face 1 (inr tt) true (inl (inr tt)) = inl (inr tt)
      /\ cube_face 1 (inr tt) true (inr tt) = inr true
    := (idpath, idpath).

  Lemma cube_face_degen (n : nat) (k : Fin (S n)) (e : Bool)
    : cat_comp (cube_face n k e) (cube_degen n k) = cat_id (cube n).
  Proof.
    apply path_forall. intro j.
    change (cube_face n k e (fin_skip k j) = inl j).
    unfold cube_face. rewrite fin_punch_skip. reflexivity.
  Qed.

  Lemma cube_diag_degen_last (n : nat)
    : cat_comp (cube_diag n) (cube_degen (S n) (inr tt)) = cat_id (cube (S n)).
  Proof.
    apply path_forall. intro j. reflexivity.
  Qed.

  Lemma cube_diag_degen_penult (n : nat)
    : cat_comp (cube_diag n) (cube_degen (S n) (inl (inr tt))) = cat_id (cube (S n)).
  Proof.
    apply path_forall. intros [j|[]]; [destruct n as [|n]; [destruct j|] |]; reflexivity.
  Qed.

  (** * 4. Decidable hom-sets *)

  (** Tuples over a type with decidable paths have decidable paths,
      by induction on the length, so that the decision computes. *)
  Definition decidablepaths_fin_fun (n : nat) (X : Type) `{DecidablePaths X}
    : DecidablePaths (Fin n -> X).
  Proof.
    induction n as [|n IH]; intros f g.
    - left. apply path_forall. intros [].
    - destruct (IH (f o inl) (g o inl)) as [p|np].
      + destruct (dec_paths (f (inr tt)) (g (inr tt))) as [q|nq].
        * left. apply path_forall. intros [i|[]].
          -- exact (ap10 p i).
          -- exact q.
        * right. intro r. exact (nq (ap10 r _)).
      + right. intro r. exact (np (ap (fun h => h o inl) r)).
  Defined. (* data: the decision, which the Example below runs *)

  Global Instance decidablepaths_cube_hom (m n : nat) : DecidablePaths (hom (cube m) (cube n))
    := decidablepaths_fin_fun n (Fin m + Bool).

  (** The two endpoints of the interval are told apart. *)
  Example cube_face_ends_ne
    : match dec_paths (A := hom (cube 0) (cube 1)) (cube_face 0 (inr tt) false)
              (cube_face 0 (inr tt) true) with
      | inl _ => false
      | inr _ => true
      end = true
    := idpath.

  (** * 5. The terminal object and binary products *)

  Lemma isterminal_cube_zero : IsTerminal (cube 0).
  Proof.
    intro a.
    snrefine (Build_Contr _ (fun x : Fin 0 => match x with end) _).
    intro f. apply path_forall. intros [].
  Qed.

  Definition cube_pr1 (m n : nat) : hom (cube (m + n)) (cube m)
    := fun i => inl (equiv_fin_add m n (inl i)).

  Definition cube_pr2 (m n : nat) : hom (cube (m + n)) (cube n)
    := fun j => inl (equiv_fin_add m n (inr j)).

  Definition cube_pair {l m n : nat} (f : hom (cube l) (cube m)) (g : hom (cube l) (cube n))
    : hom (cube l) (cube (m + n))
    := fun x => match (equiv_fin_add m n)^-1 x with inl i => f i | inr j => g j end.

  Lemma isbinproduct_cube (m n : nat) : IsBinProduct (cube_pr1 m n) (cube_pr2 m n).
  Proof.
    intros [l] f g.
    change (Fin m -> Fin l + Bool) in f. change (Fin n -> Fin l + Bool) in g.
    snrefine (Build_Contr _ (cube_pair f g; _) _).
    - split.
      + apply path_forall. intro i.
        change (cube_pair f g (equiv_fin_add m n (inl i)) = f i).
        unfold cube_pair. rewrite eissect. reflexivity.
      + apply path_forall. intro j.
        change (cube_pair f g (equiv_fin_add m n (inr j)) = g j).
        unfold cube_pair. rewrite eissect. reflexivity.
    - intros [h [p q]]. apply path_sigma_hprop. cbn.
      apply path_forall. intro x.
      rewrite <- (eisretr (equiv_fin_add m n) x).
      unfold cube_pair. rewrite eissect.
      destruct ((equiv_fin_add m n)^-1 x) as [i|j].
      + exact (ap10 p i)^.
      + exact (ap10 q j)^.
  Qed.

  Definition cube_binproduct (m n : nat) : BinProduct (cube m) (cube n)
    := Build_BinProduct _ _ _ (cube (m + n)) (cube_pr1 m n) (cube_pr2 m n) (isbinproduct_cube m n).

  Example cube_binproduct_ob (m n : nat) : bp_ob (cube_binproduct m n) = cube (m + n)
    := idpath.

End CubeMonad.
