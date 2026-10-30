(** The cost monad. For a monoid [(M, op, e)], the writer monad sends a
    set [X] to [M × X]; its unit pairs with [e], and its bind combines
    the two costs by [op], so its three laws are the monoid laws. It is
    a [Monad] on [hset_precategory], with a Kleisli category. Costs are
    the writer at [(nat, +, 0)]: [Cost A = nat × A], with [cret] free,
    [tick] adding one step and [cbind] adding the costs, which is the
    writer's bind on the nose. Danielsson's graded rules become bounds
    on the first component, and his append, with one tick per clause,
    costs exactly [1 + 2 · length xs].

    Original, following Danielsson, "Lightweight semiformal time
    complexity analysis for purely functional data structures" (POPL
    2008, author's version), section 3, p. 2 (the tick, [return] at
    cost 0, [>>=] adding costs, and append at cost [1 + 2 m]); and
    Niu, Sterling, Grodin and Harper, "A cost-aware logical framework"
    (arXiv 2107.04663v2), section 1, p. 3 (the cost monad as the
    writer [C × −] for a monoid [C]). Statements only; the proofs are
    original.

    Contents:
    1. The writer monad over a monoid
    2. Its Kleisli category
    3. Costs
    4. Cost bounds
    5. Append

    Layer: Complexity.
    Dependencies: Categories Category, Functor, NaturalTransformation,
    Monad, RelativeKleisli, Kleisli; Numbers Nat; Hierarchy
    Operations, Notations, Monoid, List; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid List.
From Quince.Numbers Require Import Nat.
From Quince.Categories Require Import Category Functor NaturalTransformation Monad
  RelativeKleisli Kleisli.

Local Open Scope nat_scope.

(** * 1. The writer monad over a monoid *)

Section Writer.
  Context {M : Type} (op : M -> M -> M) (e : M) `{!IsMonoid op e}.

  Definition writer_ret {A : Type} (a : A) : M * A := (e, a).

  Definition writer_bind {A B : Type} (m : M * A) (f : A -> M * B) : M * B
    := (op (fst m) (fst (f (snd m))), snd (f (snd m))).

  Example writer_bind_pair (a b : M) : writer_bind (a, tt) (fun _ => (b, tt)) = (op a b, tt)
    := idpath.

  Lemma writer_ret_bind {A B : Type} (a : A) (f : A -> M * B)
    : writer_bind (writer_ret a) f = f a.
  Proof.
    unfold writer_bind, writer_ret. cbn. destruct (f a) as [m b]. cbn.
    exact (ap (fun z => (z, b)) (monoid_unit_l m)).
  Qed.

  Lemma writer_bind_ret {A : Type} (m : M * A) : writer_bind m writer_ret = m.
  Proof.
    destruct m as [m a]. unfold writer_bind, writer_ret. cbn.
    exact (ap (fun z => (z, a)) (monoid_unit_r m)).
  Qed.

  Lemma writer_bind_assoc {A B C : Type} (m : M * A) (f : A -> M * B) (g : B -> M * C)
    : writer_bind (writer_bind m f) g = writer_bind m (fun a => writer_bind (f a) g).
  Proof.
    destruct m as [m a]. unfold writer_bind. cbn.
    exact (ap (fun z => (z, _)) (sg_assoc _ _ _)^).
  Qed.

  Context `{Funext}.

  (** [X ↦ M × X] on sets. *)
  Definition writer_functor : Functor hset_precategory hset_precategory.
  Proof.
    snapply (Build_Functor hset_precategory hset_precategory
               (fun X => Build_HSet (M * X)) (fun X Y f p => (fst p, f (snd p)))).
    - exact _.
    - intro X. apply path_forall. intros [m x]. reflexivity.
    - intros X Y Z f g. apply path_forall. intros [m x]. reflexivity.
  Defined. (* data: writer_monad and its Kleisli category compute with it *)

  Example writer_functor_fmor (X Y : HSet) (f : X -> Y) (m : M) (x : X)
    : fmor writer_functor (a := X) (b := Y) f (m, x) = (m, f x) := idpath.

  Definition writer_unit : NatTrans (functor_identity hset_precategory) writer_functor
    := Build_NatTrans _ _ (functor_identity hset_precategory) writer_functor
         (fun X x => writer_ret x) (fun X Y f => idpath).

  Definition writer_mult
    : NatTrans (functor_compose writer_functor writer_functor) writer_functor
    := Build_NatTrans _ _ (functor_compose writer_functor writer_functor) writer_functor
         (fun X p => (op (fst p) (fst (snd p)), snd (snd p))) (fun X Y f => idpath).

  Example writer_mult_pair (X : HSet) (a b : M) (x : X)
    : writer_mult X (a, (b, x)) = (op a b, x) := idpath.

  (** The writer monad: its laws are the unit laws and associativity of [op]. *)
  Definition writer_monad : Monad hset_precategory.
  Proof.
    snapply (Build_Monad hset_precategory writer_functor writer_unit writer_mult).
    - intro X. apply path_forall. intros [m x]. exact (ap (fun z => (z, x)) (monoid_unit_l m)).
    - intro X. apply path_forall. intros [m x]. exact (ap (fun z => (z, x)) (monoid_unit_r m)).
    - intro X. apply path_forall. intros [m [n [l x]]].
      exact (ap (fun z => (z, x)) (sg_assoc m n l)).
  Defined. (* data: its Kleisli category computes with it *)

  (** Its bind is [writer_bind]. *)
  Example writer_monad_bind (X Y : HSet) (f : X -> M * Y) (p : M * X)
    : bind writer_monad (a := X) (b := Y) f p = writer_bind p f := idpath.

  (** * 2. Its Kleisli category *)

  Definition writer_kleisli : PreCategory := kleisli writer_monad.

  (** Composing in it binds. *)
  Example writer_kleisli_comp (X Y Z : HSet) (f : X -> M * Y) (g : Y -> M * Z) (x : X)
    : @cat_comp writer_kleisli _ _ (rkl (C := hset_precategory) X)
        (rkl (C := hset_precategory) Y) (rkl (C := hset_precategory) Z) f g x
      = writer_bind (f x) g
    := idpath.
End Writer.

(** * 3. Costs *)

(** A computation returning an [A] after a number of steps. *)
Definition Cost (A : Type) : Type := nat * A.

Definition cost {A : Type} (m : Cost A) : nat := fst m.

Definition cret {A : Type} (a : A) : Cost A := (0, a).

Definition cbind {A B : Type} (m : Cost A) (f : A -> Cost B) : Cost B
  := (fst m + fst (f (snd m)), snd (f (snd m))).

(** One step. *)
Definition tick {A : Type} (m : Cost A) : Cost A := (S (fst m), snd m).

Example tick_cret {A : Type} (a : A) : tick (cret a) = (1, a) := idpath.

(** [cret] and [cbind] are the writer's at [(nat, +, 0)], on the nose. *)
Example cret_writer {A : Type} (a : A) : cret a = writer_ret (M := nat) zero a := idpath.

Example cbind_writer {A B : Type} (m : Cost A) (f : A -> Cost B)
  : cbind m f = writer_bind (M := nat) plus m f := idpath.

(** The cost monad on sets, and its Kleisli category. *)
Definition cost_monad `{Funext} : Monad hset_precategory := writer_monad (M := nat) plus zero.

Example cost_monad_bind `{Funext} (X Y : HSet) (f : X -> Cost Y) (p : Cost X)
  : bind cost_monad (a := X) (b := Y) f p = cbind p f := idpath.

Lemma cost_cbind {A B : Type} (m : Cost A) (f : A -> Cost B)
  : cost (cbind m f) = cost m + cost (f (snd m)).
Proof. reflexivity. Qed.

(** * 4. Cost bounds *)

(** Danielsson's [Thunk n a], read as an upper bound on the cost. *)
Definition IsCostBounded {A : Type} (m : Cost A) (k : nat) : Type := cost m <= k.

Lemma bounded_cret {A : Type} (a : A) : IsCostBounded (cret a) 0.
Proof. exact (leq_refl 0). Qed.

Lemma bounded_tick {A : Type} (m : Cost A) (k : nat)
  : IsCostBounded m k -> IsCostBounded (tick m) (S k).
Proof. exact leq_succ. Qed.

Lemma bounded_cbind {A B : Type} (m : Cost A) (f : A -> Cost B) (k1 k2 : nat)
  (h1 : IsCostBounded m k1) (h2 : forall a, IsCostBounded (f a) k2)
  : IsCostBounded (cbind m f) (k1 + k2).
Proof. exact (nat_add_monotone h1 (h2 (snd m))). Qed.

(** * 5. Append *)

Local Open Scope list_scope.

(** Danielsson's append, one tick per clause. *)
Fixpoint append_c {A : Type} (xs ys : list A) : Cost (list A)
  := match xs with
     | nil => tick (cret ys)
     | x :: xs' => tick (cbind (append_c xs' ys) (fun r => tick (cret (x :: r))))
     end.

Example append_c_two : append_c (1 :: 2 :: nil) (3 :: nil) = (5, 1 :: 2 :: 3 :: nil)
  := idpath.

Lemma append_c_value {A : Type} (xs ys : list A) : snd (append_c xs ys) = xs ++ ys.
Proof.
  induction xs as [| x xs IH].
  - reflexivity.
  - exact (ap (cons x) IH).
Qed.

(** Its cost is [1 + 2 m] for [m] the length of the first list. *)
Lemma cost_append_c {A : Type} (xs ys : list A) : cost (append_c xs ys) = 1 + 2 * length xs.
Proof.
  induction xs as [| x xs IH].
  - reflexivity.
  - change (S (cost (append_c xs ys) + 1) = 1 + 2 * S (length xs)).
    rewrite IH. generalize (length xs). intro n. simpl.
    apply (ap (fun z => z.+2)). exact (nat_add_comm _ 1 @ (nat_add_succ_r _ _)^).
Qed.
