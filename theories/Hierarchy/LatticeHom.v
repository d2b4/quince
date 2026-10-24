(** Homomorphisms of bounded lattices, finite meets along a list, and
    the Boolean prime ideal theorem as a hypothesis class.

    A bounded-lattice homomorphism into [Bool] is the characteristic
    function of a prime filter (Gehrke and van Gool, Lemma 3.9), and
    between Boolean algebras it preserves complements
    ([latticehom_compl]); into [Bool] the complement is [negb]
    ([latticehom_compl_bool]). [HasPrimeFilters B] says that a family
    of elements of [B] whose finite meets are all nonzero is sent to
    [true] by some homomorphism [B -> Bool]: the family generates a
    proper filter, and the homomorphism is a prime filter above it. For
    a Boolean algebra this is the Boolean prime ideal theorem, in the
    form Stone's representation theorem uses (Gehrke and van Gool,
    Theorem 3.10, for a filter and the ideal [{⊥}]); it is weaker than
    the axiom of choice and is taken as a hypothesis, as Topology/
    Ultrafilter takes [HasUltrafilters]. [list_meet c l] is the meet of
    [c] along [l], [⊤] on the empty list; on subsets it is
    Topology/CompactProductTop's. [list_join] is the dual, [⊥] on the
    empty list; on subsets it is Topology/Ultrafilter's.

    Original, following Gehrke and van Gool, *Topological Duality for
    Distributive Lattices*, arXiv:2203.03286v5: Lemma 3.9 and Theorem
    3.10 (p. 54).

    Contents:
    1. Homomorphisms of bounded lattices
    2. Finite meets and joins along a list
    3. The prime filter principle

    Layer: Hierarchy.
    Dependencies: Operations, Notations, List, Lattice, BoundedLattice,
    Complement, DistributiveLattice, BooleanAlgebra; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations List Lattice BoundedLattice
  Complement DistributiveLattice BooleanAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Homomorphisms of bounded lattices *)

Class IsBoundedLatticeHom {A B : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} (f : A -> B) := {
  latticehom_meet : forall x y, f (x ⊓ y) = f x ⊓ f y ;
  latticehom_join : forall x y, f (x ⊔ y) = f x ⊔ f y ;
  latticehom_top : f ⊤ = ⊤ ;
  latticehom_bot : f ⊥ = ⊥ }.

Definition issig_isboundedlatticehom {A B : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} (f : A -> B)
  : _ <~> IsBoundedLatticeHom f
  := ltac:(issig).

Global Instance ishprop_isboundedlatticehom `{Funext} {A B : Type}
  `{Meet A, Join A, Top A, Bot A} `{Meet B, Join B, Top B, Bot B} `{IsHSet B} (f : A -> B)
  : IsHProp (IsBoundedLatticeHom f).
Proof. exact (istrunc_equiv_istrunc _ (issig_isboundedlatticehom f)). Qed.

Global Instance isboundedlatticehom_idmap {A : Type} `{Meet A, Join A, Top A, Bot A}
  : IsBoundedLatticeHom (fun x : A => x)
  := {| latticehom_meet := fun _ _ => idpath ; latticehom_join := fun _ _ => idpath ;
        latticehom_top := idpath ; latticehom_bot := idpath |}.

Global Instance isboundedlatticehom_compose {A B C : Type} `{Meet A, Join A, Top A, Bot A}
  `{Meet B, Join B, Top B, Bot B} `{Meet C, Join C, Top C, Bot C}
  (g : B -> C) (f : A -> B) `{!IsBoundedLatticeHom g} `{!IsBoundedLatticeHom f}
  : IsBoundedLatticeHom (g o f).
Proof.
  snapply Build_IsBoundedLatticeHom; cbn.
  - intros x y. exact (ap g (latticehom_meet x y) @ latticehom_meet _ _).
  - intros x y. exact (ap g (latticehom_join x y) @ latticehom_join _ _).
  - exact (ap g latticehom_top @ latticehom_top).
  - exact (ap g latticehom_bot @ latticehom_bot).
Defined. (* data: the composite's witness *)

Example latticehom_meet_idmap_bool (x y : Bool)
  : latticehom_meet (f := fun x : Bool => x) x y = idpath
  := idpath.

(** Between Boolean algebras a homomorphism preserves complements, the
    complement being unique in a distributive lattice. *)
Lemma latticehom_compl {A B : Type} `{IsBooleanAlgebra A} `{IsBooleanAlgebra B}
  (f : A -> B) `{!IsBoundedLatticeHom f} (a : A)
  : f (compl a) = compl (f a).
Proof.
  apply (is_complement_unique (f a)).
  - split.
    + exact ((latticehom_join a (compl a))^ @ ap f (join_compl a) @ latticehom_top).
    + exact ((latticehom_meet a (compl a))^ @ ap f (meet_compl a) @ latticehom_bot).
  - exact (boolean_algebra_complement (f a)).2.
Qed.

Lemma latticehom_compl_bool {A : Type} `{IsBooleanAlgebra A}
  (f : A -> Bool) `{!IsBoundedLatticeHom f} (a : A)
  : f (compl a) = negb (f a).
Proof. refine (latticehom_compl f a @ _). by destruct (f a). Qed.

(** * 2. Finite meets and joins along a list *)

Fixpoint list_meet {B I : Type} `{Meet B, Top B} (c : I -> B) (l : list I) : B
  := match l with
     | nil => ⊤
     | cons i m => c i ⊓ list_meet c m
     end.

Example list_meet_bool_cons (c : nat -> Bool) (i : nat) (l : list nat)
  : list_meet c (cons i l) = andb (c i) (list_meet c l)
  := idpath.

Example list_meet_bool_example : list_meet (fun b : Bool => b) (cons true (cons false nil)) = false
  := idpath.

(** A homomorphism into [Bool] is [true] on a finite meet exactly when
    it is [true] on every term. *)
Lemma latticehom_list_meet_true {A I : Type} `{Meet A, Join A, Top A, Bot A}
  (f : A -> Bool) `{!IsBoundedLatticeHom f} (c : I -> A) (l : list I)
  (t : forall i, InList i l -> f (c i) = true)
  : f (list_meet c l) = true.
Proof.
  induction l as [| i l IH]; cbn.
  - exact latticehom_top.
  - refine (latticehom_meet _ _ @ _).
    refine (ap011 andb (t i (inl idpath)) (IH (fun j u => t j (inr u)))).
Qed.

Lemma latticehom_list_meet_false {A I : Type} `{Meet A, Join A, Top A, Bot A}
  (f : A -> Bool) `{!IsBoundedLatticeHom f} (c : I -> A) (l : list I)
  (e : f (list_meet c l) = false)
  : {i : I & (InList i l * (f (c i) = false))%type}.
Proof.
  induction l as [| i l IH]; cbn in e.
  - destruct (false_ne_true (e^ @ latticehom_top)).
  - rewrite latticehom_meet in e.
    destruct (dec_paths (f (c i)) false) as [fi | nfi].
    + exact (i; (inl idpath, fi)).
    + assert (ti : f (c i) = true) by (destruct (f (c i)); [reflexivity | destruct (nfi idpath)]).
      rewrite ti in e.
      destruct (IH e) as [j [u p]]. exact (j; (inr u, p)).
Defined. (* data: the index found *)

(** Finite joins along a list, [⊥] on the empty list, dually. *)
Fixpoint list_join {B I : Type} `{Join B, Bot B} (c : I -> B) (l : list I) : B
  := match l with
     | nil => ⊥
     | cons i m => c i ⊔ list_join c m
     end.

Example list_join_bool_example : list_join (fun b : Bool => b) (cons false (cons true nil)) = true
  := idpath.

(** A homomorphism into [Bool] is [true] on a finite join exactly when
    it is [true] on some term. *)
Lemma latticehom_list_join_intro {A I : Type} `{Meet A, Join A, Top A, Bot A}
  (f : A -> Bool) `{!IsBoundedLatticeHom f} (c : I -> A) (l : list I) (i : I)
  (il : InList i l) (t : f (c i) = true)
  : f (list_join c l) = true.
Proof.
  induction l as [| j l IH]; [destruct il |]. cbn.
  refine (latticehom_join _ _ @ _). destruct il as [p | il].
  - destruct p. rewrite t. reflexivity.
  - rewrite (IH il). by destruct (f (c j)).
Qed.

Lemma latticehom_list_join_true {A I : Type} `{Meet A, Join A, Top A, Bot A}
  (f : A -> Bool) `{!IsBoundedLatticeHom f} (c : I -> A) (l : list I)
  (e : f (list_join c l) = true)
  : {i : I & (InList i l * (f (c i) = true))%type}.
Proof.
  induction l as [| i l IH]; cbn in e.
  - destruct (false_ne_true (latticehom_bot^ @ e)).
  - rewrite latticehom_join in e.
    destruct (dec_paths (f (c i)) true) as [ti | nti].
    + exact (i; (inl idpath, ti)).
    + assert (fi : f (c i) = false) by (destruct (f (c i)); [destruct (nti idpath) | reflexivity]).
      rewrite fi in e.
      destruct (IH e) as [j [u p]]. exact (j; (inr u, p)).
Defined. (* data: the index found *)

(** * 3. The prime filter principle *)

Class HasPrimeFilters (B : Type) `{Meet B, Join B, Top B, Bot B}
  := prime_filter_above : forall (I : Type) (c : I -> B),
       (forall l : list I, list_meet c l <> ⊥)
       -> merely {h : B -> Bool & (IsBoundedLatticeHom h * forall i, h (c i) = true)%type}.
