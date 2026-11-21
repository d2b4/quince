(** Simulations between types with a relation: the property class
    [IsSimulation f] (a homomorphism whose image is downward closed,
    the second condition merely), a proposition under Funext between
    ordinals; identity and composition; between ordinals a simulation
    is injective, its minimality witnesses are unique, and two
    simulations are equal under Funext; an order isomorphism is a
    simulation, so order isomorphisms of ordinals form a proposition
    and, under Univalence, [Ordinal] is a set; a set with a mere
    relation and an injective simulation into an ordinal is an
    ordinal.

    Re-proved from Coq-HoTT Sets.Ordinals (IsSimulation,
    isinjective_simulation, simulation_is_minimal, path_simulation,
    is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal,
    isordinal_simulation), which is above the kernel line of
    docs/standards/kernel.md; well-foundedness through the pullback
    of WellFounded.v replaces the upstream induction. Statements follow
    HoTT Book definition 10.3.11, lemma 10.3.12, corollary 10.3.13 and
    lemma 10.3.16, here between ordinals where the Book has extensional
    well-founded relations, and theorem 10.3.10 for ordinals only
    ([ishset_ordinal]); identity and composition are from the proof of
    theorem 10.3.14, whose standard notion of structure, and the
    category of corollary 10.3.15, are not here.

    Contents:
    1. Simulations, identity, composition, a proposition under Funext
    2. Injectivity and uniqueness between ordinals
    3. Order isomorphisms are simulations; [Ordinal] is a set
    4. Ordinals by an injective simulation, along an equivalence

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.Ordinals (IsSimulation,
    isinjective_simulation, simulation_is_minimal, path_simulation,
    is_simulation_isomorphism, ishprop_Isomorphism, ishset_Ordinal,
    isordinal_simulation); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    840 upstream lines; reproved.

    License: BSD 2-clause, derived from Coq-HoTT; notice in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import WellFounded Ordinal.
Local Open Scope hierarchy_scope.

(** * 1. Simulations, identity, composition, a proposition under Funext *)

Class IsSimulation {A B : Type} `{Lt A} `{Lt B} (f : A -> B) := {
  simulation_hom : forall {a a' : A}, a < a' -> f a < f a' ;
  simulation_minimal : forall {a : A} {b : B},
    b < f a -> merely {a' : A & ((a' < a) * (f a' = b))%type} }.

Arguments simulation_hom {A B _ _} f {_ a a'} _.
Arguments simulation_minimal {A B _ _} f {_ a b} _.

Global Instance issimulation_idmap {A : Type} `{Lt A} : IsSimulation (A := A) idmap.
Proof.
  constructor.
  - intros a a' r. exact r.
  - intros a b r. apply tr. exists b. exact (r, idpath).
Defined. (* data: a simulation carries its witnesses, which simulation_hom reduces *)

Global Instance issimulation_compose {A B C : Type} `{Lt A} `{Lt B} `{Lt C}
  (g : B -> C) (f : A -> B) `{!IsSimulation g} `{!IsSimulation f}
  : IsSimulation (g o f).
Proof.
  constructor.
  - intros a a' r. exact (simulation_hom g (simulation_hom f r)).
  - intros a c r.
    refine (Trunc_rec _ (simulation_minimal g r)). intros [b [rb eb]].
    refine (Trunc_rec _ (simulation_minimal f rb)). intros [a' [ra ea]].
    apply tr. exists a'. split.
    + exact ra.
    + exact (ap g ea @ eb).
Defined. (* data: a simulation carries its witnesses, which simulation_hom reduces *)

Global Instance ishprop_issimulation `{Funext} {A B : Type} `{IsOrdinal A}
  `{IsOrdinal B} (f : A -> B) : IsHProp (IsSimulation f).
Proof.
  apply hprop_allpath. intros [h1 m1] [h2 m2].
  destruct (path_ishprop h1 h2), (path_ishprop m1 m2).
  reflexivity.
Qed.

(** * 2. Injectivity and uniqueness between ordinals *)

Section Ordinals.
  Context {A B : Type} `{IsOrdinal A} `{IsOrdinal B}.

  Global Instance isinjective_simulation (f : A -> B) `{!IsSimulation f}
    : IsInjective f.
  Proof.
    intros a. induction (well_founded a) as [a _ IHa].
    intros b. revert a IHa.
    induction (well_founded b) as [b _ IHb]. intros a IHa e.
    apply extensional. intros c. split.
    - intros ca.
      assert (cb : f c < f b) by (destruct e; exact (simulation_hom f ca)).
      refine (Trunc_rec _ (simulation_minimal f cb)). intros [c' [c'b ec]].
      destruct (IHa c ca c' ec^). exact c'b.
    - intros cb.
      assert (ca : f c < f a) by (destruct e^; exact (simulation_hom f cb)).
      refine (Trunc_rec _ (simulation_minimal f ca)). intros [c' [c'a ec]].
      assert (e' : c' = c).
      { apply (IHb c cb c').
        - intros a' r. apply IHa. exact (transitivity r c'a).
        - exact ec. }
      destruct e'. exact c'a.
  Defined. (* data: an instance whose fields are computed with *)

  (** Between ordinals the minimality witness is unique, so it exists
      without truncation. *)
  Definition simulation_minimal_sig (f : A -> B) `{!IsSimulation f}
    {a : A} {b : B} (r : b < f a) : {a' : A & ((a' < a) * (f a' = b))%type}.
  Proof.
    assert (hp : IsHProp {a' : A & ((a' < a) * (f a' = b))%type}).
    { apply hprop_allpath. intros [a1 [r1 e1]] [a2 [r2 e2]].
      apply path_sigma_hprop; cbn.
      apply (injective f). exact (e1 @ e2^). }
    exact (Trunc_rec idmap (simulation_minimal f r)).
  Defined. (* data: its value is computed with *)

  (** Any two simulations agree. *)
  Lemma path_simulation `{Funext} (f g : A -> B)
    `{!IsSimulation f} `{!IsSimulation g} : f = g.
  Proof.
    apply path_forall; intros a.
    induction (well_founded a) as [a _ IH].
    apply extensional. intros b. split.
    - intros r.
      destruct (simulation_minimal_sig f r) as [a' [ra e]].
      destruct e. rewrite (IH a' ra). exact (simulation_hom g ra).
    - intros r.
      destruct (simulation_minimal_sig g r) as [a' [ra e]].
      destruct e. rewrite <- (IH a' ra). exact (simulation_hom f ra).
  Qed.
End Ordinals.

(** * 3. Order isomorphisms are simulations; [Ordinal] is a set *)

Global Instance issimulation_orderiso {A B : Type} `{Lt A} `{Lt B}
  (f : OrderIso A B) : IsSimulation f.1.
Proof.
  constructor.
  - intros a a' r. exact (fst (f.2 a a') r).
  - intros a b r. apply tr. exists (f.1^-1 b). split.
    + apply (f.2 _ _). rewrite eisretr. exact r.
    + apply eisretr.
Defined. (* data: a simulation carries its witnesses, which simulation_hom reduces *)

Global Instance ishprop_orderiso `{Funext} {A B : Type} `{IsOrdinal A}
  `{IsOrdinal B} : IsHProp (OrderIso A B).
Proof.
  apply hprop_allpath. intros f g.
  apply path_sigma_hprop. apply path_equiv.
  exact (path_simulation f.1 g.1).
Qed.

Global Instance ishset_ordinal `{Univalence} : IsHSet Ordinal.
Proof.
  apply istrunc_S. intros A B.
  exact (istrunc_equiv_istrunc (OrderIso A B) (equiv_path_ordinal A B)^-1%equiv).
Qed.

(** * 4. Ordinals by an injective simulation *)

(** A set with a mere relation and an injective simulation into an
    ordinal is an ordinal: extensionality and transitivity are
    reflected, well-foundedness is pulled back. *)
Lemma isordinal_simulation {A B : Type} `{Lt A} `{IsOrdinal B}
  `{IsHSet A} (mere : forall a a' : A, IsHProp (a < a'))
  (f : A -> B) `{!IsInjective f} `{!IsSimulation f}
  : IsOrdinal A.
Proof.
  constructor.
  - exact _.
  - exact mere.
  - intros a a' h. apply (injective f). apply extensional.
    intros b. split.
    + intros r.
      refine (Trunc_rec _ (simulation_minimal f r)). intros [c [ca e]].
      destruct e. exact (simulation_hom f (fst (h c) ca)).
    + intros r.
      refine (Trunc_rec _ (simulation_minimal f r)). intros [c [ca e]].
      destruct e. exact (simulation_hom f (snd (h c) ca)).
  - exact (iswellfounded_subrelation (pullback_rel lt f) lt
             (fun a a' r => simulation_hom f r)).
  - intros a b c ab bc.
    assert (ac : f a < f c)
      by exact (transitivity (simulation_hom f ab) (simulation_hom f bc)).
    refine (Trunc_rec _ (simulation_minimal f ac)). intros [a' [a'c e]].
    destruct (injective f _ _ e). exact a'c.
Qed.

(** Any type equivalent to an ordinal is an ordinal, with the relation
    transported along the equivalence; no resizing, the relation lands
    in the universe of the original one. *)
Definition lt_equiv {A B : Type} `{Lt B} (g : A <~> B) : Lt A
  := fun a a' => g a < g a'.

Lemma isordinal_equiv {A B : Type} `{IsOrdinal B} (g : A <~> B)
  : @IsOrdinal A (lt_equiv g).
Proof.
  pose (hs := istrunc_equiv_istrunc B (equiv_inverse g) : IsHSet A).
  assert (inj : IsInjective g) by (intros a a' e; exact (equiv_inj g e)).
  assert (sim : @IsSimulation A B (lt_equiv g) _ g).
  { constructor.
    - intros a a' r. exact r.
    - intros a b r. apply tr. exists (g^-1 b). split.
      + unfold lt, lt_equiv. rewrite eisretr. exact r.
      + apply eisretr. }
  exact (@isordinal_simulation A B (lt_equiv g) _ _ hs
           (fun a a' => ordinal_mere (g a) (g a')) g inj sim).
Qed.

(** The identity simulation computes on the ordinal [nat]. *)
Section Examples.
  #[local] Instance lt_nat_example : Lt nat := Spaces.Nat.Core.lt.

  Example simulation_hom_idmap
    : simulation_hom (A := nat) idmap (leq_refl 3) = leq_refl 3 := idpath.

  Example simulation_minimal_sig_idmap
    : (simulation_minimal_sig (A := nat) (B := nat) idmap
         (a := 3%nat) (b := 1%nat) (leq_succ_r (leq_refl 2))).1 = 1%nat
    := idpath.
End Examples.
