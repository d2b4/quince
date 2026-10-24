(** The generalised continuum hypothesis and excluded middle. Cantor's
    theorem in the form of injections: the power type of [X] does not
    inject into [X]. GCH says that a set [Y] between an infinite set
    [X] and its power type, in the order of injections, injects into
    [X] or receives an injection of the power type; by Cantor's theorem
    the two cases exclude each other, so GCH is a proposition. GCH
    implies excluded middle: for a proposition [P], the subsets of
    [nat] that are singletons or satisfy [P + ¬P] lie between [nat]
    and its power type, and neither case of GCH for them leaves [P]
    undecided. All of it assumes propositional resizing.

    Re-proved from Coq-HoTT Sets.GCH ([GCH], [Cantor_inj], [hprop_GCH],
    [hpaths], [sing], [Cantor_sing], [injective_proj1],
    [inject_sings], [CH_LEM], [GCH_LEM]); Dominik Kirst. Coq-HoTT's
    [hpaths x] is Hierarchy/Subsets' [singleton x], its power type
    Subsets' [X -> HProp], its local [sings] the definition [sings]
    here, [injective_proj1] the lemma [injective_pr1_hprop], and its
    [P \/ ~ P] is written out as [merely (P + ~ P)].

    Contents:
    1. Cantor's theorem for injections
    2. GCH, a proposition
    3. GCH implies excluded middle

    Layer: OrderTheory.
    Dependencies: Hierarchy Subsets, Smallness; HoTT Basics, Types,
    Universes.TruncType, Truncations.Core, Spaces.Nat.Core,
    OrderTheory/Cardinal.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Subsets Smallness.
From Quince.OrderTheory Require Import Cardinal.

(** * 1. Cantor's theorem for injections *)

(** No injection [(X → HProp) → X]: for an injection [i], the subset
    [p n := ∀ q, i q = n → ¬ q n] would satisfy [p (i p) ↔ ¬ p (i p)]. *)
Theorem cantor_injection `{PropResizing} `{Funext} (X : Type)
  : ~ Injection (X -> HProp) X.
Proof.
  intros [i hi].
  pose (p n := Build_HProp (smalltype (forall q, i q = n -> ~ q n))).
  enough (hp : p (i p) <-> ~ p (i p)).
  { apply hp; apply hp; intro h; by apply hp. }
  split.
  - intro h. exact (equiv_smalltype _ h p idpath).
  - intro h. apply (equiv_smalltype _)^-1. intros q e. by destruct (hi _ _ e).
Qed.

(** * 2. GCH, a proposition *)

(** The generalised continuum hypothesis. *)
Definition GCH : Type
  := forall X Y : HSet, infinite X -> InjectsInto X Y -> InjectsInto Y (X -> HProp)
     -> InjectsInto Y X + InjectsInto (X -> HProp) Y.

(** Under GCH, [nat] receives an injection from itself, so a set [Y]
    with injections [nat → Y → (nat → HProp)] falls in one case. *)
Example gch_nat (gch : GCH) (Y : HSet) (h1 : InjectsInto nat Y)
  (h2 : InjectsInto Y (nat -> HProp))
  : InjectsInto Y nat + InjectsInto (nat -> HProp) Y
  := gch (Build_HSet nat) Y (Injection_refl nat) h1 h2.

Theorem ishprop_GCH `{PropResizing} `{Funext} : IsHProp GCH.
Proof.
  repeat (napply istrunc_forall; intro).
  apply hprop_allpath. intros [h|h] [h'|h'].
  - apply ap, path_ishprop.
  - apply Empty_rec. exact (Trunc_rec (cantor_injection _) (InjectsInto_trans _ _ _ h' h)).
  - apply Empty_rec. exact (Trunc_rec (cantor_injection _) (InjectsInto_trans _ _ _ h h')).
  - apply ap, path_ishprop.
Qed.

(** * 3. GCH implies excluded middle *)

Section ExcludedMiddle.

  Context `{PropResizing} `{Funext} (X : HSet) (P : HProp).

  (** A subset is a singleton when it is [singleton x] for some [x]. *)
  Definition sing (p : X -> HProp) : Type := {x : X & p = singleton x}.

  Example sing_singleton (x : X) : sing (singleton x) := (x; idpath).

  (** The subsets that are singletons or satisfy [P + ¬P]. *)
  Definition sings : Type := {p : X -> HProp & merely (sing p + (P + ~ P))}.

  Example sings_singleton (x : X) : sings := (singleton x; tr (inl (x; idpath))).

  (** Cantor's argument against an injection of the power type into
      itself whose values are singletons. *)
  Lemma cantor_sing (i : (X -> HProp) -> (X -> HProp))
    : IsInjective i -> {p : X -> HProp & ~ sing (i p)}.
  Proof.
    intro hi.
    pose (p n := Build_HProp (smalltype (forall q, i q = singleton n -> ~ q n))).
    exists p. intros [n hn].
    enough (hp : p n <-> ~ p n).
    { apply hp; apply hp; intro h; by apply hp. }
    split.
    - intro h. exact (equiv_smalltype _ h p hn).
    - intro h. apply (equiv_smalltype _)^-1. intros q e.
      rewrite <- hn in e. by destruct (hi _ _ e).
  Qed.

  Lemma injective_pr1_hprop {Z : Type} (r : Z -> HProp)
    : IsInjective (@pr1 Z r).
  Proof. intros a b e. exact (path_sigma_hprop a b e). Qed.

  Lemma inject_sings : (P + ~ P) -> Injection (X -> HProp) sings.
  Proof.
    intro hp. exists (fun p => (p; tr (inr hp))).
    intros p q e. exact (ap pr1 e).
  Qed.

  (** CH for [X], at the set [sings], decides [P]. *)
  Theorem CH_LEM
    : (Injection X sings -> Injection sings (X -> HProp) -> ~ Injection sings X
       -> InjectsInto (X -> HProp) sings)
      -> merely (P + ~ P).
  Proof.
    intro ch. refine (Trunc_rec _ (ch _ _ _)).
    - intros [i hi].
      destruct (cantor_sing (fun p => (i p).1)) as [p hp].
      + intros x y e. apply hi. exact (injective_pr1_hprop _ _ _ e).
      + destruct (i p) as [q hq]; cbn in hp.
        refine (Trunc_rec _ hq).
        intros [h|h]; [destruct (hp h) | exact (tr h)].
    - exists (fun x => (singleton x; tr (inl (x; idpath)))).
      intros x y e. change (singleton x y).
      exact (transport (fun q : X -> HProp => q y) (ap pr1 e)^ idpath).
    - exists pr1. exact (injective_pr1_hprop _).
    - intro h. assert (hp' : ~ ~ (P + ~ P)).
      { intro hp. apply hp. right. intro p. apply hp. by left. }
      apply hp'. intro hp. clear hp'.
      exact (cantor_injection X (Injection_trans _ _ _ (inject_sings hp) h)).
  Qed.

End ExcludedMiddle.

(** GCH implies excluded middle, by [CH_LEM] for [nat]. *)
Theorem GCH_LEM `{PropResizing} `{Univalence} : GCH -> forall P : HProp, merely (P + ~ P).
Proof.
  intros gch P. apply (CH_LEM (Build_HSet nat)). intros h1 h2 h3.
  destruct (gch (Build_HSet nat) (Build_HSet (sings (Build_HSet nat) P))) as [h|h].
  - exact (Injection_refl nat).
  - exact (tr h1).
  - exact (tr h2).
  - apply Empty_rec. exact (Trunc_rec h3 h).
  - exact h.
Qed.
