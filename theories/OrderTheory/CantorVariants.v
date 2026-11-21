(** Variants of Cantor's theorem for Sierpiński's theorem ([GCHtoAC]).
    No map [X → (X → Type)] or [X → (X → HProp)] is onto, and with
    propositional resizing no relation from [X] to its subsets that
    relates each [x] to at most one subset, up to mere equality, is
    total on subsets. A map into a sum that misses the left summand
    factors through the right one. A set injection lifts to the power
    sets by direct images. From these: if the power set of [X] injects
    into [X + Y] and [X + X] into [X], then the power set of [X]
    injects into [Y], and the same with paths of types in place of
    injections.

    Re-proved from Coq-HoTT Sets.GCHtoAC ([Cantor], [hCantor],
    [clean_sum], [Cantor_path_injection], [Cantor_rel],
    [InjectsInto_power_morph], [Cantor_injects_injects]); Dominik Kirst.
    [Cantor] is [cantor_type], [hCantor] [cantor_hprop], [clean_sum]
    [clean_sum], [Cantor_rel] [cantor_rel],
    [InjectsInto_power_morph] [injectsinto_power],
    [Cantor_path_injection] [cantor_path_injection] and
    [Cantor_injects_injects] [cantor_injects_injects]. [InjectsInto]
    and [Injection] are OrderTheory/Injection's, from Spaces.Card.

    Contents:
    1. Cantor's theorem for maps and relations
    2. Maps into a sum
    3. The power set of [X] injecting into [X + Y]

    Layer: OrderTheory.

    Provenance: Coq-HoTT; module HoTT.Sets.GCHtoAC (Cantor to
    Cantor_injects_injects); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    315 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core.
From Quince.Hierarchy Require Import Smallness.
From Quince.OrderTheory Require Import Injection CardinalEquivalences.

(** * 1. Cantor's theorem for maps and relations *)

(** The diagonal [x ↦ ¬ f x x] is not in the image of [f]. *)
Lemma cantor_type (X : Type) (f : X -> X -> Type)
  : {p : X -> Type & forall x, f x <> p}.
Proof.
  exists (fun x => ~ f x x). intros x e.
  assert (hx : f x x <-> ~ f x x)
    by exact (transport (fun g : X -> Type => f x x <-> g x) e (idmap, idmap)).
  exact (fst hx (snd hx (fun h => fst hx h h)) (snd hx (fun h => fst hx h h))).
Defined. (* data: [cantor_hprop] reuses its diagonal [x ↦ ¬ f x x] *)

(** The same for propositions: a path of [HProp]-valued families is one
    of the underlying [Type]-valued families. *)
Lemma cantor_hprop `{Funext} {X : Type} (f : X -> X -> HProp)
  : {p : X -> HProp & forall x, f x <> p}.
Proof.
  exists (fun x => Build_HProp (~ f x x)). intros x e.
  exact ((cantor_type X (fun x y => f x y)).2 x (ap (fun (g : X -> HProp) y => (g y : Type)) e)).
Qed.

(** A relation from [X] to its subsets, functional up to mere
    equality, misses a subset: the subset of the [x] outside every
    subset related to [x]. *)
Lemma cantor_rel `{PropResizing} `{Funext} (X : Type) (R : X -> (X -> HProp) -> HProp)
  : (forall x p p', R x p -> R x p' -> merely (p = p'))
    -> {p : X -> HProp & forall x, ~ R x p}.
Proof.
  intros hR.
  pose (pc x := Build_HProp (smalltype (forall p : X -> HProp, R x p -> ~ p x))).
  exists pc. intros x h.
  assert (hpc : pc x <-> ~ pc x).
  { split.
    - intros hx. exact (equiv_smalltype _ hx pc h).
    - intros hx. apply (equiv_smalltype _)^-1. intros p hp.
      refine (Trunc_rec _ (hR _ _ _ hp h)). intros e. destruct e^. exact hx. }
  exact (fst hpc (snd hpc (fun h' => fst hpc h' h')) (snd hpc (fun h' => fst hpc h' h'))).
Qed.

(** * 2. Maps into a sum *)

(** A map into [Y + Z] that never lands in [Y] lands in [Z]. *)
Definition clean_sum {X Y Z : Type} (f : X -> Y + Z)
  : (forall x y, f x <> inl y) -> forall x, {z : Z & inr z = f x}.
Proof.
  intros hf.
  enough (h : forall x a, a = f x -> {z : Z & inr z = f x})
    by (intros x; exact (h x (f x) idpath)).
  intros x [y|z] e.
  - destruct (hf x y e^).
  - exact (z; e).
Defined. (* data: [cantor_injects_injects] builds its injection from it *)

Example clean_sum_inr
  : (clean_sum (fun _ : Unit => inr true : Empty + Bool) (fun _ y _ => y) tt).1 = true
  := idpath.

(** * 3. The power set of [X] injecting into [X + Y] *)

(** Direct images along an injection. *)
Lemma injectsinto_power `{Univalence} (X Y : Type)
  : InjectsInto X Y -> InjectsInto (X -> HProp) (Y -> HProp).
Proof.
  apply Trunc_rec. intros [f hf].
  apply tr. exists (fun p y => merely {x : X & (p x * (y = f x))%type}).
  intros p q e. apply path_forall. intros x. apply path_iff_hprop; intros hx.
  - pose (hp := tr (x; (hx, idpath)) : merely {x' : X & (p x' * (f x = f x'))%type}).
    rewrite (ap10 e (f x)) in hp.
    refine (Trunc_rec _ hp). intros [x' [hq e']]. destruct (hf _ _ e')^. exact hq.
  - pose (hq := tr (x; (hx, idpath)) : merely {x' : X & (q x' * (f x = f x'))%type}).
    rewrite <- (ap10 e (f x)) in hq.
    refine (Trunc_rec _ hq). intros [x' [hp e']]. destruct (hf _ _ e')^. exact hp.
Qed.

Theorem cantor_path_injection `{Univalence} {X Y : Type}
  : (X -> HProp) = (X + Y) -> (X + X) = X -> Injection (X -> HProp) Y.
Proof.
  intros h1 h2.
  assert (h : X + Y = ((X -> HProp) * (X -> HProp))).
  { refine (h1^ @ _). refine (_ @ (path_sum_prod _ _ _)^).
    exact (ap (fun T => T -> HProp) h2^). }
  destruct (equiv_path _ _ h) as [f [g hfg hgf _]].
  pose (f' x := fst (f (inl x))). destruct (cantor_hprop f') as [p hp].
  pose (g' q := g (p, q)).
  assert (h' : forall q x, g' q <> inl x).
  { intros q x e. apply (hp x). unfold f'. rewrite <- e. unfold g'. by rewrite hfg. }
  exists (fun x => (clean_sum _ h' x).1). intros q q' e.
  assert (hqq' : g' q = g' q').
  { destruct (clean_sum _ h' q) as [z ez], (clean_sum _ h' q') as [z' ez'].
    cbn in e. destruct e. exact (ez^ @ ez'). }
  change (snd (p, q) = snd (p, q')).
  rewrite <- (hfg (p, q)), <- (hfg (p, q')). unfold g' in hqq'. by rewrite hqq'.
Qed.

Theorem cantor_injects_injects `{Univalence} `{PropResizing} {X Y : HSet}
  : InjectsInto (X -> HProp) (X + Y) -> InjectsInto (X + X) X
    -> InjectsInto (X -> HProp) Y.
Proof.
  intros h1 h2.
  assert (hF : InjectsInto ((X -> HProp) * (X -> HProp)) (X + Y)).
  { refine (InjectsInto_trans _ _ _ _ h1).
    refine (InjectsInto_trans _ _ _ _ (injectsinto_power _ _ h2)).
    rewrite path_sum_prod. exact (tr (Injection_refl _)). }
  refine (Trunc_rec _ hF). intros [f hf].
  pose (R x p := merely {q : X -> HProp & f (p, q) = inl x}).
  destruct (cantor_rel _ R) as [p hp].
  { intros x p p' h3 h4. refine (Trunc_rec _ h3). intros [q hq].
    refine (Trunc_rec _ h4). intros [q' hq']. apply tr.
    exact (ap fst (hf (p, q) (p', q') (hq @ hq'^))). }
  pose (f' q := f (p, q)).
  assert (h' : forall q x, f' q <> inl x).
  { intros q x e. apply (hp x). exact (tr (q; e)). }
  apply tr. exists (fun x => (clean_sum _ h' x).1). intros q q' e.
  assert (hqq' : f' q = f' q').
  { destruct (clean_sum _ h' q) as [z ez], (clean_sum _ h' q') as [z' ez'].
    cbn in e. destruct e. exact (ez^ @ ez'). }
  exact (ap snd (hf _ _ hqq')).
Qed.
