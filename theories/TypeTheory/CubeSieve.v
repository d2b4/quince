(** Decidable sieves on the Cartesian cubes. A sieve on [c] is a set
    of morphisms into [c] closed under precomposition; it is decidable
    when membership is a Boolean function, so that decidable sieves form
    a set without univalence. Pulling back along [h : d -> c] makes them
    a presheaf on the cubes, the subpresheaf [Ω_dec] of the subobject
    classifier, which is the object of cofibrations. They contain the
    sieves of all and of no morphisms and are closed under disjunction
    and conjunction, and these commute with pullback.

    Original. Orton and Pitts, "Axioms for modelling cubical type theory
    in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition
    8.3, page 28: [Ω_dec], the decidable sieves; Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, "Syntax and models of Cartesian
    cubical type theory", MSCS 31(4) (2021), page 462: [Ω_dec] as the
    object of cofibrations.

    Contents:
    1. Decidable sieves and pullback
    2. The presheaf of cofibrations
    3. Top, bottom, disjunction and conjunction

    Layer: TypeTheory.
    Dependencies: CartesianCube; Categories Category, Functor; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor.
From Quince.TypeTheory Require Import CartesianCube.

(** * 1. Decidable sieves and pullback *)

Section Sieves.

  Context `{Funext}.

  (** A decidable sieve on [c]: a Boolean membership of morphisms into
      [c], closed under precomposition. *)
  Record DSieve (c : cart_cube) := {
    ds_mem : forall d : cart_cube, hom d c -> Bool ;
    ds_closed : forall (d e : cart_cube) (g : hom e d) (f : hom d c),
      ds_mem d f = true -> ds_mem e (cat_comp g f) = true }.

  Arguments ds_mem {c} _ {d} _.
  Arguments ds_closed {c} _ {d e} _ _ _.

  (** [f] lies in [φ]. *)
  Definition ds_holds {c d : cart_cube} (φ : DSieve c) (f : hom d c) : Type
    := ds_mem φ f = true.

  Definition issig_dsieve (c : cart_cube)
    : {m : forall d : cart_cube, hom d c -> Bool
       & forall (d e : cart_cube) (g : hom e d) (f : hom d c),
         m d f = true -> m e (cat_comp g f) = true}
      <~> DSieve c
    := ltac:(issig).

  Global Instance ishset_dsieve (c : cart_cube) : IsHSet (DSieve c)
    := istrunc_equiv_istrunc _ (issig_dsieve c).

  (** Decidable sieves with the same members are equal. *)
  Lemma path_dsieve {c : cart_cube} (φ ψ : DSieve c)
    : (forall (d : cart_cube) (f : hom d c), ds_mem φ f = ds_mem ψ f) -> φ = ψ.
  Proof.
    destruct φ as [m p], ψ as [m' p']. cbn. intro e.
    assert (q : m = m')
      by (apply path_forall; intro d; apply path_forall; intro f; exact (e d f)).
    destruct q. apply ap. apply path_ishprop.
  Qed.

  (** The pullback of [φ] along [h] holds at [f] when [φ] holds at [f]
      then [h]. *)
  Definition ds_pull {c d : cart_cube} (φ : DSieve c) (h : hom d c) : DSieve d.
  Proof.
    refine (Build_DSieve d (fun e (f : hom e d) => ds_mem φ (@cat_comp cart_cube _ _ e d c f h)) _).
    intros e e' g f p. change (ds_mem φ (cat_comp (cat_comp g f) h) = true).
    rewrite <- assoc. exact (ds_closed φ g _ p).
  Defined. (* data: the members, which [cof_psh] and [ds_or_and_ends] compute *)

  Lemma ds_pull_id (c : cart_cube) : (fun φ : DSieve c => ds_pull φ (cat_id c)) = idmap.
  Proof.
    apply path_forall. intro φ. apply path_dsieve. intros d f. exact (ap (ds_mem φ) (id_right f)).
  Qed.

  Lemma ds_pull_comp (a b c : cart_cube) (f : hom b a) (g : hom c b)
    : (fun φ : DSieve a => ds_pull φ (cat_comp g f)) = (fun φ => ds_pull (ds_pull φ f) g).
  Proof.
    apply path_forall. intro φ. apply path_dsieve. intros d k. exact (ap (ds_mem φ) (assoc k g f)).
  Qed.

  (** * 2. The presheaf of cofibrations *)

  Definition cof_psh : Functor (opposite cart_cube) hset_precategory.
  Proof.
    snapply (Build_Functor (opposite cart_cube) hset_precategory
               (fun c : cart_cube => @Build_HSet (DSieve c) (ishset_dsieve c))
               (fun a b h φ => ds_pull φ h)).
    - intro c. exact (ds_pull_id c).
    - intros a b c f g. exact (ds_pull_comp a b c f g).
  Defined. (* data: the presheaf, whose action [cof_psh_mor] computes *)

  Example cof_psh_mor {c d : cart_cube} (h : hom d c) (φ : DSieve c)
    : fmor cof_psh (a := c) (b := d) h φ = ds_pull φ h
    := idpath.

  (** * 3. Top, bottom, disjunction and conjunction *)

  (** The sieves of all and of no morphisms, [1] and [0]. *)
  Definition ds_top (c : cart_cube) : DSieve c
    := Build_DSieve c (fun _ _ => true) (fun _ _ _ _ p => p).

  Definition ds_bot (c : cart_cube) : DSieve c
    := Build_DSieve c (fun _ _ => false) (fun _ _ _ _ p => p).

  Example ds_top_bot (c : cart_cube) : ds_mem (ds_top c) (cat_id c) = true
    /\ ds_mem (ds_bot c) (cat_id c) = false
    := (idpath, idpath).

  Lemma ds_pull_top {c d : cart_cube} (h : hom d c) : ds_pull (ds_top c) h = ds_top d.
  Proof. apply path_dsieve. reflexivity. Qed.

  Lemma ds_pull_bot {c d : cart_cube} (h : hom d c) : ds_pull (ds_bot c) h = ds_bot d.
  Proof. apply path_dsieve. reflexivity. Qed.

  Definition ds_or {c : cart_cube} (φ ψ : DSieve c) : DSieve c.
  Proof.
    refine (Build_DSieve c (fun d f => orb (ds_mem φ f) (ds_mem ψ f)) _).
    intros d e g f.
    change (orb (ds_mem φ f) (ds_mem ψ f) = true
            -> orb (ds_mem φ (cat_comp g f)) (ds_mem ψ (cat_comp g f)) = true).
    pose proof (ds_closed φ g f) as cφ. pose proof (ds_closed ψ g f) as cψ.
    destruct (ds_mem φ f), (ds_mem ψ f); intro p.
    - rewrite (cφ idpath). reflexivity.
    - rewrite (cφ idpath). reflexivity.
    - rewrite (cψ idpath). destruct (ds_mem φ (cat_comp g f)); reflexivity.
    - destruct (false_ne_true p).
  Defined. (* data: the members, which [ds_or_and_ends] computes *)

  Definition ds_and {c : cart_cube} (φ ψ : DSieve c) : DSieve c.
  Proof.
    refine (Build_DSieve c (fun d f => andb (ds_mem φ f) (ds_mem ψ f)) _).
    intros d e g f.
    change (andb (ds_mem φ f) (ds_mem ψ f) = true
            -> andb (ds_mem φ (cat_comp g f)) (ds_mem ψ (cat_comp g f)) = true).
    pose proof (ds_closed φ g f) as cφ. pose proof (ds_closed ψ g f) as cψ.
    destruct (ds_mem φ f), (ds_mem ψ f); intro p.
    - rewrite (cφ idpath), (cψ idpath). reflexivity.
    - destruct (false_ne_true p).
    - destruct (false_ne_true p).
    - destruct (false_ne_true p).
  Defined. (* data: the members, which [ds_or_and_ends] computes *)

  Lemma ds_pull_or {c d : cart_cube} (φ ψ : DSieve c) (h : hom d c)
    : ds_pull (ds_or φ ψ) h = ds_or (ds_pull φ h) (ds_pull ψ h).
  Proof. apply path_dsieve. reflexivity. Qed.

  Lemma ds_pull_and {c d : cart_cube} (φ ψ : DSieve c) (h : hom d c)
    : ds_pull (ds_and φ ψ) h = ds_and (ds_pull φ h) (ds_pull ψ h).
  Proof. apply path_dsieve. reflexivity. Qed.

  Lemma ds_holds_or {c d : cart_cube} (φ ψ : DSieve c) (f : hom d c)
    : ds_holds (ds_or φ ψ) f <-> ds_holds φ f + ds_holds ψ f.
  Proof.
    unfold ds_holds. cbn. destruct (ds_mem φ f), (ds_mem ψ f); split; cbn; intro p;
      try exact idpath; try exact (inl idpath); try exact (inr idpath);
      try destruct (false_ne_true p); destruct p as [p|p]; exact (Empty_rec (false_ne_true p)).
  Qed.

  Lemma ds_holds_and {c d : cart_cube} (φ ψ : DSieve c) (f : hom d c)
    : ds_holds (ds_and φ ψ) f <-> ds_holds φ f * ds_holds ψ f.
  Proof.
    unfold ds_holds. cbn. destruct (ds_mem φ f), (ds_mem ψ f); split; cbn; intro p;
      try exact (idpath, idpath); try exact idpath;
      try destruct (false_ne_true p); destruct p as [p q];
      first [exact (Empty_rec (false_ne_true p)) | exact (Empty_rec (false_ne_true q))].
  Qed.


  (** On any cube, [0 ∨ 1] holds at the identity and [0 ∧ 1] does not. *)
  Example ds_or_and_ends (c : cart_cube)
    : ds_mem (ds_or (ds_bot c) (ds_top c)) (cat_id c) = true
      /\ ds_mem (ds_and (ds_bot c) (ds_top c)) (cat_id c) = false
    := (idpath, idpath).

End Sieves.

Arguments ds_mem {_ c} _ {d} _.
Arguments ds_closed {_ c} _ {d e} _ _ _.
