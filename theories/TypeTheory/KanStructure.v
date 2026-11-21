(** Uniform Kan composition structures on a presheaf of codes over a
    cubical set. A composition problem is a line [x], a natural
    generalised element of [Γ] at [[n + 1]] whose last name [z] is the
    direction of composition, two ends [r] and [r'] in [[n]], a
    cofibration [φ] on [[n]], a tube on the sieve [φ] pulled back to
    [[n + 1]], and a cap on the face sieve [z = r] that agrees with the
    tube where both are defined. A Kan structure gives a composite on
    the face [z = r'] that agrees with the tube and with the cap, and
    commutes with restriction along every map [h : [k] -> [n]], acting on
    the line by [h] extended by a fresh name. Kan structures form a set,
    and two are equal when their composites have the same values.

    A cap is a family on the face sieve [z = r] of [[n + 1]] rather than
    a section over [[n]]; the two correspond through [⟨id, r/z⟩], and
    the face form states the cap law, that the composite is the cap
    where [r = r'], as agreement with the cap.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), Definition 1, page 431 (diagonal Kan composition from
    [r] to [r'], equal to the tube on [α] and to the cap where
    [r = r']); Cohen, Coquand, Huber and Mörtberg, "Cubical type theory",
    TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, Definition 13,
    page 19, for the uniformity in [I]; Orton and Pitts, "Axioms for
    modelling cubical type theory in a topos", LMCS 14(4:23) (2018),
    arXiv 1712.04864v4, Definition 5.7, page 10.

    Contents:
    1. The face sieve
    2. Tubes, caps and their restriction
    3. Kan structures

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily.

Section KanStructure.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. The face sieve *)

  Lemma cube_lift_wk {k n : nat} (h : hom (cube k) (cube n))
    : cat_comp (cube_lift h) (cube_wk n) = cat_comp (cube_wk k) h.
  Proof. apply path_forall. intro i. reflexivity. Qed.

  (** The last name [z] of [[n + 1]]. *)
  Definition dim_last (n : nat) : dim_term (S n) := inl (inr tt).

  Example dim_last_inst (n : nat) (r : dim_term n) : dim_subst (dim_last n) (dim_inst n r) = r
    := idpath.

  (** The face [z = r] of [[n + 1]]. *)
  Definition cap_sieve (n : nat) (r : dim_term n) : DSieve (cube (S n))
    := ds_eq (dim_last n) (dim_subst r (cube_wk n)).

  Example cap_sieve_end : ds_holds (cap_sieve 0 (inr false)) (dim_inst 0 (inr false)) := idpath.

  Lemma cap_sieve_pull {k n : nat} (h : hom (cube k) (cube n)) (r : dim_term n)
    : ds_pull (cap_sieve n r) (cube_lift h) = cap_sieve k (dim_subst r h).
  Proof.
    unfold cap_sieve. refine (ds_pull_eq _ _ _ @ _). apply ap.
    refine ((dim_subst_comp r _ _)^ @ _). refine (ap (dim_subst r) (cube_lift_wk h) @ _).
    exact (dim_subst_comp r (cube_wk k) h).
  Qed.

  (** [(f ⟨s/z⟩) wk = f]: instantiating the last dimension, then
      weakening, is the identity. *)
  Lemma cap_read_map {n : nat} (s : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : cat_comp (cat_comp f (dim_inst n s)) (cube_wk n) = f.
  Proof. exact ((assoc f _ _)^ @ ap (cat_comp f) (dim_inst_wk n s) @ id_right f). Qed.

  (** Where [r f = r' f], [f ⟨r'/z⟩] lies in the face [z = r]. *)
  Lemma eq_face_holds {n : nat} (r r' : dim_term n) {m : cart_cube} (f : hom m (cube n))
    (h : ds_holds (ds_eq r r') f)
    : ds_holds (cap_sieve n r) (cat_comp f (dim_inst n r')).
  Proof.
    apply (snd (ds_holds_eq _ _ _)). apply (fst (ds_holds_eq _ _ _)) in h.
    exact (h^ @ (ap (dim_subst r) (cap_read_map r' f))^ @ dim_subst_comp r _ _).
  Qed.

  (** [f ⟨s/z⟩] lies in the face [z = s]. *)
  Lemma cap_read_holds {n : nat} (s : dim_term n) {m : cart_cube} (f : hom m (cube n))
    : ds_holds (cap_sieve n s) (cat_comp f (dim_inst n s)).
  Proof. exact (eq_face_holds s s f (snd (ds_holds_eq s s f) idpath)). Qed.

  (** * 2. Tubes, caps and their restriction *)

  Context {Γ : Psh} (A : CodePsh U El (elements Γ)).

  Local Notation Agree := (PAgree (A := A)).

  (** A tube over the line [x], on [φ] pulled back to [[n + 1]]. *)
  Definition Tube {n : nat} (x : GenEl (cube (S n))) (φ : DSieve (cube n)) : Type
    := PFam A x (ds_pull φ (cube_wk n)).

  (** A cap over the line [x], on the face [z = r]. *)
  Definition Cap {n : nat} (x : GenEl (cube (S n))) (r : dim_term n) : Type
    := PFam A x (cap_sieve n r).

  Definition tube_restrict {k n : nat} (h : hom (cube k) (cube n)) {x : GenEl (cube (S n))}
    {φ : DSieve (cube n)} (t : Tube x φ) : Tube (genel_restrict (cube_lift h) x) (ds_pull φ h).
  Proof.
    refine (pfam_mono (A := A) _
              (pfam_restrict (A := A) (cube_lift h) (t : PFam A x (ds_pull φ (cube_wk n))))).
    intros m f p. change (ds_mem φ (cat_comp (cat_comp f (cube_wk k)) h) = true) in p.
    change (ds_mem φ (cat_comp (cat_comp f (cube_lift h)) (cube_wk n)) = true).
    refine (transport (fun z => ds_mem φ z = true) _ p).
    exact ((assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk h)^ @ assoc _ _ _).
  Defined. (* data: the restricted tube is computed with *)

  Definition cap_restrict {k n : nat} (h : hom (cube k) (cube n)) {x : GenEl (cube (S n))}
    {r : dim_term n} (b : Cap x r) : Cap (genel_restrict (cube_lift h) x) (dim_subst r h).
  Proof.
    refine (pfam_mono (A := A) _
              (pfam_restrict (A := A) (cube_lift h) (b : PFam A x (cap_sieve n r)))).
    intros m f p. exact (transport (fun S => ds_holds S f) (cap_sieve_pull h r)^ p).
  Defined. (* data: the restricted cap is computed with *)

  Example cap_restrict_value {k n : nat} (h : hom (cube k) (cube n)) {x : GenEl (cube (S n))}
    {r : dim_term n} (b : Cap x r) (m : cart_cube) (f : hom m (cube (S k)))
    (p : ds_holds (cap_sieve k (dim_subst r h)) f)
    : (cap_restrict h b).1 m f p
      = b.1 m (cat_comp f (cube_lift h)) (transport (fun S => ds_holds S f) (cap_sieve_pull h r)^ p)
    := idpath.

  Lemma pagree_tube_cap {k n : nat} (h : hom (cube k) (cube n)) {x : GenEl (cube (S n))}
    {φ : DSieve (cube n)} {r : dim_term n} {t : Tube x φ} {b : Cap x r} (a : Agree t b)
    : Agree (tube_restrict h t) (cap_restrict h b).
  Proof. exact (pagree_mono _ _ (pagree_restrict (cube_lift h) a)). Qed.

  (** * 3. Kan structures *)

  Record KanStr := {
    kan_comp : forall (n : nat) (x : GenEl (cube (S n))), IsNaturalEl x ->
      forall (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube x φ) (b : Cap x r),
      Agree t b -> Cap x r' ;
    kan_comp_tube : forall n x xn r r' φ (t : Tube x φ) (b : Cap x r) (a : Agree t b),
      Agree t (kan_comp n x xn r r' φ t b a) ;
    kan_comp_cap : forall n x xn r r' φ (t : Tube x φ) (b : Cap x r) (a : Agree t b),
      Agree b (kan_comp n x xn r r' φ t b a) ;
    kan_comp_uniform : forall (j n : nat) (h : hom (cube j) (cube n)) x xn r r' φ
      (t : Tube x φ) (b : Cap x r) (a : Agree t b),
      kan_comp j (genel_restrict (cube_lift h) x) (isnaturalel_restrict _ xn)
        (dim_subst r h) (dim_subst r' h) (ds_pull φ h) (tube_restrict h t) (cap_restrict h b)
        (pagree_tube_cap h a)
      = cap_restrict h (kan_comp n x xn r r' φ t b a) }.

  Definition issig_kanstr : _ <~> KanStr := ltac:(issig).

  Global Instance ishset_kanstr : IsHSet KanStr.
  Proof. exact (istrunc_equiv_istrunc _ issig_kanstr). Qed.

  Lemma path_kanstr (K K' : KanStr)
    (p : forall n x xn r r' φ t b a m f h,
         (kan_comp K n x xn r r' φ t b a).1 m f h = (kan_comp K' n x xn r r' φ t b a).1 m f h)
    : K = K'.
  Proof.
    apply (equiv_ap' issig_kanstr^-1 _ _)^-1. apply path_sigma_hprop.
    repeat (apply path_forall; intro). apply path_pfam. apply p.
  Qed.

End KanStructure.

Arguments Tube {_ U El Γ} A {n} x φ.
Arguments Cap {_ U El Γ} A {n} x r.
Arguments tube_restrict {_ U El Γ A k n} h {x φ} t.
Arguments cap_restrict {_ U El Γ A k n} h {x r} b.
Arguments pagree_tube_cap {_ U El Γ A k n} h {x φ r t b} a _ _ _ _.
Arguments KanStr {_ U El Γ} A.
Arguments Build_KanStr {_ U El Γ A} _ _ _ _.
Arguments kan_comp {_ U El Γ A} _ {n} x xn r r' φ t b a.
Arguments kan_comp_tube {_ U El Γ A} _ {n} x xn r r' φ t b a _ _ _ _.
Arguments kan_comp_cap {_ U El Γ A} _ {n} x xn r r' φ t b a _ _ _ _.
Arguments kan_comp_uniform {_ U El Γ A} _ {j n} h x xn r r' φ t b a.
Arguments path_kanstr {_ U El Γ A} K K' p.
