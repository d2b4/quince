(** Cofibrations of cubical sets: the operations on decidable sieves
    that Kan composition needs. Equality of two dimension terms is a
    decidable sieve, since the terms have decidable equality, and so is
    quantification over the last name: [∀ x. φ] holds at [f] when [φ]
    holds at [f] extended by the fresh name [x], and so exactly when [φ]
    holds at every extension of every restriction of [f] by a term. Both
    commute with pullback, with the lift of [h] by a fresh name under
    [∀].

    Original. Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), Proposition 2, page 462: [Ω_dec] is closed under [=_I], [∨],
    [∧] and [∀x : I] when the hom-sets into [I] have decidable equality;
    Orton and Pitts, "Axioms for modelling cubical type theory in a
    topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 8.3,
    page 28.

    Contents:
    1. Equality of terms
    2. Quantification over the last name

    Layer: TypeTheory.
    Dependencies: CubeSieve, CartesianCube; Categories Category,
    RelativeKleisli; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve.

(** * 1. Equality of terms *)

Section Cofibrations.

  Context `{Funext}.

  (** A term in [n] names, substituted along [f : d -> [n]]. *)
  Definition dim_subst {d : cart_cube} {n : nat} (r : dim_term n) (f : hom d (cube n))
    : dim_term (rkl_ob d)
    := dim_bind f r.

  Example dim_subst_name {d : cart_cube} {n : nat} (i : Fin n) (f : hom d (cube n))
    : dim_subst (inl i) f = f i
    := idpath.

  Lemma dim_subst_comp {d e : cart_cube} {n : nat} (r : dim_term n) (g : hom e d)
    (f : hom d (cube n))
    : dim_subst r (cat_comp g f) = dim_subst (dim_subst r f) g.
  Proof. destruct r; reflexivity. Qed.

  (** The decision of equality of two terms, as a Boolean. *)
  Definition dim_eqb {k : nat} (s s' : Fin k + Bool) : Bool
    := if dec (s = s') then true else false.

  Example dim_eqb_ends : dim_eqb (inr false : Fin 0 + Bool) (inr true) = false := idpath.

  Lemma dim_eqb_iff {k : nat} (s s' : Fin k + Bool) : dim_eqb s s' = true <-> s = s'.
  Proof.
    unfold dim_eqb. destruct (dec (s = s')) as [q|nq].
    - exact (fun _ => q, fun _ => idpath).
    - split.
      + intro p. destruct (false_ne_true p).
      + intro q. destruct (nq q).
  Qed.

  (** [r = r'], the morphisms along which [r] and [r'] agree. *)
  Definition ds_eq {n : nat} (r r' : dim_term n) : DSieve (cube n).
  Proof.
    refine (Build_DSieve (cube n) (fun d f => dim_eqb (dim_subst r f) (dim_subst r' f)) _).
    intros d e g f p. apply dim_eqb_iff. apply dim_eqb_iff in p.
    rewrite !dim_subst_comp, p. reflexivity.
  Defined. (* data: the members, which [ds_eq_diag] computes *)

  Lemma ds_holds_eq {n : nat} (r r' : dim_term n) {d : cart_cube} (f : hom d (cube n))
    : ds_holds (ds_eq r r') f <-> dim_subst r f = dim_subst r' f.
  Proof. apply dim_eqb_iff. Qed.

  Lemma ds_pull_eq {k n : nat} (r r' : dim_term n) (h : hom (cube k) (cube n))
    : ds_pull (ds_eq r r') h = ds_eq (dim_subst r h) (dim_subst r' h).
  Proof.
    apply path_dsieve. intros d f.
    change (dim_eqb (dim_subst r (cat_comp f h)) (dim_subst r' (cat_comp f h))
            = dim_eqb (dim_subst (dim_subst r h) f) (dim_subst (dim_subst r' h) f)).
    rewrite !dim_subst_comp. reflexivity.
  Qed.

  (** The two names of the square agree on the diagonal, and not at the
      identity. *)
  Example ds_eq_diag
    : ds_mem (ds_eq (inl (inl (inr tt)) : dim_term 2) (inl (inr tt))) (cube_diag 0) = true
      /\ ds_mem (ds_eq (inl (inl (inr tt)) : dim_term 2) (inl (inr tt))) (cat_id (cube 2))
         = false
    := (idpath, idpath).

  (** On the line, [x = 0 ∨ x = 1] holds on the face [x := 1], and
      [x = 0 ∧ x = 1] does not. *)
  Example ds_or_ends
    : ds_mem (ds_or (ds_eq (inl (inr tt) : dim_term 1) (inr false))
                (ds_eq (inl (inr tt) : dim_term 1) (inr true)))
        (cube_face 0 (inr tt) true) = true
      /\ ds_mem (ds_and (ds_eq (inl (inr tt) : dim_term 1) (inr false))
                   (ds_eq (inl (inr tt) : dim_term 1) (inr true)))
           (cube_face 0 (inr tt) true) = false
    := (idpath, idpath).

  (** * 2. Quantification over the last name *)

  (** Weakening, [[n + 1] -> [n]], forgets the last name. *)
  Definition cube_wk (n : nat) : hom (cube (S n)) (cube n) := fun i : Fin n => inl (inl i).

  Lemma cube_wk_degen (n : nat) : cube_wk n = cube_degen n (inr tt).
  Proof. apply path_forall. intro i. destruct n; [destruct i | reflexivity]. Qed.

  (** [h] extended by a fresh last name. *)
  Definition cube_lift {k n : nat} (h : hom (cube k) (cube n)) : hom (cube (S k)) (cube (S n))
    := fun x : Fin (S n) => match x with
         | inl i => dim_subst (h i) (cube_wk k)
         | inr _ => inl (inr tt)
         end.

  (** The last name instantiated by the term [r]. *)
  Definition dim_inst (n : nat) (r : dim_term n) : hom (cube n) (cube (S n))
    := fun x : Fin (S n) => match x with inl i => inl i | inr _ => r end.

  Example cube_lift_face (e : Bool)
    : (cube_lift (cube_face 0 (inr tt) e) : Fin 2 -> Fin 1 + Bool) (inl (inr tt)) = inr e
      /\ (cube_lift (cube_face 0 (inr tt) e) : Fin 2 -> Fin 1 + Bool) (inr tt) = inl (inr tt)
      /\ (dim_inst 0 (inr e) : Fin 1 -> Fin 0 + Bool) (inr tt) = inr e
    := (idpath, (idpath, idpath)).

  Lemma cube_lift_comp {j k n : nat} (g : hom (cube j) (cube k)) (f : hom (cube k) (cube n))
    : cube_lift (cat_comp g f) = cat_comp (cube_lift g) (cube_lift f).
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity].
    change (dim_subst (dim_subst (f i) g) (cube_wk j)
            = dim_subst (dim_subst (f i) (cube_wk k)) (cube_lift g)).
    destruct (f i) as [l|b]; reflexivity.
  Qed.

  Lemma dim_inst_wk (n : nat) (r : dim_term n)
    : cat_comp (dim_inst n r) (cube_wk n) = cat_id (cube n).
  Proof. apply path_forall. intro i. reflexivity. Qed.

  (** Instantiating the fresh name of a weakened lift by itself gives
      back the lift. *)
  Lemma dim_inst_lift_wk {k n : nat} (f : hom (cube k) (cube n))
    : cat_comp (dim_inst (S k) (inl (inr tt))) (cube_lift (cat_comp (cube_wk k) f)) = cube_lift f.
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity].
    destruct (f i) as [l|b]; reflexivity.
  Qed.

  (** [∀ x. φ] holds at [f] when [φ] holds at [f] extended by the fresh
      name [x]. *)
  Definition ds_forall {n : nat} (φ : DSieve (cube (S n))) : DSieve (cube n).
  Proof.
    refine (Build_DSieve (cube n) (fun d f => ds_mem φ (cube_lift (k := rkl_ob d) f)) _).
    intros d e g f p.
    change (ds_mem φ (cube_lift (cat_comp g f)) = true).
    rewrite cube_lift_comp. exact (ds_closed φ (cube_lift g) (cube_lift f) p).
  Defined. (* data: the members, which [ds_forall_line] computes *)

  Lemma ds_pull_forall {k n : nat} (φ : DSieve (cube (S n))) (h : hom (cube k) (cube n))
    : ds_pull (ds_forall φ) h = ds_forall (ds_pull φ (cube_lift h)).
  Proof. apply path_dsieve. intros d f. exact (ap (ds_mem φ) (cube_lift_comp f h)). Qed.

  (** [∀ x. φ] holds at [f] exactly when [φ] holds at every extension of
      every restriction of [f] by a term. *)
  Lemma ds_holds_forall {n : nat} (φ : DSieve (cube (S n))) {d : cart_cube} (f : hom d (cube n))
    : ds_holds (ds_forall φ) f
      <-> forall (e : cart_cube) (g : hom e d) (s : dim_term (rkl_ob e)),
          ds_holds φ (cat_comp (dim_inst _ s) (cube_lift (cat_comp g f))).
  Proof.
    split.
    - intros p e g s. unfold ds_holds. rewrite cube_lift_comp, assoc.
      exact (ds_closed φ _ _ p).
    - intro p. unfold ds_holds.
      pose proof (p _ (cube_wk (rkl_ob d)) (inl (inr tt))) as q. unfold ds_holds in q.
      rewrite dim_inst_lift_wk in q. exact q.
  Qed.

  (** On the square, [∀ y. x = y] fails at the identity of the line,
      and [∀ y. y = y] holds. *)
  Example ds_forall_line
    : ds_mem (ds_forall (ds_eq (inl (inl (inr tt)) : dim_term 2) (inl (inr tt))))
        (cat_id (cube 1)) = false
      /\ ds_mem (ds_forall (ds_eq (inl (inr tt) : dim_term 2) (inl (inr tt))))
           (cat_id (cube 1)) = true
    := (idpath, idpath).

End Cofibrations.
