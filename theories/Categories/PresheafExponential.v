(** Presheaves are cartesian closed. The exponential [B^A] of two
    presheaves on [C] is, at an object [c], the set of natural families
    [phi]: for each [f : d -> c] a map [A d -> B d], natural in [d]
    ([exp_presheaf_set]). This is the natural transformations from
    [y c × A] to [B], [y c] the presheaf represented by [c], written out
    pointwise. A morphism [h : c' -> c] acts by precomposition with [h]
    ([exp_presheaf_fmor]). Evaluation applies a family at the identity
    ([eval_presheaf]), and the transpose of [f : K × A -> B] sends [k]
    to the family [g, a ↦ f (K g k, a)] ([lam_presheaf]). With the
    terminal presheaf and the pointwise products of [Presheaf], the
    presheaves form a cartesian closed precategory
    ([cartesian_closed_presheaf]).

    Original, following Leinster, *Basic Category Theory*,
    arXiv:1612.09375v2, Theorem 6.3.20, printed p. 166, for the
    statement and the exponential [Z^Y(A) = Â(H_A × Y, Z)]; the proof
    here checks the universal property directly rather than through
    colimits of representables.

    Contents:
    1. The exponential presheaf
    2. Evaluation
    3. Currying
    4. Cartesian closure

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation,
    FunctorCategory, Terminal, BinProduct, Exponential, CartesianClosed,
    Presheaf; Hierarchy Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation FunctorCategory
  Terminal BinProduct Exponential CartesianClosed Presheaf.

Section PresheafExponential.

  Context `{Funext} {C : PreCategory}.

  Local Notation Psh := (Functor (opposite C) hset_precategory).

  (** * 1. The exponential presheaf *)

  (** A family [phi] at [c] is natural when it commutes with the
      actions of [A] and [B] along every [g : e -> d]. *)
  Definition IsNaturalFamily (A B : Psh) (c : C) (phi : forall d : C, hom d c -> A d -> B d)
    : Type
    := forall (d e : C) (g : hom e d) (f : hom d c) (a : A d),
       @fmor _ _ B d e g (phi d f a) = phi e (cat_comp g f) (@fmor _ _ A d e g a).

  Definition exp_presheaf_set (A B : Psh) (c : C) : HSet
    := Build_HSet {phi : forall d : C, hom d c -> A d -> B d & IsNaturalFamily A B c phi}.

  (** Into a constant presheaf, a family that ignores [f] and acts by
      a fixed map is natural. *)
  Example exp_presheaf_set_constant (X Y : HSet) (c : C) (u : X -> Y)
    : exp_presheaf_set (constant_presheaf C X) (constant_presheaf C Y) c
    := (fun d f => u; fun d e g f a => idpath).

  Definition exp_presheaf_fmor (A B : Psh) {c c' : C} (h : hom c' c)
    (phi : exp_presheaf_set A B c) : exp_presheaf_set A B c'
    := (fun d f a => phi.1 d (cat_comp f h) a;
        fun d e g f a => phi.2 d e g (cat_comp f h) a
                         @ ap (fun k => phi.1 e k (@fmor _ _ A d e g a)) (assoc g f h)).

  Example exp_presheaf_fmor_family (A B : Psh) {c c' : C} (h : hom c' c)
    (phi : exp_presheaf_set A B c) (d : C) (f : hom d c') (a : A d)
    : (exp_presheaf_fmor A B h phi).1 d f a = phi.1 d (cat_comp f h) a := idpath.

  (** Two natural families are equal when their components are. *)
  Lemma path_exp_presheaf {A B : Psh} {c : C} (phi psi : exp_presheaf_set A B c)
    (p : forall (d : C) (f : hom d c) (a : A d), phi.1 d f a = psi.1 d f a)
    : phi = psi.
  Proof.
    apply path_sigma_hprop. apply path_forall. intro d. apply path_forall. intro f.
    apply path_forall. intro a. exact (p d f a).
  Qed.

  Definition exp_presheaf (A B : Psh) : Psh.
  Proof.
    snapply (Build_Functor (opposite C) hset_precategory (exp_presheaf_set A B)
               (fun c c' h => exp_presheaf_fmor A B h)).
    - intro c. apply path_forall. intro phi. apply path_exp_presheaf. intros d f a.
      exact (ap (fun k => phi.1 d k a) (id_right f)).
    - intros c c' c'' h h'. apply path_forall. intro phi. apply path_exp_presheaf.
      intros d f a. exact (ap (fun k => phi.1 d k a) (assoc f h' h)).
  Defined. (* data: its value is computed with *)

  Example exp_presheaf_ob (A B : Psh) (c : C) : exp_presheaf A B c = exp_presheaf_set A B c
    := idpath.

  (** * 2. Evaluation *)

  Definition eval_presheaf (A B : Psh) : NatTrans (prod_presheaf C (exp_presheaf A B) A) B.
  Proof.
    srapply (Build_NatTrans _ _ (prod_presheaf C (exp_presheaf A B) A) B
               (fun (c : C) p => (fst p).1 c (cat_id c) (snd p))).
    intros c c' h. apply path_forall. intros [phi a]. cbn.
    refine (ap (fun k => phi.1 c' k _)
              (@id_left C _ _ _ _ c' c h @ (@id_right C _ _ _ _ c' c h)^) @ _).
    exact (phi.2 c c' h (cat_id c) a)^.
  Defined. (* data: its value is computed with *)

  Example eval_presheaf_component (A B : Psh) (c : C) (phi : exp_presheaf_set A B c) (a : A c)
    : eval_presheaf A B c (phi, a) = phi.1 c (cat_id c) a := idpath.

  (** * 3. Currying *)

  Section Currying.

    Context {A B K : Psh} (s : NatTrans (prod_presheaf C K A) B).

    Definition lam_presheaf_family (c : C) (k : K c) : exp_presheaf_set A B c.
    Proof.
      refine (fun d f a => s d (@fmor _ _ K c d f k, a); _).
      intros d e g f a.
      refine ((ap10 (nt_natural s (a := d) (b := e) g) (@fmor _ _ K c d f k, a))^ @ _).
      exact (ap (fun x => s e (x, @fmor _ _ A d e g a))
                (ap10 (fmor_comp K (a := c) (b := d) (c := e) f g) k)^).
    Defined. (* data: its value is computed with *)

    Example lam_presheaf_family_apply (c : C) (k : K c) (d : C) (f : hom d c) (a : A d)
      : (lam_presheaf_family c k).1 d f a = s d (@fmor _ _ K c d f k, a) := idpath.

    Definition lam_presheaf : NatTrans K (exp_presheaf A B).
    Proof.
      snapply (Build_NatTrans _ _ K (exp_presheaf A B) lam_presheaf_family).
      intros c c' h. apply path_forall. intro k. apply path_exp_presheaf. intros d f a.
      exact (ap (fun x => s d (x, a)) (ap10 (fmor_comp K (a := c) (b := c') (c := d) h f) k)^).
    Defined. (* data: its value is computed with *)

    Example lam_presheaf_component (c : C) (k : K c)
      : lam_presheaf c k = lam_presheaf_family c k := idpath.

  End Currying.

  (** * 4. Cartesian closure *)

  Definition presheaf_binproducts : BinProducts (presheaf_precategory C)
    := binproduct_presheaf C.

  Example presheaf_binproducts_ob (K A : Psh)
    : prod_ob presheaf_binproducts K A = prod_presheaf C K A := idpath.

  (** The product of [h] with an identity acts pointwise. *)
  Lemma bp_map_presheaf {K E A : presheaf_precategory C} (h : hom K E) (c : C) (k : K c)
    (a : A c)
    : nt_component (bp_map presheaf_binproducts h (cat_id A)) c (k, a) = (h c k, a).
  Proof.
    apply path_prod.
    - exact (ap10 (ap (fun n : NatTrans (C := opposite C) _ _ => nt_component n c)
                      (bp_map_pr1 presheaf_binproducts h (cat_id A))) (k, a)).
    - exact (ap10 (ap (fun n : NatTrans (C := opposite C) _ _ => nt_component n c)
                      (bp_map_pr2 presheaf_binproducts h (cat_id A))) (k, a)).
  Qed.

  Lemma isexponential_presheaf (A B : Psh)
    : IsExponential presheaf_binproducts (a := A) (b := B) (e := exp_presheaf A B)
        (eval_presheaf A B).
  Proof.
    intros K s.
    snrefine (Build_Contr _ (lam_presheaf s; _) _).
    - apply path_nattrans. intro c. apply path_forall. intros [k a]. cbn.
      refine (ap (fun p => (fst p).1 c (cat_id c) (snd p))
                 (bp_map_presheaf (lam_presheaf s) c k a) @ _). cbn.
      exact (ap (fun x => s c (x, a)) (ap10 (fmor_id K c) k)).
    - intros [h p]. apply path_sigma_hprop. cbn.
      apply path_nattrans. intro c. apply path_forall. intro k.
      apply path_exp_presheaf. intros d f a. cbn.
      refine ((ap10 (ap (fun n : NatTrans (C := opposite C) _ _ => nt_component n d) p)
                    (@fmor _ _ K c d f k, a))^ @ _).
      refine (ap (fun p => (fst p).1 d (cat_id d) (snd p)) (bp_map_presheaf h d _ a) @ _). cbn.
      refine (ap (fun phi => phi.1 d (cat_id d) a)
                 (ap10 (nt_natural h (a := c) (b := d) f) k) @ _). cbn.
      exact (ap (fun g => (h c k).1 d g a) (@id_left C _ _ _ _ d c f)).
  Defined. (* data: the exponential, whose transpose exp_lam_presheaf reduces *)

  Definition exponential_presheaf (A B : presheaf_precategory C)
    : Exponential presheaf_binproducts A B
    := Build_Exponential presheaf_binproducts A B (exp_presheaf A B) (eval_presheaf A B)
         (isexponential_presheaf A B).

  Example exp_lam_presheaf (A B K : Psh) (s : NatTrans (prod_presheaf C K A) B) (c : C)
    (k : K c) (d : C) (f : hom d c) (a : A d)
    : (nt_component (exp_lam (exponential_presheaf A B) (c := K) s) c k).1 d f a
      = s d (@fmor _ _ K c d f k, a)
    := idpath.

  Definition cartesian_closed_presheaf : CartesianClosed (presheaf_precategory C)
    := Build_CartesianClosed (presheaf_precategory C) (terminal_presheaf C)
         (isterminal_presheaf C) presheaf_binproducts exponential_presheaf.

  Example cartesian_closed_presheaf_exp (A B : Psh)
    : exp_ob (ccc_exps _ cartesian_closed_presheaf A B) = exp_presheaf A B := idpath.

End PresheafExponential.
