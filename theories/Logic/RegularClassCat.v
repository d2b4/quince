(** Butz's syntactic category R(T) with its objects as he defines them:
    classes of formulas in context up to provable equivalence
    (Logic/RegularClasses.v). A morphism [{x̄ | p} → {ȳ | q}] is a class
    of formulas [γ(x̄, ȳ)] provably functional from [p] to [q], a
    proposition on classes; composition and identities are those of
    Logic/RegularClasses.v.

    The comparison functor from [rt_cat] of Logic/RegularSynCat.v,
    which keeps formulas as objects, sends [(n, p)] to its class; it is
    fully faithful and every object is merely in its image, so the two
    categories are weakly equivalent, as Butz's remark that the quotient
    of the objects "was not necessary" (p. 27) says.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 6, pp. 26-27.

    Contents:
    1. The precategory of classes
    2. The comparison functor
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Universes.HProp
  Universes.HSet Colimits.Quotient Spaces.Nat.Core.
From Quince.Categories Require Import Category Functor Iso FullyFaithful.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularFunctional
  RegularCompose RegularSynCat RegularClasses.

(** * 1. The precategory of classes *)

Section ClassCat.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** Butz's objects [{x̄ | p}]: a context and a class of formulas in it. *)
  Definition rtc_ob : Type := { n : nat & rcls T (Sg := Sg) n }.

  (** A morphism [{x̄ | p} → {ȳ | q}]: a functional class [{γ}]. *)
  Definition rtc_hom (a b : rtc_ob) : Type := { c : rcls T (b.1 + a.1) & rfun_cls T a.2 b.2 c }.

  Definition rtc_id (a : rtc_ob) : rtc_hom a a := (rcls_id T a.2; rfun_cls_id T a.2).

  Definition rtc_comp {a b c : rtc_ob} (f : rtc_hom a b) (g : rtc_hom b c) : rtc_hom a c
    := (rcls_comp T f.1 g.1; rfun_cls_comp T a.2 b.2 c.2 f.1 g.1 f.2 g.2).

  #[local] Instance rtc_hom_inst : Hom rtc_ob := rtc_hom.
  #[local] Instance rtc_id_inst : CatId rtc_ob := rtc_id.
  #[local] Instance rtc_comp_inst : CatComp rtc_ob := fun a b c f g => rtc_comp f g.

  #[local] Instance rtc_isprecategory : IsPreCategory rtc_ob.
  Proof.
    snapply Build_IsPreCategory.
    - intros a b. unfold hom, rtc_hom_inst, rtc_hom. exact _.
    - intros a b f. refine (path_sigma_hprop _ _ _). exact (rcls_comp_id_l T a.2 b.2 f.1 f.2).
    - intros a b f. refine (path_sigma_hprop _ _ _). exact (rcls_comp_id_r T a.2 b.2 f.1 f.2).
    - intros a b c d f g h. refine (path_sigma_hprop _ _ _). exact (rcls_comp_assoc T f.1 g.1 h.1).
  Qed.

  (** Butz's R(T), with classes of formulas as objects. *)
  Definition rtc_cat : PreCategory := Build_PreCategory rtc_ob _ _ _ _.

End ClassCat.

(** * 2. The comparison functor *)

Section Comparison.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Definition rt_cls (a : rt_ob (Sg := Sg)) : rtc_ob T := (a.1; rcls_of T a.2).

  Definition rt_cls_mor {a b : rt_ob (Sg := Sg)} : rt_hom T a b -> rtc_hom T (rt_cls a) (rt_cls b).
  Proof.
    srefine (Quotient_rec _ _ (fun f => (rcls_of T f.1; tr f.2)) _).
    intros f g e. refine (path_sigma_hprop _ _ _). exact (rcls_path T (fst e) (snd e)).
  Defined. (* computes: [rt_cls_functor_mor] *)

  Definition rt_cls_functor : Functor (rt_cat T) (rtc_cat T).
  Proof.
    snapply (Build_Functor (rt_cat T) (rtc_cat T) rt_cls (fun a b => rt_cls_mor)).
    - intro a. refine (path_sigma_hprop _ _ _). reflexivity.
    - intros a b c. srapply Quotient_ind_hprop; intro f. srapply Quotient_ind_hprop; intro g.
      refine (path_sigma_hprop _ _ _). reflexivity.
  Defined. (* computes: [rt_cls_functor_ob] *)

  Lemma isinj_rt_cls_mor {a b : rt_ob (Sg := Sg)} (f g : rt_hom T a b)
    : rt_cls_mor f = rt_cls_mor g -> f = g.
  Proof.
    revert f g. srapply Quotient_ind_hprop; intro f. srapply Quotient_ind_hprop; intro g.
    intro e. pose proof (rpeq_of_path T (ap pr1 e)) as d. strip_truncations.
    exact (qglue d).
  Qed.

  Lemma issurj_rt_cls_mor {a b : rt_ob (Sg := Sg)} (h : rtc_hom T (rt_cls a) (rt_cls b))
    : merely (hfiber rt_cls_mor h).
  Proof.
    destruct h as [c f]. revert c f. srapply Quotient_ind_hprop. intros γ f.
    cbn in f. strip_truncations.
    refine (tr (class_of _ (γ; f); _)). refine (path_sigma_hprop _ _ _). reflexivity.
  Qed.

  Theorem fully_faithful_rt_cls : fully_faithful rt_cls_functor.
  Proof.
    intros a b. apply isequiv_surj_emb.
    - intro h. exact (contr_inhabited_hprop _ (issurj_rt_cls_mor h)).
    - apply isembedding_isinj_hset. exact isinj_rt_cls_mor.
  Qed.

  (** Every object of R(T) is merely the class of a formula in context. *)
  Lemma rt_cls_surj (b : rtc_ob T) : merely { a : rt_ob & rt_cls a = b }.
  Proof.
    destruct b as [n P]. revert P. srapply Quotient_ind_hprop. intro p.
    exact (tr ((n; p); idpath)).
  Qed.

  Theorem essentially_surjective_rt_cls : essentially_surjective rt_cls_functor.
  Proof.
    intro b. pose proof (rt_cls_surj b) as s. strip_truncations.
    destruct s as [a e]. destruct e. exact (tr (a; iso_id _)).
  Qed.

End Comparison.

(** * 3. Examples *)

(** The object [{· | ⊤}] and the identity on it. *)
Example rtc_top_id `{Univalence} {Sg : FolSig} (T : RegTheory Sg)
  : (rtc_id T (0%nat; rcls_of T rtop)).1 = rcls_of T (rid_form (rtop (Sg := Sg) (n := 0)))
  := idpath.

Example rtc_comp_class `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {a b c : rtc_ob T}
  (f : rtc_hom T a b) (g : rtc_hom T b c)
  : (@cat_comp (rtc_cat T) _ _ a b c f g).1 = rcls_comp T f.1 g.1 := idpath.

(** The comparison functor on objects and on a representative. *)
Example rt_cls_functor_ob `{Univalence} {Sg : FolSig} (T : RegTheory Sg) (n : nat) (p : rform Sg n)
  : rt_cls_functor T (n; p) = (n; rcls_of T p) := idpath.

Example rt_cls_functor_mor `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {a b : rt_ob}
  (f : rfun T a b)
  : (@fmor _ _ (rt_cls_functor T) a b (class_of _ f)).1 = rcls_of T f.1
  := idpath.
