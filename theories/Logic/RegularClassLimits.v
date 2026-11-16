(** The terminal object and binary products of Butz's R(T), with
    classes of formulas as objects (Logic/RegularClassCat.v), as
    functions on objects: [{· | ⊤}] is terminal, and [{(x̄, ȳ) | p ∧ q}]
    with its projections is a product of [{x̄ | p}] and [{ȳ | q}]. The
    product of two classes is one class, not a choice among isomorphic
    objects: Butz's remark that in R(T) "objects like the terminal
    object or the product of two given objects are actually unique, and
    not just unique up to isomorphism".

    The universal properties are those of Logic/RegularTerminal.v and
    Logic/RegularProduct.v, carried along the comparison functor, which
    is fully faithful, by Categories/FullyFaithfulLimits.v; every object
    of R(T) is merely the class of a formula, and the properties are
    propositions.

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), Lemma 6.1 (i) and (ii)
    and the remark after it, pp. 26-27.

    Contents:
    1. The terminal object
    2. Products of classes
    3. Examples

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinBlocks.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Categories Require Import Category Functor FullyFaithful Terminal BinProduct
  FullyFaithfulLimits.
From Quince.Logic Require Import Syntax RegularSyntax RegularCalculus RegularBlock RegularFunctional
  RegularSynCat RegularTerminal RegularProduct RegularClasses RegularClassCat.

(** * 1. The terminal object *)

Section Terminal.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  (** [{· | ⊤}]. *)
  Definition rtc_top : rtc_ob T (Sg := Sg) := (0%nat; rcls_of T rtop).

  (** Butz's Lemma 6.1 (i). *)
  Definition isterminal_rtc_top : @IsTerminal (rtc_cat T) rtc_top.
  Proof.
    intro b. pose proof (rt_cls_surj T b) as s. strip_truncations.
    destruct s as [a e]. destruct e.
    exact (ff_terminal_at (rt_cls_functor T) (fully_faithful_rt_cls T) (isterminal_rt_top T) a).
  Qed.

End Terminal.

(** * 2. Products of classes *)

Section Products.

  Context {Sg : FolSig} (T : RegTheory Sg) `{Univalence}.

  Definition rd_rprod_mono {m k : nat} {p p' : rform Sg m} {q q' : rform Sg k}
    (d : rderiv T p p') (e : rderiv T q q') : rderiv T (rprod_form p q) (rprod_form p' q')
    := rd_and_mono T (rd_subst _ _ _ d) (rd_subst _ _ _ e).

  Definition rd_rgraph_mono {n m : nat} {r r' : rform Sg n} (t : Fin m -> term Sg n)
    (d : rderiv T r r') : rderiv T (rgraph r t) (rgraph r' t)
    := rd_and_mono T (rd_subst _ _ _ d) (rd_refl _).

  (** A formula built from [p] and [q], monotone in each, on classes. *)
  Definition rcls_lift2 {m k n : nat} (F : rform Sg m -> rform Sg k -> rform Sg n)
    (mono : forall p p' q q', rderiv T p p' -> rderiv T q q' -> rderiv T (F p q) (F p' q'))
    : rcls T m -> rcls T k -> rcls T n.
  Proof.
    srefine (Quotient_rec _ _ (fun p => Quotient_rec _ _ (fun q => rcls_of T (F p q)) _) _).
    - intros q q' e. strip_truncations.
      exact (rcls_path T (mono _ _ _ _ (rd_refl p) (fst e)) (mono _ _ _ _ (rd_refl p) (snd e))).
    - intros p p' e. apply path_forall. srapply Quotient_ind_hprop. intro q. strip_truncations.
      exact (rcls_path T (mono _ _ _ _ (fst e) (rd_refl q)) (mono _ _ _ _ (snd e) (rd_refl q))).
  Defined. (* computes: [rcls_prod_class] *)

  (** [{(x̄, ȳ) | p ∧ q}]. *)
  Definition rcls_prod {m k : nat} : rcls T m -> rcls T k -> rcls T (k + m)
    := rcls_lift2 rprod_form (fun _ _ _ _ d e => rd_rprod_mono d e).

  Definition rtc_prod (a b : rtc_ob T (Sg := Sg)) : rtc_ob T := ((b.1 + a.1)%nat; rcls_prod a.2 b.2).

  (** The projections' graphs [p(x̄) ∧ q(ȳ) ∧ x̄ = x̄'] and [… ∧ ȳ = ȳ']. *)
  Definition rcls_pr1 {m k : nat} : rcls T m -> rcls T k -> rcls T (m + (k + m))
    := rcls_lift2 (fun p q => rgraph (rprod_form p q) (ovar k m))
         (fun _ _ _ _ d e => rd_rgraph_mono _ (rd_rprod_mono d e)).

  Definition rcls_pr2 {m k : nat} : rcls T m -> rcls T k -> rcls T (k + (k + m))
    := rcls_lift2 (fun p q => rgraph (rprod_form p q) (bvar k m))
         (fun _ _ _ _ d e => rd_rgraph_mono _ (rd_rprod_mono d e)).

  Definition rfun_cls_pr1 {m k : nat} (P : rcls T m) (Q : rcls T k)
    : rfun_cls T (rcls_prod P Q) P (rcls_pr1 P Q).
  Proof.
    revert P Q. srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q.
    exact (tr (rgraph_functional T (rd_and_fst T _ _))).
  Qed.

  Definition rfun_cls_pr2 {m k : nat} (P : rcls T m) (Q : rcls T k)
    : rfun_cls T (rcls_prod P Q) Q (rcls_pr2 P Q).
  Proof.
    revert P Q. srapply Quotient_ind_hprop; intro p; srapply Quotient_ind_hprop; intro q.
    exact (tr (rgraph_functional T (rd_and_snd T _ _))).
  Qed.

  Definition rtc_pr1 (a b : rtc_ob T) : rtc_hom T (rtc_prod a b) a
    := (rcls_pr1 a.2 b.2; rfun_cls_pr1 a.2 b.2).

  Definition rtc_pr2 (a b : rtc_ob T) : rtc_hom T (rtc_prod a b) b
    := (rcls_pr2 a.2 b.2; rfun_cls_pr2 a.2 b.2).

  (** On formulas, the projections are the comparison functor's images. *)
  Lemma rtc_pr1_cls (a b : rt_ob (Sg := Sg))
    : rtc_pr1 (rt_cls T a) (rt_cls T b) = fmor (rt_cls_functor T) (rt_pr1 T a b).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  Lemma rtc_pr2_cls (a b : rt_ob (Sg := Sg))
    : rtc_pr2 (rt_cls T a) (rt_cls T b) = fmor (rt_cls_functor T) (rt_pr2 T a b).
  Proof. refine (path_sigma_hprop _ _ _). reflexivity. Qed.

  (** Butz's Lemma 6.1 (ii). *)
  Definition isbinproduct_rtc_prod (a b : rtc_ob T)
    : @IsBinProduct (rtc_cat T) a b (rtc_prod a b) (rtc_pr1 a b) (rtc_pr2 a b).
  Proof.
    intros c f g.
    pose proof (rt_cls_surj T a) as sa. pose proof (rt_cls_surj T b) as sb.
    pose proof (rt_cls_surj T c) as sc. strip_truncations.
    destruct sa as [a' ea], sb as [b' eb], sc as [c' ec]. destruct ea, eb, ec.
    rewrite (rtc_pr1_cls a' b'), (rtc_pr2_cls a' b').
    exact (ff_isbinproduct_at (rt_cls_functor T) (fully_faithful_rt_cls T)
             (isbinproduct_rt_prod T a' b') c' f g).
  Qed.

  Definition rtc_binproduct (a b : rtc_ob T) : @BinProduct (rtc_cat T) a b
    := Build_BinProduct (rtc_cat T) a b (rtc_prod a b) (rtc_pr1 a b) (rtc_pr2 a b)
         (isbinproduct_rtc_prod a b).

End Products.

(** * 3. Examples *)

Example rtc_top_unfold {Sg : FolSig} (T : RegTheory Sg) `{Univalence}
  : rtc_top T = (0%nat; rcls_of T (rtop (Sg := Sg))) := idpath.

(** On formulas, the product of classes is the class of [p ∧ q]. *)
Example rcls_prod_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k : nat}
  (p : rform Sg m) (q : rform Sg k)
  : rcls_prod T (rcls_of T p) (rcls_of T q) = rcls_of T (rprod_form p q) := idpath.

Example rtc_prod_cls {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (a b : rt_ob (Sg := Sg))
  : rtc_prod T (rt_cls T a) (rt_cls T b) = rt_cls T (rt_prod a b) := idpath.

Example rcls_lift2_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k n : nat}
  (F : rform Sg m -> rform Sg k -> rform Sg n) mono (p : rform Sg m) (q : rform Sg k)
  : rcls_lift2 T F mono (rcls_of T p) (rcls_of T q) = rcls_of T (F p q) := idpath.

Example rcls_pr1_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k : nat}
  (p : rform Sg m) (q : rform Sg k)
  : rcls_pr1 T (rcls_of T p) (rcls_of T q) = rcls_of T (rgraph (rprod_form p q) (ovar k m))
  := idpath.

Example rcls_pr2_class {Sg : FolSig} (T : RegTheory Sg) `{Univalence} {m k : nat}
  (p : rform Sg m) (q : rform Sg k)
  : rcls_pr2 T (rcls_of T p) (rcls_of T q) = rcls_of T (rgraph (rprod_form p q) (bvar k m))
  := idpath.

Example rtc_pr1_unfold {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (a b : rtc_ob T)
  : (rtc_pr1 T a b).1 = rcls_pr1 T a.2 b.2 := idpath.

Example rtc_pr2_unfold {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (a b : rtc_ob T)
  : (rtc_pr2 T a b).1 = rcls_pr2 T a.2 b.2 := idpath.

Example rd_rprod_mono_unfold {Sg : FolSig} (T : RegTheory Sg) {m k : nat}
  {p p' : rform Sg m} {q q' : rform Sg k} (d : rderiv T p p') (e : rderiv T q q')
  : rd_rprod_mono T d e = rd_and_mono T (rd_subst _ _ _ d) (rd_subst _ _ _ e) := idpath.

Example rd_rgraph_mono_unfold {Sg : FolSig} (T : RegTheory Sg) {n m : nat} {r r' : rform Sg n}
  (t : Fin m -> term Sg n) (d : rderiv T r r')
  : rd_rgraph_mono T t d = rd_and_mono T (rd_subst _ _ _ d) (rd_refl _) := idpath.

Example rtc_binproduct_ob {Sg : FolSig} (T : RegTheory Sg) `{Univalence} (a b : rtc_ob T)
  : bp_ob (rtc_binproduct T a b) = rtc_prod T a b := idpath.
