(** Set-valued functors have pointwise left Kan extensions. For
    [P : C₁ -> C₂] and [F : C₁ -> Set], the set quotient of [LanSets]
    at [x], with the injection [ι g u = [(c, g, u)]], is a pointwise
    left Kan extension: a cocone [θ] factors through it by
    [[(c, g, u)] ↦ θ_c g u], well defined by the naturality of [θ],
    and uniquely by induction on the quotient.

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 3.1
    (page 12), the coend formula for [Lan_J F X], over the quotient of
    [LanSets].

    Contents:
    1. Set-valued functors

    Layer: Categories.
    Dependencies: Category, Functor, LanSets, PointwiseLan; HoTT
    Basics, Types, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Categories Require Import Category Functor LanSets PointwiseLan.

(** * 1. Set-valued functors *)

Section Sets.

  Context `{Funext} {C1 C2 : PreCategory} (P : Functor C1 C2) (F : Functor C1 hset_precategory).

  Definition lan_sets_ext {x : C2} {d : HSet} (θ : LanCocone P F x d) : lan_ob P F x -> d.
  Proof.
    srapply (Quotient_rec (lan_rel P F x) d (fun t => lcc_map θ t.1 (fst t.2) (snd t.2))).
    intros [c [f u]] [c' [f' u']] [g [e1 e2]]. cbn in e1, e2 |- *.
    refine (ap (fun w => lcc_map θ c w u) e1 @ ap10 (lcc_natural P F x d θ c c' g f') u @ _).
    exact (ap (lcc_map θ c' f') e2).
  Defined. (* data: the factorisation computes on classes *)

  Definition lan_sets_pointwise : PointwiseLan P F.
  Proof.
    snapply (Build_PointwiseLan P F (lan_ob P F) (fun a x g u => lan_class P F a g u)
               _ (@lan_sets_ext)).
    - intros a a' h x g. apply path_forall. intro u.
      exact (qglue (R := lan_rel P F x) (a := (a; (cat_comp (fmor P h) g, u)))
               (b := (a'; (g, fmor F h u))) (h; (idpath, idpath))).
    - intros x d θ a g. reflexivity.
    - intros x d θ k e. apply path_forall.
      srapply (Quotient_ind_hprop (lan_rel P F x)). intros [c [f u]].
      exact (ap10 (e c f) u).
  Defined. (* data: the Example below computes with it *)

  Example lan_sets_pointwise_ob (x : C2)
    : plan_ob lan_sets_pointwise x = lan_sets_functor P F x := idpath.

End Sets.
