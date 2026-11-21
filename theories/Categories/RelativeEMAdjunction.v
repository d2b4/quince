(** The Eilenberg–Moore relative adjunction of a relative monad. For a
    relative monad [T] on [J : C -> D], the free algebras form a functor
    [L : C -> EM(T)], sending [f] to [T f], and forgetting the action is
    a functor [R : EM(T) -> D]. They are relative adjoints: a map of
    algebras [h] from the free algebra on [c] to [(X, χ)] corresponds to
    [η_c · h : J c -> X], with inverse [f ↦ χ f]. The relative monad of
    this relative adjunction is [T]: the Eilenberg–Moore relative
    adjunction splits [T].

    Original, following Altenkirch, Chapman and Uustalu, "Monads need
    not be endofunctors", LMCS 11 (2015), arXiv 1412.7148v2, section 2.3
    (page 8): [L X] is [T X] with the Kleisli extension as its action,
    [L f = T f], [R] forgets, [φ f = υ f] and [φ⁻¹ h = h ∘ η_X]; "This
    is also a splitting." The equivalence here is the paper's [φ⁻¹],
    as in [RelAdjunction].

    Contents:
    1. The free and forgetful functors
    2. The Eilenberg–Moore relative adjunction
    3. It splits the relative monad

    Layer: Categories.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor RelativeMonad RelativeAdjunction RelativeEM.

Section EMAdj.

  Context `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J).

  Local Notation EM := (relem_precategory T).

  (** * 1. The free and forgetful functors *)

  Definition free_relem_functor : Functor C EM.
  Proof.
    snapply (Build_Functor C EM (free_relemalg T)
               (fun a b f => (r_lift T f; fun d g => r_lift_r_bind T f g))).
    - intro a. apply path_relemmor. exact (fmor_id (relmonad_functor T) a).
    - intros a b c f g. apply path_relemmor. exact (fmor_comp (relmonad_functor T) f g).
  Defined. (* data: its value is computed with *)

  Example free_relem_functor_fmor {a b : C} (f : hom a b)
    : (fmor free_relem_functor f).1 = r_lift T f
    := idpath.

  Definition forget_relem_functor : Functor EM D
    := Build_Functor EM D (fun X => remalg_carrier X) (fun X Y h => h.1)
         (fun _ => idpath) (fun _ _ _ _ _ => idpath).

  Example forget_relem_functor_free (c : C) : forget_relem_functor (free_relem_functor c) = T c
    := idpath.

  (** * 2. The Eilenberg–Moore relative adjunction *)

  Definition em_reladj_equiv (c : C) (X : EM)
    : hom (free_relem_functor c) X <~> hom (J c) (remalg_carrier X).
  Proof.
    snapply equiv_adjointify.
    - exact (fun h => cat_comp (r_eta T c) h.1).
    - exact (fun f => (remalg_act X f; fun d k => (remalg_bind X k f)^)).
    - intro f. exact (remalg_unit X f).
    - intro h. apply path_relemmor. cbn.
      refine ((h.2 c (r_eta T c))^ @ _). cbn.
      exact (ap (fun w => cat_comp w h.1) (r_bind_eta T c) @ id_left _).
  Defined. (* data: the relative monad's unit is computed with it *)

  Definition em_reladj : RelAdjunction J free_relem_functor forget_relem_functor.
  Proof.
    snapply Build_RelAdjunction.
    - exact em_reladj_equiv.
    - intros c' c e f g. cbn.
      refine (assoc _ _ _ @ _ @ assoc' _ _ _). apply (ap (fun w => cat_comp w g.1)).
      exact (r_eta_bind T _).
    - intros c e e' g h. exact (assoc _ _ _).
  Defined. (* data: its relative monad is computed with *)

  Example em_reladj_inverse (c : C) (X : EM) (f : hom (J c) (remalg_carrier X))
    : ((radj_equiv em_reladj c X)^-1 f).1 = remalg_act X f
    := idpath.

End EMAdj.

(** * 3. It splits the relative monad *)

Theorem em_reladj_splits `{Funext} {C D : PreCategory} {J : Functor C D} (T : RelMonad J)
  : RelSplits (em_reladj T) T.
Proof.
  destruct T as [ob e b l1 l2 l3]. unfold RelSplits.
  apply path_relmonad.
  - intro c. exact (id_right _).
  - intros c d k. reflexivity.
Qed.
