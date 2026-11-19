(** The tangent space of a manifold at a point, as derivations. With a
    smooth atlas fixed (Differential/Atlas), a smooth function is a
    function with a proof, a proposition, so two smooth functions are
    equal when their values are ([path_smooth_function]). A derivation
    at [p] is a map [X] from smooth functions to [R], linear and with
    [X (f g) = f(p) X g + g(p) X f] ([IsDerivationAt]); the tangent
    space at [p] is the type of them ([tangent_space]), and two tangent
    vectors are equal when they agree on every smooth function
    ([path_tangent_space]). A derivation kills the constants, through
    [X 1 = X (1 · 1) = 2 X 1] ([derivation_const]). Sums and scalar
    multiples of derivations are derivations, so the tangent space is a
    left [R]-module ([isleftmodule_tangent_space]). Examples: the zero
    map is a derivation; the operations on tangent vectors, evaluated.

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, 1.7–1.8
    (p. 6): [TₓM] is the linear maps [C^∞(M) → R] with
    [Xₓ(f g) = Xₓ(f) g(x) + f(x) Xₓ(g)], and [D(1) = D(1 · 1) = 2 D(1)];
    with the shape of the AFP entry *Smooth Manifolds* (Immler and Zhan,
    2018), theory [Tangent_Space] ([is_derivation]). Michor reads [TₓM]
    on germs and identifies it with derivations of [C^∞(M)] through 1.5;
    here it is defined on [C^∞(M)] directly.

    Contents:
    1. Smooth functions as a set
    2. Derivations at a point
    3. The tangent space as a module

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import Atlas.

Local Open Scope hierarchy_scope.

Section Tangent.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  (** * 1. Smooth functions as a set *)

  Global Instance ishprop_issmoothfunction `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : M -> R) : IsHProp (IsSmoothFunction psi Vc f).
  Proof. unfold IsSmoothFunction. exact _. Qed.

  Lemma path_smooth_function `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : smooth_function psi Vc) (h : forall x, f.1 x = g.1 x)
    : f = g.
  Proof. apply path_sigma_hprop. exact (path_forall _ _ h). Qed.

  (** The constant smooth function. *)
  Definition smooth_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (c : R) : smooth_function psi Vc
    := (fun _ => c; issmoothfunction_const Uc phi psi Vc c).

  Example smooth_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (c : R) (x : M) : (smooth_const c).1 x = c := idpath.

  (** * 2. Derivations at a point *)

  (** Linear, and Leibniz's rule at [p]. The smoothness proofs of the
      combinations are arguments, so [X] meets each combination however
      it was proved smooth. *)
  Definition IsDerivationAt `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : M) (X : smooth_function psi Vc -> R) : Type
    := prod (forall (f g : smooth_function psi Vc) (a b : R)
           (hfg : IsSmoothFunction psi Vc (fun x => a * f.1 x + b * g.1 x)),
           X ((fun x => a * f.1 x + b * g.1 x); hfg) = a * X f + b * X g)
        (forall (f g : smooth_function psi Vc)
             (hfg : IsSmoothFunction psi Vc (fun x => f.1 x * g.1 x)),
             X ((fun x => f.1 x * g.1 x); hfg) = f.1 p * X g + g.1 p * X f).

  Global Instance ishprop_isderivationat `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : M) (X : smooth_function psi Vc -> R)
    : IsHProp (IsDerivationAt p X).
  Proof. unfold IsDerivationAt. exact _. Qed.

  Definition tangent_space `{lem : ExcludedMiddle} `{ua : Univalence} (p : M) : Type
    := {X : smooth_function psi Vc -> R & IsDerivationAt p X}.

  Example tangent_space_at `{lem : ExcludedMiddle} `{ua : Univalence} (p : M)
    : tangent_space p = {X : smooth_function psi Vc -> R & IsDerivationAt p X}
    := idpath.

  Lemma path_tangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : M) (X Y : tangent_space p) (h : forall f, X.1 f = Y.1 f)
    : X = Y.
  Proof. apply path_sigma_hprop. exact (path_forall _ _ h). Qed.

  Lemma derivation_one `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (X : tangent_space p) : X.1 (smooth_const 1) = 0.
  Proof.
    pose proof (snd X.2 (smooth_const 1) (smooth_const 1)
                  (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const 1).2 (smooth_const 1).2))
      as e.
    assert (q : forall hfg, ((fun x : M => (smooth_const 1).1 x * (smooth_const 1).1 x); hfg)
                            = smooth_const 1).
    { intro hfg. apply path_smooth_function. intro x. cbn. cring_paths. }
    rewrite q in e. cbn in e. set (v := X.1 (smooth_const 1)) in *. clearbody v.
    transitivity ((1 * v + 1 * v) - v); [cring_paths|]. rewrite <- e. cring_paths.
  Qed.

  (** A derivation kills the constants (Michor, 1.7). *)
  Lemma derivation_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (p : M) (X : tangent_space p) (c : R) : X.1 (smooth_const c) = 0.
  Proof.
    pose proof (fst X.2 (smooth_const 1) (smooth_const 1) c 0
                  (issmoothfunction_plus Uc phi psi Vc _ _
                     (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const c).2 (smooth_const 1).2)
                     (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const 0).2 (smooth_const 1).2)))
      as e.
    rewrite derivation_one in e.
    assert (q : forall hfg,
               ((fun x : M => c * (smooth_const 1).1 x + 0 * (smooth_const 1).1 x); hfg)
               = smooth_const c).
    { intro hfg. apply path_smooth_function. intro x. cbn. cring_paths. }
    rewrite q in e. rewrite e. cring_paths.
  Qed.

  (** [X] sees a smooth function, not how it was proved smooth. *)
  Lemma derivation_path `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : M) (X : tangent_space p) (F G : M -> R)
    (hF : IsSmoothFunction psi Vc F) (hG : IsSmoothFunction psi Vc G) (e : forall x, F x = G x)
    : X.1 (F; hF) = X.1 (G; hG).
  Proof. exact (ap X.1 (path_smooth_function (F; hF) (G; hG) e)). Qed.

  Lemma derivation_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      (p : M) (X : tangent_space p) (f g : smooth_function psi Vc)
    (hfg : IsSmoothFunction psi Vc (fun x => f.1 x + g.1 x))
    : X.1 ((fun x => f.1 x + g.1 x); hfg) = X.1 f + X.1 g.
  Proof.
    pose proof (fst X.2 f g 1 1
                  (issmoothfunction_plus Uc phi psi Vc _ _
                     (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const 1).2 f.2)
                     (issmoothfunction_mult Uc phi psi Vc _ _ (smooth_const 1).2 g.2)))
      as e.
    refine (derivation_path p X _ (fun x => 1 * f.1 x + 1 * g.1 x) _ _ _ @ e @ _).
    - intro x. rewrite !Rmult_1_l. reflexivity.
    - rewrite !Rmult_1_l. reflexivity.
  Qed.

  Lemma issmoothfunction_sum_fin `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (m : nat) (F : Fin m -> M -> R)
    (hF : forall j, IsSmoothFunction psi Vc (F j))
    : IsSmoothFunction psi Vc (fun x => sum_fin m (fun j => F j x)).
  Proof.
    induction m as [| m IH].
    - exact (issmoothfunction_const Uc phi psi Vc 0).
    - exact (issmoothfunction_plus Uc phi psi Vc _ _ (IH (fun j => F (inl j)) (fun j => hF (inl j)))
               (hF (inr tt))).
  Qed.

  Lemma derivation_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (p : M) (X : tangent_space p) (m : nat)
    (F : Fin m -> smooth_function psi Vc)
    (h : IsSmoothFunction psi Vc (fun x => sum_fin m (fun j => (F j).1 x)))
    : X.1 ((fun x => sum_fin m (fun j => (F j).1 x)); h) = sum_fin m (fun j => X.1 (F j)).
  Proof.
    induction m as [| m IH].
    - exact (derivation_path p X _ _ h (smooth_const 0).2 (fun _ => idpath)
             @ derivation_const p X 0).
    - pose proof (issmoothfunction_sum_fin m (fun j => (F (inl j)).1) (fun j => (F (inl j)).2))
        as hS.
      exact (derivation_plus p X (_; hS) (F (inr tt)) h
             @ ap (fun v => v + X.1 (F (inr tt))) (IH (fun j => F (inl j)) hS)).
  Qed.

  (** * 3. The tangent space as a module *)

  Context (p : M).

  Definition tangent_zero `{lem : ExcludedMiddle} `{ua : Univalence} : tangent_space p.
  Proof.
    exists (fun _ => 0). split.
    - intros f g a b hfg. cring_paths.
    - intros f g hfg. cring_paths.
  Defined. (* computes: the Example tangent_zero_at *)

  Definition tangent_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (X Y : tangent_space p) : tangent_space p.
  Proof.
    exists (fun f => X.1 f + Y.1 f). split.
    - intros f g a b hfg. rewrite (fst X.2), (fst Y.2). cring_paths.
    - intros f g hfg. rewrite (snd X.2), (snd Y.2). cring_paths.
  Defined. (* computes: the Example tangent_plus_at *)

  Definition tangent_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (X : tangent_space p) : tangent_space p.
  Proof.
    exists (fun f => c * X.1 f). split.
    - intros f g a b hfg. rewrite (fst X.2). cring_paths.
    - intros f g hfg. rewrite (snd X.2). cring_paths.
  Defined. (* computes: the Example tangent_scale_at *)

  Definition tangent_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : tangent_space p) : tangent_space p := tangent_scale (- 1) X.

  (** The finite combination [Σⱼ vⱼ Dⱼ]. *)
  Definition tangent_combination `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (v : Fin m -> R) (D : Fin m -> tangent_space p)
    : tangent_space p.
  Proof.
    exists (fun f => sum_fin m (fun j => v j * (D j).1 f)). split.
    - intros f g a b hfg.
      rewrite (sum_fin_ext m _ (fun j => a * (v j * (D j).1 f) + b * (v j * (D j).1 g))).
      + rewrite sum_fin_plus, <- !sum_fin_mult_l. reflexivity.
      + intro j. rewrite (fst (D j).2). cring_paths.
    - intros f g hfg.
      rewrite (sum_fin_ext m _ (fun j => f.1 p * (v j * (D j).1 g) + g.1 p * (v j * (D j).1 f))).
      + rewrite sum_fin_plus, <- !sum_fin_mult_l. reflexivity.
      + intro j. rewrite (snd (D j).2). cring_paths.
  Defined. (* computes: the Example tangent_combination_at *)

  (** The zero map is a derivation at every point. *)
  Example isderivationat_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsDerivationAt p (fun _ => 0) := tangent_zero.2.

  Example tangent_combination_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (m : nat) (v : Fin m -> R) (D : Fin m -> tangent_space p)
    (f : smooth_function psi Vc)
    : (tangent_combination m v D).1 f = sum_fin m (fun j => v j * (D j).1 f)
    := idpath.

  Example tangent_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : smooth_function psi Vc) : tangent_zero.1 f = 0 := idpath.

  Example tangent_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (X Y : tangent_space p) (f : smooth_function psi Vc)
    : (tangent_plus X Y).1 f = X.1 f + Y.1 f
    := idpath.

  Example tangent_scale_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) (X : tangent_space p) (f : smooth_function psi Vc)
    : (tangent_scale c X).1 f = c * X.1 f
    := idpath.

  Example tangent_neg_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (X : tangent_space p) (f : smooth_function psi Vc)
    : (tangent_neg X).1 f = - 1 * X.1 f
    := idpath.

  Global Instance ishset_tangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsHSet (tangent_space p).
  Proof. unfold tangent_space. exact _. Qed.

  #[local] Instance plus_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Plus (tangent_space p) := tangent_plus.
  #[local] Instance zero_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Zero (tangent_space p) := tangent_zero.
  #[local] Instance neg_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Neg (tangent_space p) := tangent_neg.
  #[local] Instance scalar_tangent `{lem : ExcludedMiddle} `{ua : Univalence}
      : Scalar R (tangent_space p) := tangent_scale.

  Global Instance isleftmodule_tangent_space `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLeftModule R (tangent_space p).
  Proof.
    snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _
      (Build_IsAbGroup _ _ _ _ (Build_IsGroup _ _ _ _
         (Build_IsMonoid _ _ _ (Build_IsSemiGroup _ _ _ _) _ _) _ _) _) _ _ _ _).
    1: exact _.
    all: intros; apply path_tangent_space; intro f; cbn; cring_paths.
  Qed.

End Tangent.
