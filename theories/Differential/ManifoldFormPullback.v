(** The pullback of a form on a manifold. A smooth [F : M → N] pulls a
    form back through its tangent map ([mform_pullback]). That gives a
    form ([ismanifoldform_pullback]), respects sums, multiples and the
    wedge, sends a function [f] to [f ∘ F] and [dg] to [d(g ∘ F)], and is
    functorial ([mform_pullback_idmap], [mform_pullback_compose]).

    Original, over [Differential/TangentMap] and [ManifoldForm]. Michor,
    *Topics in Differential Geometry* (2008), author's PDF, 9.5 (p. 117).

    Contents:
    1. The pullback
    2. Operations
    3. Functoriality

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Update.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import Atlas SmoothMap Tangent TangentMap ManifoldForm.

Local Open Scope hierarchy_scope.

(** * 1. The pullback *)

Section Pullback.

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** Michor's [(f* ϕ)ₓ(X₁, …, X_k) = ϕ_{f(x)}(T f X₁, …, T f X_k)]. *)
  Definition mform_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      {k : nat} (w : manifold_form psi' Vc' k) : manifold_form psi Vc k
    := fun p v => w (F p) (fun a => tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (v a)).

  Example mform_pullback_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w p v
      = w (F p) (fun a => tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (v a))
    := idpath.

  Lemma ismanifoldform_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsManifoldForm psi' Vc' w) : IsManifoldForm psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w).
  Proof.
    intro p. destruct (hw (F p)) as [mw aw]. split.
    - constructor.
      + intros v i x y. unfold mform_pullback.
        rewrite !update_after.
        change (x + y) with (tangent_plus psi Vc p x y).
        rewrite tangent_map_plus. exact (multilinear_plus (f := w (F p)) _ i _ _).
      + intros v i r x. unfold mform_pullback.
        rewrite !update_after.
        change (scalar r x) with (tangent_scale psi Vc p r x).
        rewrite tangent_map_scale. exact (multilinear_scalar (f := w (F p)) _ i r _).
    - intros v a b q e. unfold mform_pullback.
      exact (alternating_eq (w (F p))
               (fun c => tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (v c)) a b q
               (ap (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p) e)).
  Qed.

  (** * 2. Operations *)

  Theorem mform_pullback_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (a b : manifold_form psi' Vc' k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (mform_plus psi' Vc' a b) p v
      = mform_plus psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF a) (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF b) p v.
  Proof. reflexivity. Qed.

  Theorem mform_pullback_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      {k : nat} (f : N -> R) (a : manifold_form psi' Vc' k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (mform_mult psi' Vc' f a) p v
      = mform_mult psi Vc (fun x => f (F x)) (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF a) p v.
  Proof. reflexivity. Qed.

  (** [F* (a ∧ b) = F* a ∧ F* b]. *)
  Theorem mform_pullback_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k l : nat} (a : manifold_form psi' Vc' k)
    (b : manifold_form psi' Vc' l) (p : M) (v : Fin (l + k)%nat -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (mform_wedge psi' Vc' a b) p v
      = mform_wedge psi Vc (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF a) (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF b) p v.
  Proof. reflexivity. Qed.

  Theorem mform_pullback_function `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (f : N -> R) (p : M) (v : Fin 0 -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (mform_function psi' Vc' f) p v
      = mform_function psi Vc (fun x => f (F x)) p v.
  Proof. reflexivity. Qed.

  (** [F* (dg) = d(g ∘ F)]. *)
  Theorem mform_pullback_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (g : smooth_function psi' Vc') (p : M)
    (v : Fin 1 -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF (mform_differential psi' Vc' g) p v
      = mform_differential psi Vc (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g) p v.
  Proof. reflexivity. Qed.

End Pullback.

(** * 3. Functoriality *)

Section Functorial.

  Theorem mform_pullback_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (hid : IsSmoothMap psi Vc Uc phi idmap)
    (w : manifold_form psi Vc k) (p : M) (v : Fin k -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc phi psi Vc idmap hid w p v = w p v.
  Proof.
    refine (ap (w p) (path_forall _ _ _)). intro a.
    exact (tangent_map_idmap Uc phi psi Vc hid p (v a)).
  Qed.

  (** [(G ∘ F)* = F* ∘ G*]. *)
  Theorem mform_pullback_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N P : Type} `{H0 : Open M} `{H1 : Open N} `{H2 : Open P} {n m l : nat}
      {I J L : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
      `{AM : !IsSmoothAtlas Uc phi psi Vc} (Uc' : J -> N -> HProp)
      (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (Uc'' : L -> P -> HProp) (phi'' : L -> P -> fvec (R := R) l)
      (psi'' : L -> fvec (R := R) l -> P) (Vc'' : L -> fvec (R := R) l -> HProp)
      `{AP : !IsSmoothAtlas Uc'' phi'' psi'' Vc''} {k : nat} (F : M -> N) (G : N -> P)
    (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc'' phi'' G)
    (hGF : IsSmoothMap psi Vc Uc'' phi'' (fun x => G (F x)))
    (w : manifold_form psi'' Vc'' k) (p : M) (v : Fin k -> tangent_space psi Vc p)
    : mform_pullback Uc phi psi Vc Uc'' phi'' psi'' Vc'' (fun x => G (F x)) hGF w p v
      = mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF
          (mform_pullback Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' G hG w) p v.
  Proof.
    refine (ap (w (G (F p))) (path_forall _ _ _)). intro a.
    exact (tangent_map_compose Uc phi psi Vc Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' F G hF hG hGF
             p (v a)).
  Qed.

End Functorial.
