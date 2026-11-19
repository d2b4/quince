(** The tangent map of a smooth map. A smooth [F : M → N] carries a
    derivation [X] at [p] to the derivation [g ↦ X (g ∘ F)] at [F p]
    ([tangent_map]). It is linear ([tangent_map_plus],
    [tangent_map_scale]) and functorial ([tangent_map_idmap],
    [tangent_map_compose]).

    Original; Michor, *Topics in Differential Geometry* (2008), author's
    PDF, 1.11 (p. 8), [(T_x f X)(h) = X(h ∘ f)].

    Contents:
    1. Smooth functions along a smooth map
    2. The tangent map
    3. Functoriality

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import Atlas SmoothMap Tangent.

Local Open Scope hierarchy_scope.

Section TangentMap.

  (** * 1. Smooth functions along a smooth map *)

  Definition smooth_after `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (g : smooth_function psi' Vc') : smooth_function psi Vc
    := (fun x => g.1 (F x); issmoothfunction_compose Uc phi psi Vc Uc' phi' psi' Vc' F hF g.1 g.2).

  Example smooth_after_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (g : smooth_function psi' Vc') (x : M)
    : (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g).1 x = g.1 (F x)
    := idpath.

  (** * 2. The tangent map *)

  (** [T_p F X = (g ↦ X (g ∘ F))]. *)
  Definition tangent_map `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (p : M) (X : tangent_space psi Vc p) : tangent_space psi' Vc' (F p).
  Proof.
    exists (fun g => X.1 (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g)). split.
    - intros f g a b hfg. exact (fst X.2 (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF f) (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g) a b _).
    - intros f g hfg. exact (snd X.2 (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF f) (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g) _).
  Defined. (* computes: the Example tangent_map_at *)

  Example tangent_map_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (p : M) (X : tangent_space psi Vc p) (g : smooth_function psi' Vc')
    : (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p X).1 g = X.1 (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g)
    := idpath.

  Lemma tangent_map_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (p : M) (X Y : tangent_space psi Vc p)
    : tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (tangent_plus psi Vc p X Y)
      = tangent_plus psi' Vc' (F p) (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p X) (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p Y).
  Proof. apply path_tangent_space. intro g. reflexivity. Qed.

  Lemma tangent_map_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N : Type} `{H0 : Open M} `{H1 : Open N} {n m : nat} {I J : Type}
      (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (p : M) (c : R) (X : tangent_space psi Vc p)
    : tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (tangent_scale psi Vc p c X)
      = tangent_scale psi' Vc' (F p) c (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p X).
  Proof. apply path_tangent_space. intro g. reflexivity. Qed.

End TangentMap.

(** * 3. Functoriality *)

Section Functorial.

  Lemma tangent_map_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} `{H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (hid : IsSmoothMap psi Vc Uc phi idmap) (p : M)
    (X : tangent_space psi Vc p)
    : tangent_map Uc phi psi Vc Uc phi psi Vc idmap hid p X = X.
  Proof.
    apply path_tangent_space. intro g. refine (ap X.1 _).
    apply path_smooth_function. intro x. reflexivity.
  Qed.

  (** [T_p (G ∘ F) = T_{F p} G ∘ T_p F]. *)
  Theorem tangent_map_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M N P : Type} `{H0 : Open M} `{H1 : Open N} `{H2 : Open P} {n m l : nat}
      {I J L : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
      (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp)
      `{AM : !IsSmoothAtlas Uc phi psi Vc} (Uc' : J -> N -> HProp)
      (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (Uc'' : L -> P -> HProp) (phi'' : L -> P -> fvec (R := R) l)
      (psi'' : L -> fvec (R := R) l -> P) (Vc'' : L -> fvec (R := R) l -> HProp)
      `{AP : !IsSmoothAtlas Uc'' phi'' psi'' Vc''}
      (F : M -> N) (G : N -> P) (hF : IsSmoothMap psi Vc Uc' phi' F)
    (hG : IsSmoothMap psi' Vc' Uc'' phi'' G)
    (hGF : IsSmoothMap psi Vc Uc'' phi'' (fun x => G (F x))) (p : M)
    (X : tangent_space psi Vc p)
    : tangent_map Uc phi psi Vc Uc'' phi'' psi'' Vc'' (fun x => G (F x)) hGF p X
      = tangent_map Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' G hG (F p)
          (tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p X).
  Proof.
    apply path_tangent_space. intro g. refine (ap X.1 _).
    apply path_smooth_function. intro x. reflexivity.
  Qed.

End Functorial.
