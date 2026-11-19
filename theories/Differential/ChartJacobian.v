(** The tangent map in charts. Read through charts [i] of [M] and [j] of
    [N], a smooth [F] is [τ = φ'ⱼ ∘ F ∘ ψᵢ], smooth on the open
    [Vcᵢ ∩ ψᵢ⁻¹ F⁻¹ Uc'ⱼ] ([read_dom]). Its Jacobian ([read_jacobian]) is
    the matrix of the tangent map in the chart bases
    ([tangent_map_chart_vector]). The chain rule behind it is
    [rpartial_compose_value], for smooth maps and any values of the
    partials.

    Original, over [Differential/TangentMap], [TangentBasis] and
    [Analysis/OpenSubsets]. Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 1.11 (p. 8): "the matrix of [T_x f] ... in the
    bases ... is just the Jacobi matrix".

    Contents:
    1. The chain rule at a point
    2. The Jacobian of a reading
    3. The tangent map in chart bases

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing FiniteTypes FiniteDecidable.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.Topology Require Import Space.
From Quince.Analysis Require Import Derivatives PartialIncrement OpenVec OpenSubsets.
From Quince.Differential Require Import CkOn FormSums Chart Atlas SmoothMap Tangent
  ChartDerivation TangentMap TangentBasis.

Local Open Scope hierarchy_scope.

(** * 1. The chain rule at a point *)

(** [∂ₖ(g ∘ f)(x) = Σₗ ∂ₗg(f x) ∂ₖfₗ(x)], for any values of the partials. *)
Lemma rpartial_compose_value `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n m : nat} (U : fvec (R := R) n -> HProp)
  (oU : IsOpenVec U) (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
  (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R) (hfU : MapsInto U V f)
  (hf : IsSmoothMapOn U f) (hg : IsSmoothOn V g) (x : fvec n) (u : U x) (k : Fin n)
  (Dg : fvec (R := R) m) (hDg : forall l, rpartial g (f x) l (Dg l))
  (Df : fvec (R := R) m) (hDf : forall l, rpartial (fun z => f z l) x k (Df l))
  (c : R) (hc : rpartial (fun z => g (f z)) x k c)
  : c = sum_fin m (fun l => Dg l * Df l).
Proof.
  pose proof (finite_choice _ (fun _ => tt)
                (fun i => partials_of_isckon U oU 0 _ (issmoothon_isckon U _ (hf i) 1))) as hF.
  pose proof (partials_of_isckon V oV 0 g (issmoothon_isckon V _ hg 1)) as hG.
  strip_truncations. destruct hG as [G [hG cG]].
  refine (uniqueness_limite _ _ _ _ hc
            (rpartial_compose_on U oU V oV f g hfU (fun z i j => (hF i).1 j z) (fun z l => G l z)
               (fun y u i j => fst (hF i).2 y u j) (fun y u i => snd (hF i).2 y u)
               hG cG x u k) @ _).
  apply sum_fin_ext; intro l.
  rewrite (uniqueness_limite _ _ _ _ (hG (f x) (hfU x u) l) (hDg l)),
    (uniqueness_limite _ _ _ _ (fst (hF l).2 x u k) (hDf l)).
  reflexivity.
Qed.

Section ChartJacobian.

  (** * 2. The Jacobian of a reading *)

  Definition read_dom
      {M N : Type} {n : nat} {I J : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (F : M -> N)
      (i : I) (j : J) : fvec (R := R) n -> HProp
    := Vc i ⊓ preimage (psi i) (preimage F (Uc' j)).

  Definition read_map
      {M N : Type} {n m : nat} {I J : Type} (psi : I -> fvec (R := R) n -> M)
      (phi' : J -> N -> fvec (R := R) m) (F : M -> N)
      (i : I) (j : J) (y : fvec (R := R) n) : fvec (R := R) m
    := phi' j (F (psi i y)).

  Example read_map_at
      {M N : Type} {n m : nat} {I J : Type} (psi : I -> fvec (R := R) n -> M)
      (phi' : J -> N -> fvec (R := R) m) (F : M -> N) (i : I) (j : J) (y : fvec (R := R) n)
    : read_map psi phi' F i j y = phi' j (F (psi i y))
    := idpath.

  Lemma read_dom_open `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (i : I) (j : J) : IsOpenVec (read_dom psi Vc Uc' F i j).
  Proof.
    exact (smoothmap_domain_open Uc phi psi Vc F (fst hF) i (Uc' j)
             (chart_open_dom (IsChart := atlas_chart j))).
  Qed.

  Lemma read_map_into `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H0 : Open N} {n m : nat} {I J : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp)
      (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (i : I) (j : J) : MapsInto (read_dom psi Vc Uc' F i j) (Vc' j) (read_map psi phi' F i j).
  Proof. intros y hy. exact (chart_maps_to (IsChart := atlas_chart j) _ (snd hy)). Qed.

  (** The point of [p] lies in the domain of the reading. *)
  Lemma read_dom_point `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} {n : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (F : M -> N) (i : I) (j : J) (p : M) (u : Uc i p) (u' : Uc' j (F p))
    : read_dom psi Vc Uc' F i j (phi i p).
  Proof.
    refine (chart_maps_to (IsChart := atlas_chart i) p u, _).
    exact (transport (fun q => Uc' j (F q)) (chart_left (IsChart := atlas_chart i) p u)^ u').
  Qed.

  (** The Jacobian of the reading; [0] off its domain. *)
  Definition read_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (i : I) (j : J) (y : fvec (R := R) n) : matrix (R := R) m n
    := match LEM (read_dom psi Vc Uc' F i j y) _ with
       | inl hy => fun l k => (rpartial_value (read_dom psi Vc Uc' F i j) (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) _
                                 (snd hF i j l) y hy k).1
       | inr _ => fun _ _ => 0
       end.

  Example read_jacobian_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (i : I) (j : J) (y : fvec (R := R) n) (l : Fin m) (k : Fin n)
    (ny : ~ (read_dom psi Vc Uc' F) i j y) : read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j y l k = 0.
  Proof.
    unfold read_jacobian. destruct (LEM (read_dom psi Vc Uc' F i j y) _) as [hy | _];
      [destruct (ny hy) | reflexivity].
  Qed.

  Lemma read_jacobian_spec `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (i : I) (j : J) (y : fvec (R := R) n) (hy : read_dom psi Vc Uc' F i j y)
    (l : Fin m) (k : Fin n)
    : rpartial (fun z => (read_map psi phi' F) i j z l) y k (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j y l k).
  Proof.
    unfold read_jacobian. destruct (LEM (read_dom psi Vc Uc' F i j y) _) as [hy' | ny]; [|destruct (ny hy)].
    exact (rpartial_value (read_dom psi Vc Uc' F i j) (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) _ (snd hF i j l) y hy' k).2.
  Qed.

  (** * 3. The tangent map in chart bases *)

  (** The chain rule for [g ∘ F] through the two charts. *)
  Lemma chart_partial_after `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F)
      (g : smooth_function psi' Vc') (i : I) (j : J) (p : M) (u : Uc i p)
    (u' : Uc' j (F p)) (k : Fin n)
    : chart_partial Uc phi psi Vc (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g) i (phi i p)
        (chart_maps_to (IsChart := atlas_chart i) p u) k
      = sum_fin m (fun l =>
          chart_partial Uc' phi' psi' Vc' g j (phi' j (F p))
            (chart_maps_to (IsChart := atlas_chart j) (F p) u') l
          * (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF) i j (phi i p) l k).
  Proof.
    pose proof (read_dom_point Uc phi psi Vc Uc' F i j p u u') as hy.
    pose proof (chart_left (IsChart := atlas_chart i) p u) as e.
    refine (rpartial_compose_value (read_dom psi Vc Uc' F i j) (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) (Vc' j)
              (atlas_open_cod Uc' phi' psi' Vc' j) (read_map psi phi' F i j) (fun z => g.1 (psi' j z))
              (read_map_into psi Vc Uc' phi' psi' Vc' F i j) (snd hF i j) (g.2 j) (phi i p) hy k _ _ _
              (fun l => (read_jacobian_spec Uc phi psi Vc Uc' phi' psi' Vc' F hF) i j (phi i p) hy l k) _ _).
    - intro l.
      refine (transport (fun z => rpartial (fun w => g.1 (psi' j w)) z l _) _
                (chart_partial_spec Uc' phi' psi' Vc' g j (phi' j (F p)) _ l)).
      unfold read_map. rewrite e. reflexivity.
    - refine (rpartial_eq_on (read_dom psi Vc Uc' F i j) (read_dom_open Uc phi psi Vc Uc' phi' psi' Vc' F hF i j) _ _ (phi i p) hy k _ _
                (chart_partial_spec Uc phi psi Vc
                   (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g) i (phi i p) _ k)).
      intros z hz. exact (smoothmap_read psi Vc Uc' phi' psi' Vc' F i j g.1 z hz)^.
  Qed.

  (** [T_p F (Σₖ vₖ ∂/∂uᵏ) = Σₗ (J v)ₗ ∂/∂u'ˡ], Michor's 1.11. *)
  Theorem tangent_map_chart_vector `{lem : ExcludedMiddle} `{ua : Univalence}
      {M N : Type} `{H : Open M} `{H0 : Open N} {n m : nat} {I J : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{AM : !IsSmoothAtlas Uc phi psi Vc}
      (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
      (Vc' : J -> fvec (R := R) m -> HProp) `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'} (F : M -> N)
      (hF : IsSmoothMap psi Vc Uc' phi' F) (i : I) (j : J) (p : M) (u : Uc i p) (u' : Uc' j (F p))
    (v : fvec (R := R) n)
    : tangent_map Uc phi psi Vc Uc' phi' psi' Vc' F hF p (chart_vector Uc phi psi Vc i p u v)
      = chart_vector Uc' phi' psi' Vc' j (F p) u' (matrix_apply (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF i j (phi i p)) v).
  Proof.
    apply path_tangent_space; intro g.
    change (sum_fin n (fun k => v k * chart_partial Uc phi psi Vc
                                        (smooth_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g)
                                        i (phi i p) (chart_maps_to (IsChart := atlas_chart i) p u) k)
            = sum_fin m (fun l => sum_fin n (fun k => (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF) i j (phi i p) l k * v k)
                * chart_partial Uc' phi' psi' Vc' g j (phi' j (F p))
                    (chart_maps_to (IsChart := atlas_chart j) (F p) u') l)).
    transitivity (sum_fin n (fun k => sum_fin m (fun l =>
                    (read_jacobian Uc phi psi Vc Uc' phi' psi' Vc' F hF) i j (phi i p) l k * v k
                    * chart_partial Uc' phi' psi' Vc' g j (phi' j (F p))
                        (chart_maps_to (IsChart := atlas_chart j) (F p) u') l))).
    - apply sum_fin_ext; intro k.
      rewrite (chart_partial_after Uc phi psi Vc Uc' phi' psi' Vc' F hF g i j p u u' k), sum_fin_mult_l.
      apply sum_fin_ext; intro l. cring_paths.
    - refine (sum_fin_swap _ _ _ @ _). apply sum_fin_ext; intro l.
      rewrite sum_fin_mult_r. reflexivity.
  Qed.

End ChartJacobian.
