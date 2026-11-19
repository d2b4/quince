(** The Riesz representation theorem. Every bounded linear functional
    [f] on a Hilbert space is [ip z] for exactly one vector [z]
    ([riesz]). If [f] vanishes everywhere, [z] is [0]. Otherwise some
    [f x₀] is non-zero, and the orthogonal projection of
    [OrthoProjection] onto the kernel of [f], which is closed, gives
    [w = x₀ - P x₀], orthogonal to the kernel with [f w = f x₀]; for
    each [x], [x - (f x / f w) w] lies in the kernel, so
    [ip w x = (f x / f w) ‖w‖²], and [z = (f w / ‖w‖²) w] represents
    [f]. Uniqueness is [inner_ext]. The representing vector attains
    the bound: [f z = ‖z‖²] and [|f x| ≤ ‖z‖ ‖x‖].

    Like the projection, the theorem takes [ExcludedMiddle] and
    countable choice for families of sets ([HasTrChoice 0 nat]) as
    section hypotheses; [ExcludedMiddle] also decides whether [f]
    vanishes everywhere.

    Original; the statement is the textbook one (Kreyszig,
    Introductory Functional Analysis with Applications, section 3.8,
    theorem 3.8-1), with Mathlib's [InnerProductSpace.toDual] read for
    the shape. At 56a00585 (Analysis/InnerProductSpace/Dual) that is
    a conjugate-linear isometric equivalence of a complete space over
    [ℝ] or [ℂ] with its continuous dual; here the scalars are real,
    and the isometry appears only as [riesz_self] and [riesz_bound],
    with no operator norm or bundled equivalence. FormalML's
    CertRL/LM/continuous_linear_map covers it but
    is LGPL-3 and was not used.

    Contents:
    1. Representing vectors are unique
    2. The representer of a vector orthogonal to the kernel
    3. The representation theorem
    4. The norm of the representing vector

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Abs.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import CompleteMetric InnerNorm Hilbert OrthoProjection
  LinearFunctional.

Local Open Scope hierarchy_scope.

(** * 1. Representing vectors are unique *)

Section Unique.

  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Global Instance ishprop_representing `{lem : ExcludedMiddle} `{ua : Univalence} (f : V -> R)
    : IsHProp {z : V & forall x : V, f x = ip z x}.
  Proof.
    apply hprop_allpath. intros [z h] [z' h'].
    pose proof (ishset_metric (inner_dist ip)).
    refine (path_sigma_hprop (z; h) (z'; h') (inner_ext ip z z' (fun y => (h y)^ @ h' y))).
  Qed.

End Unique.

(** * 2. The representer of a vector orthogonal to the kernel *)

Section Representer.

  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** A functional with no value merely apart from [0] is [ip 0]. *)
  Lemma representing_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : V -> R) (n : ~ merely {x0 : V & f x0 <> 0})
    : forall x : V, f x = ip 0 x.
  Proof.
    intro x. rewrite (inner_zero_l ip).
    destruct (ordered_field_trichotomy (f x) 0) as [[l | e] | g]; [| exact e |].
    - elim (n (tr (x; fun e => Rlt_irrefl 0 (transport (fun t => t < 0) e l)))).
    - elim (n (tr (x; fun e => Rlt_irrefl 0 (transport (fun t => 0 < t) e g)))).
  Qed.

  Context (f : V -> R) `{!IsModuleHom (R := R) f}.

  Lemma inner_self_pos_of_value `{ua : Univalence} (w : V) (nw : f w <> 0) : 0 < ip w w.
  Proof.
    destruct (inner_self_nonneg ip w) as [l | e]; [exact l |].
    elim (nw (ap f (inner_self_zero ip w e^) @ modulehom_zero f)).
  Qed.

  (** For [w] orthogonal to the kernel, [x - (f x / f w) w] lies in the
      kernel, so [ip w x = (f x / f w) ‖w‖²]. *)
  Lemma inner_perp_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : V) (pw : orthogonal_complement ip (kernel_hprop f) w)
    (nw : f w <> 0) (x : V)
    : ip w x = f x / f w * ip w w.
  Proof.
    pose (t := f x / f w).
    assert (kv : f (x - scalar t w) = 0).
    { rewrite (modulehom_minus f), (modulehom_scalar f). unfold t, scalar, scalar_self. cfield_paths.
      exact nw. }
    pose proof (pw _ kv) as e.
    rewrite (inner_plus_r ip), (inner_neg_r ip), (inner_scalar_r ip) in e.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    apply Rle_antisym; unfold t in *; linarith.
  Qed.

  (** Such a [w] gives the representer [(f w / ‖w‖²) w]. *)
  Lemma representing_of_perp `{lem : ExcludedMiddle} `{ua : Univalence}
      (w : V) (pw : orthogonal_complement ip (kernel_hprop f) w)
    (nw : f w <> 0)
    : forall x : V, f x = ip (scalar (f w / ip w w) w) x.
  Proof.
    intro x. rewrite (inner_scalar_l ip), (inner_perp_kernel w pw nw x). cfield_paths.
    repeat split; first [exact nw | exact (Rlt_neq _ (inner_self_pos_of_value w nw))].
  Qed.

End Representer.

(** * 3. The representation theorem *)

Section Riesz.

  (** The kernel's orthogonal vector: [x0] less its projection onto the
      kernel is orthogonal to the kernel and has the value of [x0]. *)
  Lemma kernel_perp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f) (x0 : V)
    : let w := x0 - ortho_proj ip (kernel_hprop f) (closed_kernel ip f bf) x0 in
      (f w = f x0) * orthogonal_complement ip (kernel_hprop f) w.
  Proof.
    split.
    - rewrite (modulehom_minus f).
      rewrite (ortho_proj_mem ip (kernel_hprop f) (closed_kernel ip f bf) x0 : f _ = 0).
      cring_paths.
    - exact (ortho_proj_perp ip (kernel_hprop f) (closed_kernel ip f bf) x0).
  Qed.

  Theorem riesz `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (f : V -> R) `{!IsModuleHom (R := R) f} (bf : IsBounded ip f)
    : {z : V & forall x : V, f x = ip z x}.
  Proof.
    pose proof (kernel_perp ip f bf) as kp.
    destruct (LEM (merely {x0 : V & f x0 <> 0}) _) as [n | n].
    2: exact (0; representing_zero ip f n).
    strip_truncations. destruct n as [x0 n0].
    destruct (kp x0) as [fw pw].
    refine (_; representing_of_perp ip f _ pw _).
    rewrite fw; exact n0.
  Qed.

  Example riesz_inner `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (z : V) : (riesz ip (ip z) (isbounded_inner ip z)).1 = z.
  Proof.
    exact (inner_ext ip _ _ (fun y => ((riesz ip (ip z) (isbounded_inner ip z)).2 y)^)).
  Qed.

  (** * 4. The norm of the representing vector *)

  Lemma riesz_self `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (f : V -> R) `{IsModuleHom0 : !IsModuleHom (R := R) f} (bf : IsBounded ip f)
      : f (riesz ip f bf).1 = ip (riesz ip f bf).1 (riesz ip f bf).1.
  Proof. exact ((riesz ip f bf).2 _). Qed.

  Lemma riesz_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (f : V -> R) `{IsModuleHom0 : !IsModuleHom (R := R) f} (bf : IsBounded ip f)
      (x : V) : Rabs (f x) ≤ inner_norm ip (riesz ip f bf).1 * inner_norm ip x.
  Proof. rewrite ((riesz ip f bf).2 x). exact (inner_abs_le_norm ip _ _). Qed.

End Riesz.
