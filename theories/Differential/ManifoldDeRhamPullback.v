(** The map of de Rham cohomology a smooth map induces. For [F : M → N] smooth, [F*]
    takes smooth forms to smooth forms, closed to closed and exact to exact, since
    [d] commutes with it ([mform_d_pullback]), so it descends to
    [mderham N k → mderham M k] ([mderham_pullback]). This is a contravariant functor
    ([mderham_pullback_idmap], [mderham_pullback_compose]).

    Original, over [Differential/ManifoldDeRham]; the shape of
    [Differential/DeRhamPullback]. Michor, *Topics in Differential Geometry* (2008),
    author's PDF, 11.1 (p. 131), the map [f*], here a map of sets in each degree, where
    Michor's is a homomorphism of algebras. Michor's manifolds are second countable and
    metrizable and may have boundary; here [M] and [N] are Hausdorff, each with one
    smooth atlas, without boundary.

    Contents:
    1. Pullback of closed and exact forms
    2. The map on classes
    3. Functoriality

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Chart Atlas SmoothMap Tangent ManifoldForm
  ManifoldFormPullback SmoothForm ManifoldExtDeriv ManifoldClosedForms ManifoldDeRham.

Local Open Scope hierarchy_scope.

Section PullbackMap.

  Context `{PropResizing} {M N : Type} `{IsTopology M} `{!IsHausdorff M} `{IsTopology N} `{!IsHausdorff N}
    {n m : nat} {I J : Type} (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n)
    (psi : I -> fvec (R := R) n -> M) (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp)
    (phi' : J -> N -> fvec (R := R) m) (psi' : J -> fvec (R := R) m -> N)
    (Vc' : J -> fvec (R := R) m -> HProp) (F : M -> N).

  #[local] Existing Instances plus_tangent scalar_tangent.

  Local Notation pb hF := (mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF).

  (** * 1. Pullback of closed and exact forms *)

  Lemma issmoothmform_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsSmoothMForm Uc' phi' psi' Vc' w) : IsSmoothMForm Uc phi psi Vc ((pb hF) w).
  Proof.
    exact (ismanifoldform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w (fst hw),
           issmoothform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w (fst hw) (snd hw)).
  Qed.

  Theorem ismclosed_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (hw : IsSmoothMForm Uc' phi' psi' Vc' w) (cw : IsMClosed Uc' phi' psi' Vc' w)
    : IsMClosed Uc phi psi Vc ((pb hF) w).
  Proof.
    intros hpw hps p X.
    refine (mform_d_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF w (fst hw) (snd hw) hpw hps p X @ _).
    exact (cw (fst hw) (snd hw) (F p) _).
  Qed.

  Theorem ismexact_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (w : manifold_form psi' Vc' k)
    (he : IsMExact Uc' phi' psi' Vc' w) : IsMExact Uc phi psi Vc ((pb hF) w).
  Proof.
    destruct k as [|k].
    - intros p v. exact (he (F p) _).
    - cbn in he. strip_truncations. destruct he as [eta [h e]].
      refine (tr ((pb hF) eta; (issmoothmform_pullback hF eta h; fun p X => _))).
      refine (mform_d_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF eta (fst h) (snd h) _ _ p X @ _).
      exact (e (F p) _).
  Qed.

  (** * 2. The map on classes *)

  Definition mclosed_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (a : mclosed_form Uc' phi' psi' Vc' k)
    : mclosed_form Uc phi psi Vc k
    := ((pb hF) a.1; (issmoothmform_pullback hF a.1 (fst a.2), (ismclosed_pullback hF) a.1 (fst a.2) (snd a.2))).

  Definition mderham_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (k : nat)
    : mderham Uc' phi' psi' Vc' k -> mderham Uc phi psi Vc k
    := Quotient_rec _ _ (fun a => class_of _ (mclosed_pullback hF a))
         (fun a b h => qglue (ismexact_pullback hF (mform_sub psi' Vc' a.1 b.1) h)).

  Example mclosed_pullback_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (a : mclosed_form Uc' phi' psi' Vc' k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : (mclosed_pullback hF a).1 p v = (pb hF) a.1 p v
    := idpath.

  Example mderham_pullback_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) {k : nat} (a : mclosed_form Uc' phi' psi' Vc' k)
    : mderham_pullback hF k (class_of _ a) = class_of _ (mclosed_pullback hF a)
    := idpath.

  (** A constant pulls back to the same constant. *)
  Theorem mderham_pullback_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      (hF : IsSmoothMap psi Vc Uc' phi' F) (c : R)
    : mderham_pullback hF 0 (class_of _ (mclosed_const Uc' phi' psi' Vc' c))
      = class_of _ (mclosed_const Uc phi psi Vc c).
  Proof.
    refine (qglue _). intros p v. change (c - c = 0). cring_paths.
  Qed.

End PullbackMap.

(** * 3. Functoriality *)

Section Functor.

  Context `{PropResizing} {M N P : Type} `{IsTopology M} `{!IsHausdorff M} `{IsTopology N}
    `{!IsHausdorff N} `{IsTopology P} `{!IsHausdorff P} {n m l : nat} {I J L : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) (Uc' : J -> N -> HProp) (phi' : J -> N -> fvec (R := R) m)
    (psi' : J -> fvec (R := R) m -> N) (Vc' : J -> fvec (R := R) m -> HProp)
    (Uc'' : L -> P -> HProp) (phi'' : L -> P -> fvec (R := R) l) (psi'' : L -> fvec (R := R) l -> P)
    (Vc'' : L -> fvec (R := R) l -> HProp).

  (** The identity induces the identity. *)
  Theorem mderham_pullback_idmap `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} (hid : IsSmoothMap psi Vc Uc phi idmap) (k : nat)
    (c : mderham Uc phi psi Vc k)
    : mderham_pullback Uc phi psi Vc Uc phi psi Vc idmap hid k c = c.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    refine (ismexact_ext Uc phi psi Vc _ _ (fun p v => _) (ismexact_zero Uc phi psi Vc)).
    unfold mform_sub.
    change (0 = mform_pullback Uc phi psi Vc Uc phi psi Vc idmap hid a.1 p v - a.1 p v).
    rewrite (mform_pullback_idmap Uc phi psi Vc hid a.1 p v). cring_paths.
  Qed.

  (** Contravariant: [(G ∘ F)* = F* ∘ G*]. *)
  Theorem mderham_pullback_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{AM : !IsSmoothAtlas Uc phi psi Vc} `{AN : !IsSmoothAtlas Uc' phi' psi' Vc'}
      `{AP : !IsSmoothAtlas Uc'' phi'' psi'' Vc''} (F : M -> N) (G : N -> P)
    (hF : IsSmoothMap psi Vc Uc' phi' F) (hG : IsSmoothMap psi' Vc' Uc'' phi'' G)
    (hGF : IsSmoothMap psi Vc Uc'' phi'' (fun x => G (F x))) (k : nat)
    (c : mderham Uc'' phi'' psi'' Vc'' k)
    : mderham_pullback Uc phi psi Vc Uc'' phi'' psi'' Vc'' (fun x => G (F x)) hGF k c
      = mderham_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF k
          (mderham_pullback Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' G hG k c).
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    refine (ismexact_ext Uc phi psi Vc _ _ (fun p v => _) (ismexact_zero Uc phi psi Vc)).
    change (0 = mform_pullback Uc phi psi Vc Uc'' phi'' psi'' Vc'' (fun x => G (F x)) hGF a.1 p v
                - mform_pullback Uc phi psi Vc Uc' phi' psi' Vc' F hF
                    (mform_pullback Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' G hG a.1) p v).
    rewrite (mform_pullback_compose Uc phi psi Vc Uc' phi' psi' Vc' Uc'' phi'' psi'' Vc'' F G
               hF hG hGF a.1 p v).
    cring_paths.
  Qed.

End Functor.
