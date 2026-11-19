(** The map a smooth map induces on de Rham cohomology. A smooth [φ : U → V]
    pulls smooth, closed and exact forms back to forms of the same kind
    ([pullback_smooth], [pullback_closed], [pullback_exact]), so it induces a map
    [derham V k → derham U k] ([derham_pullback]), which depends on [φ] only on
    [U] ([derham_pullback_ext]), is the identity for the identity
    ([derham_pullback_id]) and is contravariant ([derham_pullback_compose]).

    Original, over [Differential/DeRham], [ChartExtDeriv] and [SmoothForm].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 11.1
    (p. 131), the map [f*], here a map of sets in each degree, where Michor's is a
    homomorphism of algebras.

    Contents:
    1. The induced map
    2. The map on classes

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing MatrixTranspose.
From Quince.Analysis Require Import Derivatives OpenVec OpenSubsets PartialIncrement.
From Quince.Differential Require Import CkOn SmoothOn SmoothSum ChartJacobian Forms
  FormPartials Pullback ChartExtDeriv SmoothForm ClosedForms DeRham.

Local Open Scope hierarchy_scope.

(** * 1. The induced map *)

Section PullbackMap.

  Lemma issmoothon_jacobian `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (phi : fvec (R := R) n -> fvec (R := R) m) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      (l : Fin m) (j : Fin n) : IsSmoothOn U (fun y => J y l j).
  Proof.
    exact (issmoothon_partial U oU _ (sphi l) (fun j' y => J y l j')
             (fun y uy j' => hJ y uy l j') j).
  Qed.

  Theorem pullback_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (w : form m k) (hw : IsSmoothFormOn V w)
    : IsSmoothFormOn U (pullback phi J w).
  Proof.
    refine (isformon_pullback U V phi J hphi w (fst hw), fun v => _).
    unfold pullback.
    refine (issmoothon_form_family U oU V oV phi hphi sphi w (fst hw) (fun g => snd hw _) _ _).
    intros a b. refine (issmoothon_sum_fin U oU _ _). intro l.
    exact (issmoothon_mult U oU _ _ (issmoothon_jacobian U oU phi sphi J hJ b l) (issmoothon_const U oU _)).
  Qed.

  Theorem pullback_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (w : form m k) (hw : IsSmoothFormOn V w) (cw : IsClosedOn V w)
    : IsClosedOn U (pullback phi J w).
  Proof.
    intros D hD y uy.
    refine (ext_deriv_of_pullback_on U oU V oV phi hphi sphi J hJ w (fst hw)
              (form_family V oV w (snd hw)) (isformpartialson_form_family V oV w (snd hw) 1)
              (pullback phi J w) (fun _ _ _ => idpath) D y uy (fun v j => hD y uy v j) @ _).
    apply path_forall; intro v. unfold pullback.
    exact (ap10 (cw _ (isformderivon_form_family V oV w hw) (phi y) (hphi y uy)) _).
  Qed.

  Theorem pullback_exact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (w : form m k) (he : IsExactOn V w)
    : IsExactOn U (pullback phi J w).
  Proof.
    destruct k as [|k].
    - intros x ux. apply path_forall; intro v. exact (ap10 (he (phi x) (hphi x ux)) _).
    - cbn in *. refine (Trunc_functor (-1) _ he). intros [eta [heta e]].
      refine (pullback phi J eta; (pullback_smooth U oU V oV phi hphi sphi J hJ eta heta, fun D hD x ux => _)).
      refine (ext_deriv_of_pullback_on U oU V oV phi hphi sphi J hJ eta (fst heta)
                (form_family V oV eta (snd heta))
                (isformpartialson_form_family V oV eta (snd heta) 1)
                (pullback phi J eta) (fun _ _ _ => idpath) D x ux (fun v j => hD x ux v j) @ _).
      apply path_forall; intro v. unfold pullback.
      exact (ap10 (e _ (isformderivon_form_family V oV eta heta) (phi x) (hphi x ux)) _).
  Qed.

  Definition closed_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (a : closed_form V k) : closed_form U k
    := (pullback phi J a.1; (pullback_smooth U oU V oV phi hphi sphi J hJ a.1 (fst a.2), (pullback_closed U oU V oV phi hphi sphi J hJ) a.1 (fst a.2) (snd a.2))).

  Definition derham_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      (k : nat) : derham V k -> derham U k
    := Quotient_rec _ _ (fun a => class_of _ (closed_pullback U oU V oV phi hphi sphi J hJ a))
         (fun a b h => qglue (pullback_exact U oU V oV phi hphi sphi J hJ (form_sub a.1 b.1) h)).

  Example closed_pullback_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (a : closed_form V k) (x : fvec (R := R) n)
    (v : Fin k -> fvec (R := R) n)
    : (closed_pullback U oU V oV phi hphi sphi J hJ a).1 x v = a.1 (phi x) (fun i => matrix_apply (J x) (v i))
    := idpath.

  Example derham_pullback_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
      (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
      (J : fvec (R := R) n -> matrix (R := R) m n)
      (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
      {k : nat} (a : closed_form V k)
    : derham_pullback U oU V oV phi hphi sphi J hJ k (class_of _ a) = class_of _ (closed_pullback U oU V oV phi hphi sphi J hJ a)
    := idpath.

End PullbackMap.

(** * 2. The map on classes *)

Section Classes.

  (** The induced map depends on the map only on [U]: the Jacobians then agree
      there as well. *)
  Theorem derham_pullback_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V)
      (phi phi' : fvec (R := R) n -> fvec (R := R) m)
    (hphi : MapsInto U V phi) (hphi' : MapsInto U V phi')
    (sphi : IsSmoothMapOn U phi) (sphi' : IsSmoothMapOn U phi')
    (J J' : fvec (R := R) n -> matrix (R := R) m n)
    (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
    (hJ' : forall y, U y -> forall l j, rpartial (fun z => phi' z l) y j (J' y l j))
    (e : forall y, U y -> phi y = phi' y) (k : nat) (c : derham V k)
    : derham_pullback U oU V oV phi hphi sphi J hJ k c
      = derham_pullback U oU V oV phi' hphi' sphi' J' hJ' k c.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    refine (isexacton_ext U _ _ (fun y v uy => _) (isexacton_zero U oU)).
    assert (eJ : J y = J' y).
    { apply path_forall; intro l. apply path_forall; intro j.
      exact (rpartial_unique_on U oU _ _ y uy j _ _ (fun z uz => ap10 (e z uz) l)
               (hJ y uy l j) (hJ' y uy l j)). }
    change (0 = a.1 (phi y) (fun i => matrix_apply (J y) (v i))
                - a.1 (phi' y) (fun i => matrix_apply (J' y) (v i))).
    rewrite (e y uy), eJ. cring_paths.
  Qed.

End Classes.

Section Functor.

  (** The identity induces the identity. *)
  Theorem derham_pullback_id `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (hi : MapsInto U U (fun y => y)) (si : IsSmoothMapOn U (fun y => y))
    (J : fvec (R := R) n -> matrix (R := R) n n)
    (hJ : forall y, U y -> forall l j, rpartial (fun z => z l) y j (J y l j))
    (k : nat) (c : derham U k)
    : derham_pullback U oU U oU (fun y => y) hi si J hJ k c = c.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    refine (isexacton_ext U _ _ (fun y v uy => _) (isexacton_zero U oU)).
    assert (eJ : J y = identity_matrix n).
    { apply path_forall; intro l. apply path_forall; intro j.
      exact (uniqueness_limite _ _ _ _ (hJ y uy l j) (rpartial_coord l y j)
             @ kronecker_symm n j l). }
    change (0 = a.1 y (fun i => matrix_apply (J y) (v i)) - a.1 y v).
    rewrite eJ.
    rewrite (path_forall _ _ (fun i => matrix_apply_identity (v i))). cring_paths.
  Qed.

  (** Contravariant: for any Jacobian of the composite, by the chain rule. *)
  Theorem derham_pullback_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m p : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (W : fvec (R := R) p -> HProp)
      (oW : IsOpenVec W) (phi : fvec (R := R) n -> fvec (R := R) m)
    (hphi : MapsInto U V phi) (sphi : IsSmoothMapOn U phi)
    (J : fvec (R := R) n -> matrix (R := R) m n)
    (hJ : forall y, U y -> forall l j, rpartial (fun z => phi z l) y j (J y l j))
    (psi : fvec (R := R) m -> fvec (R := R) p)
    (hpsi : MapsInto V W psi) (spsi : IsSmoothMapOn V psi)
    (L : fvec (R := R) m -> matrix (R := R) p m)
    (hL : forall y, V y -> forall l j, rpartial (fun z => psi z l) y j (L y l j))
    (hc : MapsInto U W (fun y => psi (phi y))) (sc : IsSmoothMapOn U (fun y => psi (phi y)))
    (Jc : fvec (R := R) n -> matrix (R := R) p n)
    (hJc : forall y, U y -> forall l j, rpartial (fun z => psi (phi z) l) y j (Jc y l j))
    (k : nat) (c : derham W k)
    : derham_pullback U oU V oV phi hphi sphi J hJ k (derham_pullback V oV W oW psi hpsi spsi L hL k c)
      = derham_pullback U oU W oW (fun y => psi (phi y)) hc sc Jc hJc k c.
  Proof.
    revert c. refine (Quotient_ind_hprop _ _ _). intro a. refine (qglue _).
    refine (isexacton_ext U _ _ (fun y v uy => _) (isexacton_zero U oU)).
    assert (eJ : matrix_mult (L (phi y)) (J y) = Jc y).
    { apply path_forall; intro l. apply path_forall; intro j.
      exact (rpartial_compose_value U oU V oV phi (fun z => psi z l) hphi sphi (spsi l) y uy j
               (L (phi y) l) (hL (phi y) (hphi y uy) l) (fun i => J y i j)
               (fun i => hJ y uy i j) (Jc y l j) (hJc y uy l j))^. }
    change (0 = pullback phi J (pullback psi L a.1) y v - pullback (fun z => psi (phi z)) Jc a.1 y v).
    rewrite (pullback_compose phi J psi L a.1). unfold pullback. rewrite eJ. cring_paths.
  Qed.

End Functor.
