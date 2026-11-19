(** The partials of a pullback. For [φ] of class [C²] from an open [U]
    into an open [V], with its Jacobian [J x i j = ∂ⱼ φᵢ x], and [w] a
    form of class [C¹] on [V], the pullback [φ* w] is of class [C¹] on
    [U]: its partial along [j] is PullbackExtDeriv's
    [Σₗ ∂ⱼ φₗ · φ* (∂ₗ w) + Σₐ w (φ y) (…, H_j vₐ, …)]
    ([pullback_partials]), which exists by [rpartial_pullback_at] and is
    continuous on [U] ([isformpartialson_pullback]). Continuity comes
    from expanding a form in the standard basis: [θ (f z) (X z)] is a
    finite sum of products of the entries of [X z] with the coefficients
    [θ (f z) (e_g)], so it is continuous at [y] when those are
    ([continuous_at_form_apply]); a coefficient of a form of class [C¹]
    on [U] is continuous on [U] ([continuous_at_form_coeff_on]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem 5.11, p. 70, assumes the cube and the form
    smooth; this file gives the order the proof of Stokes's theorem
    uses, [C²] for the map and [C¹] for the form.

    Contents:
    1. A form applied to a moving family is continuous
    2. The partials of a pullback
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Monoid Ring Update.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import OpenVec OpenSubsets FrechetDerivative
  ContinuityVec ContinuityDet.
From Quince.Tensor Require Import Multilinear MultilinearExpand IteratedPartialsOpen.
From Quince.Differential Require Import Forms FormPartials FormSums Pullback PullbackExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** Two [fsum]s over [R] that differ only in the proof that [R] is a
    commutative monoid are equal. *)
Local Ltac fsum_instance :=
  match goal with |- @fsum _ _ _ ?i _ _ _ = @fsum _ _ _ ?j _ _ _ =>
    assert (pij : i = j) by apply path_ishprop; destruct pij end.

(** * 1. A form applied to a moving family is continuous *)

Section FormApply.

  Context `{Funext}.

  (** [θ (f z) (X z)] is continuous at [y] in an open [U] when [f] maps
      [U] into a set [V] on which [θ] is multilinear, [f] and the
      entries of [X] are continuous at [y], and the coefficients of [θ]
      on the standard basis are continuous at [f y]. *)
  Lemma continuous_at_form_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (theta : form m k)
    (htheta : forall p, V p -> IsMultilinear (R := R) (M := fun _ => fvec (R := R) m) (theta p))
    (f : fvec (R := R) n -> fvec (R := R) m) (hf : MapsInto U V f)
    (X : fvec (R := R) n -> Fin k -> fvec (R := R) m) (y : fvec (R := R) n) (uy : U y)
    (ctheta : forall g : Fin k -> Fin m,
        continuous_at_vec (fun p (_ : Fin 1) => theta p (fun a => fbasis m (g a))) (f y))
    (cf : continuous_at_vec f y)
    (cX : forall a i, continuous_at_vec (fun z (_ : Fin 1) => X z a i) y)
    : continuous_at_vec (fun z (_ : Fin 1) => theta (f z) (X z)) y.
  Proof.
    pose (eb := fun g : Fin k -> Fin m => fun a : Fin k => fbasis m (g a)).
    refine (Trunc_rec _ (oU y uy)). intros [r [pr hr]].
    refine (continuous_at_vec_local
              (fun z (_ : Fin 1) => fsum (fun g : Fin k -> Fin m =>
                 prod_fin k (fun a => X z a (g a)) * theta (f z) (eb g))) _ y r pr _ _).
    - intros h hh. apply path_forall; intros _.
      refine (_ @ (multilinear_expand (R := R) (N := R) (theta (f (y + h)))
                     (IsMultilinear0 := htheta _ (hf _ (hr h hh))) _)^).
      fsum_instance. reflexivity.
    - refine (continuous_at_vec_fsum
                (fun g z (_ : Fin 1) => prod_fin k (fun a => X z a (g a)) * theta (f z) (eb g))
                y _).
      intro g.
      exact (continuous_at_vec_scale (fun z => prod_fin k (fun a => X z a (g a)))
               (fun z (_ : Fin 1) => theta (f z) (eb g)) y
               (continuous_at_vec_prod_fin (fun a z => X z a (g a)) y (fun a => cX a (g a)))
               (continuous_at_vec_compose f (fun p (_ : Fin 1) => theta p (eb g)) y cf
                  (ctheta g))).
  Qed.

  (** A coefficient of a form of class [C¹] on an open [U] is
      continuous at each point of [U]. *)
  Lemma continuous_at_form_coeff_on `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (U : fvec (R := R) n -> HProp)
    (oU : IsOpenVec U) (w : form n k) (P : list (Fin n) -> form n k)
    (hP : IsFormPartialsOn U 1 w P) (u : Fin k -> fvec (R := R) n) (y : fvec (R := R) n)
    (uy : U y)
    : continuous_at_vec (fun z (_ : Fin 1) => w z u) y.
  Proof.
    refine (continuous_of_partials_on U oU (fun z (_ : Fin 1) => w z u)
              (fun z _ l => P [l] z u) _ _ y uy).
    - intros z uz _ l.
      refine (rpartial_eq_on U oU (fun z => P nil z u) _ z uz l _ (fst (fst (hP u))) _).
      exact (snd (fst (hP u)) nil _ z uz l).
    - intros z uz _. exact (snd (hP u) nil _ z uz).
  Qed.

End FormApply.

(** * 2. The partials of a pullback *)

Section PullbackPartials.

  Context `{Funext} {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
    (hphi : MapsInto U V phi) (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R) (w : form m k)
    (Pw : list (Fin m) -> form m k) (hw : IsFormOn V w).

  (** The Jacobian read from the partials of [φ], and [H_j], the
      partials of [u ↦ J · u] along [j], as in PullbackExtDeriv. *)
  Let Jac (x : fvec (R := R) n) : matrix (R := R) m n := fun i j => Pphi i [j] x.

  Let hess (j : Fin n) (x u : fvec (R := R) n) : fvec (R := R) m
    := fun i => sum_fin n (fun c => Pphi i [j, c] x * u c).

  (** The family of partials of [φ* w]: itself at [nil], and the
      partial along [j] at every list [j :: _]. *)
  Definition pullback_partials (u : list (Fin n)) : form n k
    := match u with
       | nil => pullback phi Jac w
       | j :: _ => fun y v =>
           sum_fin m (fun l => Pphi l [j] y * pullback phi Jac (Pw [l]) y v)
           + sum_fin k (fun a => w (phi y)
                                  (update (fun b => matrix_apply (Jac y) (v b)) a (hess j y (v a))))
       end.

  (** The coefficients of [w] and of its partials, and [φ], [J] and
      [H_j], are continuous where they should be. *)
  Local Lemma continuous_w_coeff `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPw : IsFormPartialsOn V 1 w Pw)
      (u : Fin k -> fvec (R := R) m) (p : fvec (R := R) m) (vp : V p)
    : continuous_at_vec (fun q (_ : Fin 1) => w q u) p.
  Proof. exact (continuous_at_form_coeff_on V oV w Pw hPw u p vp). Qed.

  Local Lemma continuous_Pw_coeff `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPw : IsFormPartialsOn V 1 w Pw) (l : Fin m) (u : Fin k -> fvec (R := R) m)
    (p : fvec (R := R) m) (vp : V p)
    : continuous_at_vec (fun q (_ : Fin 1) => Pw [l] q u) p.
  Proof. exact (continuous_at_vec_coord _ p l (snd (hPw u) nil _ p vp)). Qed.

  Local Lemma continuous_phi `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (y : fvec (R := R) n) (uy : U y) : continuous_at_vec phi y.
  Proof.
    refine (continuous_of_partials_on U oU phi Jac _ _ y uy).
    - intros x ux i c.
      refine (rpartial_eq_on U oU (Pphi i nil) _ x ux c _ (fst (fst (hPphi i))) _).
      exact (snd (fst (hPphi i)) nil _ x ux c).
    - intros x ux i. exact (snd (hPphi i) nil _ x ux).
  Qed.

  Local Lemma continuous_Jac_apply `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (y : fvec (R := R) n) (uy : U y) (u : fvec (R := R) n)
    (i : Fin m)
    : continuous_at_vec (fun z (_ : Fin 1) => matrix_apply (Jac z) u i) y.
  Proof.
    refine (continuous_at_vec_sum (fun j z (_ : Fin 1) => Pphi i [j] z * u j) y _).
    intro j.
    exact (continuous_at_vec_scale (fun z => Pphi i [j] z) (fun _ (_ : Fin 1) => u j) y
             (continuous_at_vec_coord _ y j (snd (hPphi i) nil _ y uy))
             (continuous_at_vec_const _ y)).
  Qed.

  Local Lemma continuous_hess `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (y : fvec (R := R) n) (uy : U y) (j : Fin n) (u : fvec (R := R) n)
    (i : Fin m)
    : continuous_at_vec (fun z (_ : Fin 1) => hess j z u i) y.
  Proof.
    refine (continuous_at_vec_sum (fun c z (_ : Fin 1) => Pphi i [j, c] z * u c) y _).
    intro c.
    exact (continuous_at_vec_scale (fun z => Pphi i [j, c] z) (fun _ (_ : Fin 1) => u c) y
             (continuous_at_vec_coord _ y j (snd (hPphi i) [c] (leq_refl _) y uy))
             (continuous_at_vec_const _ y)).
  Qed.

  (** [φ* w] is of class [C¹] on [U], with partials [pullback_partials]. *)
  Theorem isformpartialson_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (hPw : IsFormPartialsOn V 1 w Pw)
    : IsFormPartialsOn U 1 (pullback phi Jac w) pullback_partials.
  Proof.
    intro v. split; [split|].
    - intros y _. reflexivity.
    - intros [| j u] hu y uy i.
      + exact (rpartial_pullback_at U oU V oV phi hphi Pphi w Pw hw hPphi hPw y uy i v).
      + destruct (not_lt_zero_r _ (leq_pred' hu)).
    - intros [| j u] hu y uy; [| destruct (not_lt_zero_r _ (leq_pred' hu))].
      apply continuous_at_vec_of_coords. intro i.
      refine (continuous_at_vec_plus
                (fun z (_ : Fin 1) =>
                   sum_fin m (fun l => Pphi l [i] z * pullback phi Jac (Pw [l]) z v))
                (fun z (_ : Fin 1) =>
                   sum_fin k (fun a => w (phi z) (update (fun b => matrix_apply (Jac z) (v b)) a
                                                    (hess i z (v a)))))
                y _ _).
      + refine (continuous_at_vec_sum _ y _). intro l.
        refine (continuous_at_vec_scale (fun z => Pphi l [i] z)
                  (fun z (_ : Fin 1) => pullback phi Jac (Pw [l]) z v) y
                  (continuous_at_vec_coord _ y i (snd (hPphi l) nil _ y uy)) _).
        refine (continuous_at_form_apply U oU V (Pw [l])
                  (fun p vp => fst (isformon_partials V oV 1 w Pw hw hPw [l] (leq_refl _) p vp))
                  phi hphi (fun z b => matrix_apply (Jac z) (v b)) y uy
                  (fun g => (continuous_Pw_coeff hPw) l _ _ (hphi y uy)) (continuous_phi hPphi y uy) _).
        intros b r. exact (continuous_Jac_apply hPphi y uy (v b) r).
      + refine (continuous_at_vec_sum _ y _). intro a.
        refine (continuous_at_form_apply U oU V w (fun p vp => fst (hw p vp)) phi hphi
                  (fun z => update (fun b => matrix_apply (Jac z) (v b)) a (hess i z (v a))) y uy
                  (fun g => (continuous_w_coeff hPw) _ _ (hphi y uy)) (continuous_phi hPphi y uy) _).
        intros b r. destruct (dec_paths a b) as [p | np].
        * destruct p.
          refine (transport (fun F => continuous_at_vec F y) _ (continuous_hess hPphi y uy i (v a) r)).
          apply path_forall; intro z. apply path_forall; intros _.
          exact (ap10 (update_same (fun _ => fvec (R := R) m) _ a _) r)^.
        * refine (transport (fun F => continuous_at_vec F y) _
                    (continuous_Jac_apply hPphi y uy (v b) r)).
          apply path_forall; intro z. apply path_forall; intros _.
          exact (ap10 (update_other (fun _ => fvec (R := R) m) _ a b _ np) r)^.
  Qed.

End PullbackPartials.

(** * 3. Examples *)

(** At [nil] the family is the pullback itself. *)
Example pullback_partials_nil {n m k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
  (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R) (w : form m k)
  (Pw : list (Fin m) -> form m k)
  : pullback_partials phi Pphi w Pw nil = pullback phi (fun x i j => Pphi i [j] x) w.
Proof. reflexivity. Qed.
