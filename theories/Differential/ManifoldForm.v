(** Differential forms on a manifold. A [k]-form is a field of maps on
    [k]-tuples of tangent vectors ([manifold_form]), alternating and
    multilinear at each point ([IsManifoldForm]). Sums, multiples by a
    constant and by a function ([mform_mult]) and the wedge
    ([mform_wedge]) are taken at each point, and the wedge is graded
    commutative and associative. A function is a [0]-form and a smooth
    function has its differential ([mform_differential]), a [1]-form,
    which at each point is the covector of Differential/Cotangent. The
    pullback is in Differential/ManifoldFormPullback; the smooth
    dependence on the point is read in charts, in a later file.

    Original, over [Tensor/Wedge]. Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 9.4 (p. 117); Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017),
    Definition 7.16 (p. 99).

    Contents:
    1. Forms
    2. Sums and multiples
    3. The wedge
    4. Functions and differentials

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Update CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space.
From Quince.Tensor Require Import Multilinear Alternating Wedge WedgeComm WedgeAssoc.
From Quince.Differential Require Import Atlas Tangent Cotangent.

Local Open Scope hierarchy_scope.

Section ManifoldForm.

  #[local] Existing Instances plus_tangent scalar_tangent.

  (** * 1. Forms *)

  Definition manifold_form `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (k : nat) : Type
    := forall p : M, (Fin k -> tangent_space psi Vc p) -> R.

  Definition IsManifoldForm `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) {k : nat} (w : manifold_form psi Vc k) : Type
    := forall p, prod (IsMultilinear (R := R) (M := fun _ => tangent_space psi Vc p) (w p))
                      (IsAlternating (w p)).

  (** * 2. Sums and multiples *)

  Definition mform_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k : nat} (a b : manifold_form psi Vc k) : manifold_form psi Vc k
    := fun p v => a p v + b p v.

  (** The multiple by a function; a constant is the constant function. *)
  Definition mform_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k : nat} (f : M -> R) (a : manifold_form psi Vc k) : manifold_form psi Vc k
    := fun p v => f p * a p v.

  Example mform_plus_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) {k : nat} (a b : manifold_form psi Vc k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : mform_plus psi Vc a b p v = a p v + b p v
    := idpath.

  Example mform_mult_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k : nat} (f : M -> R) (a : manifold_form psi Vc k) (p : M)
    (v : Fin k -> tangent_space psi Vc p)
    : mform_mult psi Vc f a p v = f p * a p v
    := idpath.

  Lemma ismanifoldform_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k : nat} (a b : manifold_form psi Vc k) (ha : IsManifoldForm psi Vc a)
    (hb : IsManifoldForm psi Vc b) : IsManifoldForm psi Vc (mform_plus psi Vc a b).
  Proof.
    intro p. destruct (ha p) as [ma aa], (hb p) as [mb ab]. split.
    - constructor.
      + intros v i x y.
        refine (ap011 plus (multilinear_plus (f := a p) v i x y)
                  (multilinear_plus (f := b p) v i x y) @ _).
        unfold mform_plus. cring_paths.
      + intros v i r x.
        refine (ap011 plus (multilinear_scalar (f := a p) v i r x)
                  (multilinear_scalar (f := b p) v i r x) @ _).
        change (r * a p (update v i x) + r * b p (update v i x)
                = r * (a p (update v i x) + b p (update v i x))).
        cring_paths.
    - intros v x y q e. unfold mform_plus.
      rewrite (alternating_eq (a p) v x y q e), (alternating_eq (b p) v x y q e). cring_paths.
  Qed.

  Lemma ismanifoldform_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) {k : nat} (f : M -> R) (a : manifold_form psi Vc k)
    (ha : IsManifoldForm psi Vc a) : IsManifoldForm psi Vc (mform_mult psi Vc f a).
  Proof.
    intro p. destruct (ha p) as [ma aa]. split.
    - constructor.
      + intros v i x y.
        refine (ap (mult (f p)) (multilinear_plus (f := a p) v i x y) @ _).
        unfold mform_mult. cring_paths.
      + intros v i r x.
        refine (ap (mult (f p)) (multilinear_scalar (f := a p) v i r x) @ _).
        change (f p * (r * a p (update v i x)) = r * (f p * a p (update v i x))).
        cring_paths.
    - intros v x y q e. unfold mform_mult.
      rewrite (alternating_eq (a p) v x y q e). cring_paths.
  Qed.

  (** * 3. The wedge *)

  Definition mform_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    : manifold_form psi Vc (l + k)%nat
    := fun p => wedge_alt (a p) (b p).

  Example mform_wedge_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l) (p : M)
    (v : Fin (l + k)%nat -> tangent_space psi Vc p)
    : mform_wedge psi Vc a b p v = wedge_alt (a p) (b p) v
    := idpath.

  Lemma ismanifoldform_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (ha : IsManifoldForm psi Vc a) (hb : IsManifoldForm psi Vc b) : IsManifoldForm psi Vc (mform_wedge psi Vc a b).
  Proof.
    intro p. destruct (ha p) as [ma _], (hb p) as [mb _]. split.
    - exact (ismultilinear_wedge_alt (a p) (b p)).
    - exact (isalternating_wedge_alt (a p) (b p)).
  Qed.

  Theorem mform_wedge_comm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k l : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l) (p : M)
    (v : Fin (l + k)%nat -> tangent_space psi Vc p)
    : mform_wedge psi Vc b a p (fun i => v (transport Fin (nat_add_comm k l) i))
      = pow (- 1) (k * l)%nat * (mform_wedge psi Vc) a b p v.
  Proof. exact (wedge_alt_comm (a p) (b p) v). Qed.

  Theorem mform_wedge_assoc `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      {k l m : nat} (a : manifold_form psi Vc k) (b : manifold_form psi Vc l)
    (c : manifold_form psi Vc m) (p : M) (v : Fin (m + (l + k))%nat -> tangent_space psi Vc p)
    : mform_wedge psi Vc a (mform_wedge psi Vc b c) p (fun i => v (transport Fin (nat_add_assoc m l k)^ i))
      = (mform_wedge psi Vc) (mform_wedge psi Vc a b) c p v.
  Proof. exact (wedge_alt_assoc (a p) (b p) (c p) v). Qed.

  (** * 4. Functions and differentials *)

  (** A function is a [0]-form: the only tuple is empty. *)
  Definition mform_function `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (f : M -> R) : manifold_form psi Vc 0 := fun p _ => f p.

  Example mform_function_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      (f : M -> R) (p : M) (v : Fin 0 -> tangent_space psi Vc p)
    : mform_function psi Vc f p v = f p
    := idpath.

  Lemma ismanifoldform_function `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      (f : M -> R) : IsManifoldForm psi Vc (mform_function psi Vc f).
  Proof.
    intro p. split.
    - constructor; intros v [].
    - intros v [].
  Qed.

  (** [df_p(X) = X f]. *)
  Definition mform_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (f : smooth_function psi Vc) : manifold_form psi Vc 1
    := fun p v => (v fin_zero).1 f.

  Example mform_differential_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (f : smooth_function psi Vc) (p : M)
    (v : Fin 1 -> tangent_space psi Vc p)
    : mform_differential psi Vc f p v = (v fin_zero).1 f
    := idpath.

  Lemma ismanifoldform_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (f : smooth_function psi Vc)
    : IsManifoldForm psi Vc (mform_differential psi Vc f).
  Proof.
    intro p. split.
    - constructor.
      + intros v [[] | []] x y. unfold mform_differential.
        rewrite !update_fin_one. reflexivity.
      + intros v [[] | []] r x. unfold mform_differential.
        rewrite !update_fin_one. reflexivity.
    - intros v [[] | []] [[] | []] nab. destruct (nab idpath).
  Qed.

  (** A [1]-form at a point is a covector, and [df] gives Cotangent's. *)
  Definition mform_covector `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      (w : manifold_form psi Vc 1) (hw : IsManifoldForm psi Vc w) (p : M)
    : cotangent_space psi Vc p.
  Proof.
    exists (fun X => w p (fun _ => X)). destruct (hw p) as [mw _].
    assert (q : forall X Z : tangent_space psi Vc p,
               w p (update (fun _ => X) fin_zero Z) = w p (fun _ => Z)).
    { intros X Z. refine (ap (w p) (path_forall _ _ _)). intros [[] | []].
      exact (update_same (fun _ => tangent_space psi Vc p) (fun _ => X) fin_zero Z). }
    split.
    - intros X Y.
      exact ((q X (tangent_plus psi Vc p X Y))^
             @ multilinear_plus (f := w p) (fun _ => X) fin_zero X Y
             @ ap011 plus (q X X) (q X Y)).
    - intros c X.
      exact ((q X (tangent_scale psi Vc p c X))^
             @ multilinear_scalar (f := w p) (fun _ => X) fin_zero c X
             @ ap (mult c) (q X X)).
  Defined. (* computes: the Example mform_covector_at *)

  Example mform_covector_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp)
      (w : manifold_form psi Vc 1) (hw : IsManifoldForm psi Vc w) (p : M)
    (X : tangent_space psi Vc p)
    : (mform_covector psi Vc w hw p).1 X = w p (fun _ => X)
    := idpath.

  Lemma mform_covector_differential `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {M : Type} {n : nat} {I : Type} (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) (f : smooth_function psi Vc) (p : M)
    (X : tangent_space psi Vc p)
    : (mform_covector psi Vc _ (ismanifoldform_differential psi Vc f) p).1 X = (differential psi Vc p f).1 X.
  Proof. reflexivity. Qed.

End ManifoldForm.
