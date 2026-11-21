(** The Lie bracket of vector fields on a manifold: for derivations [X] and [Y] of the algebra
    of smooth functions, [f ↦ X(Y f) − Y(X f)] is again one ([vector_field_bracket]), and the
    bracket is antisymmetric ([vector_field_bracket_antisym]), satisfies the Jacobi identity
    in the form [[X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]]] ([vector_field_bracket_jacobi]), and
    [[f X, Y] = f [X, Y] − (Y f) X], [[X, f Y] = f [X, Y] + (X f) Y]
    ([vector_field_bracket_mult_l], [vector_field_bracket_mult_r]).

    A field applied to a smooth function that is, point by point, a linear combination or a
    product of two others is the same combination of its values, or Leibniz's rule
    ([vector_field_lin], [vector_field_leibniz]): the smoothness proof inside the function
    does not matter. Each law is then an identity of commutative rings at each point.

    Written here, following P. W. Michor, *Topics in Differential Geometry* (AMS, Graduate
    Studies in Mathematics 93, 2008), the author's PDF, 3.4, pp. 22–23: the bracket as the
    commutator of derivations and the Theorem's four properties, whose proof Michor leaves as a
    check on the commutator [X ∘ Y − Y ∘ X] of derivations of [C^∞(M)].

    Contents:
    1. Fields on pointwise combinations
    2. The bracket
    3. The four laws
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Topology Require Import Space.
From Quince.Differential Require Import Atlas Tangent VectorField.

Local Open Scope hierarchy_scope.

Section LieBracket.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}
    {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  Local Notation SF := (smooth_function psi Vc).
  Local Notation VF := (vector_field psi Vc).

  (** * 1. Fields on pointwise combinations *)

  Lemma issmoothfunction_sub (f g : M -> R) (hf : IsSmoothFunction psi Vc f)
      (hg : IsSmoothFunction psi Vc g)
    : IsSmoothFunction psi Vc (fun x => f x - g x).
  Proof.
    refine (transport (IsSmoothFunction psi Vc) (path_forall _ _ (fun z => _))
              (issmoothfunction_plus Uc phi psi Vc _ _ hf
                 (issmoothfunction_mult Uc phi psi Vc _ _
                    (issmoothfunction_const Uc phi psi Vc (-1)) hg))).
    cbn. cring_paths.
  Qed.

  (** [X h = a X f + b X g] when [h = a f + b g] at every point. *)
  Lemma vector_field_lin (X : VF) (h f g : SF) (a b : R)
      (e : forall x, h.1 x = a * f.1 x + b * g.1 x) (x : M)
    : (X.1 h).1 x = a * (X.1 f).1 x + b * (X.1 g).1 x.
  Proof.
    pose (hfg := transport (IsSmoothFunction psi Vc) (path_forall _ _ e) h.2).
    assert (p : h = ((fun x => a * f.1 x + b * g.1 x); hfg))
      by exact (path_smooth_function psi Vc h ((fun x => a * f.1 x + b * g.1 x); hfg) e).
    rewrite p. exact (fst X.2 f g a b hfg x).
  Qed.

  Lemma vector_field_sub (X : VF) (h f g : SF) (e : forall x, h.1 x = f.1 x - g.1 x) (x : M)
    : (X.1 h).1 x = (X.1 f).1 x - (X.1 g).1 x.
  Proof.
    assert (e' : forall y, h.1 y = 1 * f.1 y + - 1 * g.1 y)
      by (intro y; rewrite (e y); cring_paths).
    rewrite (vector_field_lin X h f g 1 (- 1) e' x). cring_paths.
  Qed.

  (** Leibniz's rule, when [h = f g] at every point. *)
  Lemma vector_field_leibniz (X : VF) (h f g : SF) (e : forall x, h.1 x = f.1 x * g.1 x) (x : M)
    : (X.1 h).1 x = f.1 x * (X.1 g).1 x + g.1 x * (X.1 f).1 x.
  Proof.
    pose (hfg := transport (IsSmoothFunction psi Vc) (path_forall _ _ e) h.2).
    assert (p : h = ((fun x => f.1 x * g.1 x); hfg))
      by exact (path_smooth_function psi Vc h ((fun x => f.1 x * g.1 x); hfg) e).
    rewrite p. exact (snd X.2 f g hfg x).
  Qed.

  (** * 2. The bracket *)

  (** [[X, Y] f = X (Y f) − Y (X f)]. *)
  Definition vector_field_bracket_fun (X Y : VF) (f : SF) : SF
    := (fun x => (X.1 (Y.1 f)).1 x - (Y.1 (X.1 f)).1 x;
        issmoothfunction_sub _ _ (X.1 (Y.1 f)).2 (Y.1 (X.1 f)).2).

  (** The product of two smooth functions, as one. *)
  Local Definition smul (f g : SF) : SF
    := (fun x => f.1 x * g.1 x; issmoothfunction_mult Uc phi psi Vc _ _ f.2 g.2).

  (** [X (Y (f g)) = f X(Y g) + (Y g)(X f) + g X(Y f) + (Y f)(X g)]. *)
  Lemma vector_field_leibniz2 (X Y : VF) (f g h : SF) (e : forall x, h.1 x = f.1 x * g.1 x)
      (x : M)
    : (X.1 (Y.1 h)).1 x
      = f.1 x * (X.1 (Y.1 g)).1 x + (Y.1 g).1 x * (X.1 f).1 x
        + (g.1 x * (X.1 (Y.1 f)).1 x + (Y.1 f).1 x * (X.1 g).1 x).
  Proof.
    assert (e' : forall y, (Y.1 h).1 y
                           = 1 * (smul f (Y.1 g)).1 y + 1 * (smul g (Y.1 f)).1 y)
      by (intro y; rewrite (vector_field_leibniz Y h f g e y); cbn; cring_paths).
    rewrite (vector_field_lin X (Y.1 h) (smul f (Y.1 g)) (smul g (Y.1 f)) 1 1 e' x).
    rewrite (vector_field_leibniz X (smul f (Y.1 g)) f (Y.1 g) (fun _ => idpath) x),
      (vector_field_leibniz X (smul g (Y.1 f)) g (Y.1 f) (fun _ => idpath) x).
    cring_paths.
  Qed.

  Lemma isvectorfield_vector_field_bracket (X Y : VF)
    : IsVectorField psi Vc (vector_field_bracket_fun X Y).
  Proof.
    split.
    - intros f g a b hfg x. cbn.
      set (h := ((fun x => a * f.1 x + b * g.1 x); hfg) : SF).
      rewrite (vector_field_lin X (Y.1 h) (Y.1 f) (Y.1 g) a b
                 (vector_field_lin Y h f g a b (fun _ => idpath)) x),
        (vector_field_lin Y (X.1 h) (X.1 f) (X.1 g) a b
           (vector_field_lin X h f g a b (fun _ => idpath)) x).
      cring_paths.
    - intros f g hfg x. cbn.
      set (h := ((fun x => f.1 x * g.1 x); hfg) : SF).
      rewrite (vector_field_leibniz2 X Y f g h (fun _ => idpath) x),
        (vector_field_leibniz2 Y X f g h (fun _ => idpath) x).
      cring_paths.
  Qed.

  Definition vector_field_bracket (X Y : VF) : VF
    := (vector_field_bracket_fun X Y; isvectorfield_vector_field_bracket X Y).

  (** * 3. The four laws *)

  Theorem vector_field_bracket_antisym (X Y : VF)
    : vector_field_bracket X Y = vector_field_neg Uc phi psi Vc (vector_field_bracket Y X).
  Proof. apply path_vector_field. intros f x. cbn. cring_paths. Qed.

  (** The Jacobi identity, in Michor's form. *)
  Theorem vector_field_bracket_jacobi (X Y Z : VF)
    : vector_field_bracket X (vector_field_bracket Y Z)
      = vector_field_plus Uc phi psi Vc (vector_field_bracket (vector_field_bracket X Y) Z)
          (vector_field_bracket Y (vector_field_bracket X Z)).
  Proof.
    apply path_vector_field. intros f x. cbn.
    rewrite (vector_field_sub X (vector_field_bracket_fun Y Z f) _ _ (fun _ => idpath) x),
      (vector_field_sub Z (vector_field_bracket_fun X Y f) _ _ (fun _ => idpath) x),
      (vector_field_sub Y (vector_field_bracket_fun X Z f) _ _ (fun _ => idpath) x).
    cring_paths.
  Qed.

  Theorem vector_field_bracket_mult_l (h : SF) (X Y : VF)
    : vector_field_bracket (vector_field_mult Uc phi psi Vc h X) Y
      = vector_field_plus Uc phi psi Vc
          (vector_field_mult Uc phi psi Vc h (vector_field_bracket X Y))
          (vector_field_neg Uc phi psi Vc (vector_field_mult Uc phi psi Vc (Y.1 h) X)).
  Proof.
    apply path_vector_field. intros f x. cbn.
    rewrite (vector_field_leibniz Y (smul h (X.1 f)) h (X.1 f) (fun _ => idpath) x).
    cring_paths.
  Qed.

  Theorem vector_field_bracket_mult_r (h : SF) (X Y : VF)
    : vector_field_bracket X (vector_field_mult Uc phi psi Vc h Y)
      = vector_field_plus Uc phi psi Vc
          (vector_field_mult Uc phi psi Vc h (vector_field_bracket X Y))
          (vector_field_mult Uc phi psi Vc (X.1 h) Y).
  Proof.
    apply path_vector_field. intros f x. cbn.
    rewrite (vector_field_leibniz X (smul h (Y.1 f)) h (Y.1 f) (fun _ => idpath) x).
    cring_paths.
  Qed.

  (** * 4. Examples *)

  Example vector_field_bracket_apply (X Y : VF) (f : SF) (x : M)
    : ((vector_field_bracket X Y).1 f).1 x = (X.1 (Y.1 f)).1 x - (Y.1 (X.1 f)).1 x
    := idpath.

  (** A field commutes with the zero field. *)
  Example vector_field_bracket_zero_r (X : VF) (f : SF) (x : M)
    : ((vector_field_bracket X (vector_field_zero Uc phi psi Vc)).1 f).1 x = 0.
  Proof.
    change ((X.1 (smooth_const Uc phi psi Vc 0)).1 x - 0 = 0).
    rewrite (vector_field_const Uc phi psi Vc X 0 x). cring_paths.
  Qed.

  (** A field commutes with itself. *)
  Example vector_field_bracket_self (X : VF) (f : SF) (x : M)
    : ((vector_field_bracket X X).1 f).1 x = 0.
  Proof. cbn. cring_paths. Qed.

End LieBracket.
