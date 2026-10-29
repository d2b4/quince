(** Kan structures are stable under substitution. Along a natural
    transformation [σ : Δ -> Γ], a line [x] of [Δ] gives the line
    [σ ∘ x] of [Γ], and a family of [A[σ]] over [x] is a family of [A]
    over [σ ∘ x] with the same values: the two naturality conditions
    differ only in the path of points they quantify over, and those
    paths lie in sets. A Kan structure on [A] thus gives one on [A[σ]],
    whose composite is the composite for [A] along [σ ∘ x], with no
    transport. The values of a composite depend only on the values of
    its tube and cap, which is how uniformity carries over.

    Original, following Bezem, Coquand and Huber, "A model of type
    theory in cubical sets", TYPES 2013 (LIPIcs 26, 2014), Theorem 4,
    page 118 (Kan structures are stable under substitution); Orton and
    Pitts, "Axioms for modelling cubical type theory in a topos", LMCS
    14(4:23) (2018), arXiv 1712.04864v4, Definition 5.8, page 10: the
    fibration structure of [(A, α)[γ]] is [α] along [γ ∘ p].

    Contents:
    1. Values of composites
    2. Families along a substitution
    3. The substituted Kan structure

    Layer: TypeTheory.
    Dependencies: KanStructure, KanFamily, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes KanFamily
  KanStructure.

Section KanSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Values of composites *)

  (** A composite depends on its tube and cap, not on the proofs of
      naturality and agreement. *)
  Lemma kan_comp_congr {Γ : Psh} {A : CodePsh U El (elements Γ)} (K : KanStr A) {n : nat}
    (x : GenEl (cube (S n))) (xn xn' : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n))
    {t t' : Tube A x φ} (pt : t = t') {b b' : Cap A x r} (pb : b = b')
    (a : PAgree (A := A) t b) (a' : PAgree (A := A) t' b')
    : kan_comp K x xn r r' φ t b a = kan_comp K x xn' r r' φ t' b' a'.
  Proof. destruct (path_ishprop xn xn'), pt, pb. apply ap. apply path_ishprop. Qed.

  (** * 2. Families along a substitution *)

  Context {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U El (elements Γ)).

  Local Notation Aσ := (psh_ty_mor U El cart_cube σ A).

  (** [σ ∘ x]. *)
  Definition genel_push {c : cart_cube} (x : GenEl (Γ := Δ) c) : GenEl (Γ := Γ) c
    := fun m f => σ m (x m f).

  Example genel_push_value {c : cart_cube} (x : GenEl (Γ := Δ) c) (m : cart_cube)
    (f : hom m c) : genel_push x m f = σ m (x m f) := idpath.

  Lemma isnaturalel_push {c : cart_cube} {x : GenEl (Γ := Δ) c} (xn : IsNaturalEl x)
    : IsNaturalEl (genel_push x).
  Proof. intros m k g f. exact ((ap10 (nt_natural σ g) (x m f))^ @ ap (σ k) (xn m k g f)). Qed.

  Definition pfam_push {c : cart_cube} {x : GenEl (Γ := Δ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam Aσ x S) : PFam A (genel_push x) S.
  Proof.
    exists t.1. intros m k g f f' h h' e q.
    refine (_ @ t.2 m k g f f' h h' (xn m k g f @ ap (x k) q) q).
    exact (ap (fun w => cpsh_mor A (a := (m; σ m (x m f))) (b := (k; σ k (x k f'))) (g; w)
                          (t.1 m f h))
              (path_ishprop _ _)).
  Defined. (* data: the values are those of [t] *)

  Definition pfam_pull {c : cart_cube} {x : GenEl (Γ := Δ) c} {S : DSieve c}
    (t : PFam A (genel_push x) S) : PFam Aσ x S
    := (t.1; fun m k g f f' h h' e q => t.2 m k g f f' h h' _ q).

  Example pfam_push_pull {c : cart_cube} {x : GenEl (Γ := Δ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam Aσ x S) (m : cart_cube) (f : hom m c) (h : ds_holds S f)
    : (pfam_pull (pfam_push xn t)).1 m f h = t.1 m f h := idpath.

  (** * 3. The substituted Kan structure *)

  Definition kan_subst (K : KanStr A) : KanStr Aσ.
  Proof.
    snapply Build_KanStr.
    - intros n x xn r r' φ t b a.
      exact (pfam_pull (kan_comp K (genel_push x) (isnaturalel_push xn) r r' φ
                          (pfam_push xn t) (pfam_push xn b) a)).
    - intros n x xn r r' φ t b a.
      exact (kan_comp_tube K (genel_push x) (isnaturalel_push xn) r r' φ
               (pfam_push xn t) (pfam_push xn b) a).
    - intros n x xn r r' φ t b a.
      exact (kan_comp_cap K (genel_push x) (isnaturalel_push xn) r r' φ
               (pfam_push xn t) (pfam_push xn b) a).
    - intros j n h x xn r r' φ t b a. apply path_pfam. intros m f p.
      refine (ap (fun c => c.1 m f p) _
              @ ap (fun c => c.1 m f p)
                  (kan_comp_uniform K h (genel_push x) (isnaturalel_push xn) r r' φ
                     (pfam_push xn t) (pfam_push xn b) a)).
      apply kan_comp_congr; apply path_pfam; reflexivity.
  Defined. (* data: the substituted composite is computed with *)

  (** The composite for [A[σ]] along [x] is the composite for [A] along
      [σ ∘ x]. *)
  Example kan_subst_value (K : KanStr A) {n : nat} (x : GenEl (cube (S n)))
    (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube Aσ x φ)
    (b : Cap Aσ x r) (a : PAgree (A := Aσ) t b) (m : cart_cube) (f : hom m (cube (S n)))
    (p : ds_holds (cap_sieve n r') f)
    : (kan_comp (kan_subst K) x xn r r' φ t b a).1 m f p
      = (kan_comp K (genel_push x) (isnaturalel_push xn) r r' φ (pfam_push xn t)
           (pfam_push xn b) a).1 m f p
    := idpath.

End KanSubst.

Arguments kan_comp_congr {_ U El Γ A} K {n} x xn xn' r r' φ {t t'} pt {b b'} pb a a'.
Arguments genel_push {_ Γ Δ} σ {c} x m f.
Arguments isnaturalel_push {_ Γ Δ} σ {c x} xn _ _ _ _.
Arguments pfam_push {_ U El Γ Δ} σ A {c x} xn {S} t.
Arguments pfam_pull {_ U El Γ Δ} σ A {c x S} t.
Arguments kan_subst {_ U El Γ Δ} σ A K.
