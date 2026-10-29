(** The category with families of fibrant types in cubical sets. A
    Kan structure on [A] over [Γ], moved along a morphism [(σ, e)] of
    elements of the presheaf of types, is [kan_subst σ A] transported
    along [e : A[σ] = B]; this action is a functor from the elements of
    the types of the presheaf model to sets. Its laws hold because a
    transported composite has, at each point, the value of the
    composite at the same point moved along a path of codes, and paths
    of codes lie in the set [U]. The cwf of fibrant types is then the
    cwf of types with this structure: a type over [Γ] is a presheaf of
    codes with a Kan structure, and terms and comprehension are those of
    the presheaf model.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Definition 5.8, page 10 (the cwf of CCHM fibrations); Bezem, Coquand
    and Huber, "A model of type theory in cubical sets", TYPES 2013
    (LIPIcs 26, 2014), Theorem 4, page 118: [A1 = A] and
    [(Aσ)τ = A(στ)] as types with Kan structures.

    Contents:
    1. Transported composites
    2. The functor of Kan structures
    3. The cwf of fibrant types

    Layer: TypeTheory.
    Dependencies: KanSubst, KanStructure, KanFamily, CwFStructured,
    PresheafCwF, PresheafPiData, PresheafTypes, CubeCofibration,
    CubeSieve, CartesianCube, CwFMorphism, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CwFMorphism CwFStructured CartesianCube CubeSieve
  CubeCofibration PresheafTypes PresheafCwF PresheafPiData KanFamily KanStructure KanSubst.

Section KanCwF.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation PSh := (presheaf_precategory cart_cube).
  Local Notation Ty := (psh_ty U El cart_cube).

  (** * 1. Transported composites *)

  Lemma transport_El_code {D : PreCategory} {B1 B2 : CodePsh U El D} (e : B1 = B2) (d : D)
    (l : cpsh_ob B1 d = cpsh_ob B2 d) (y : El (cpsh_ob B1 d))
    : transport (fun B : CodePsh U El D => El (cpsh_ob B d)) e y = transport El l y.
  Proof. refine (transport_compose El (fun B => cpsh_ob B d) e y @ _). apply transport_El_any. Qed.

  Lemma transport_El_eq {v w : U} (l l' : v = w) {y y' : El v} (q : y = y')
    : transport El l y = transport El l' y'.
  Proof. destruct q. apply transport_El_any. Qed.

  Lemma tube_transport_value {Γ : Psh} {B1 B2 : CodePsh U El (elements Γ)} (e : B1 = B2)
    {n : nat} {x : GenEl (cube (S n))} {φ : DSieve (cube n)} (t : Tube B1 x φ) (m : cart_cube)
    (f : hom m (cube (S n))) (h : ds_holds (ds_pull φ (cube_wk n)) f)
    : (transport (fun B => Tube B x φ) e t).1 m f h
      = transport (fun B : CodePsh U El (elements Γ) => El (cpsh_ob B (m; x m f))) e
          (t.1 m f h).
  Proof. destruct e. reflexivity. Qed.

  Lemma cap_transport_value {Γ : Psh} {B1 B2 : CodePsh U El (elements Γ)} (e : B1 = B2)
    {n : nat} {x : GenEl (cube (S n))} {r : dim_term n} (b : Cap B1 x r) (m : cart_cube)
    (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n r) f)
    : (transport (fun B => Cap B x r) e b).1 m f h
      = transport (fun B : CodePsh U El (elements Γ) => El (cpsh_ob B (m; x m f))) e
          (b.1 m f h).
  Proof. destruct e. reflexivity. Qed.

  Definition pagree_transport {Γ : Psh} {B1 B2 : CodePsh U El (elements Γ)} (e : B1 = B2)
    {n : nat} {x : GenEl (cube (S n))} {r : dim_term n} {φ : DSieve (cube n)}
    {t : Tube B2 x φ} {b : Cap B2 x r} (a : PAgree (A := B2) t b)
    : PAgree (A := B1) (transport (fun B => Tube B x φ) e^ t)
        (transport (fun B => Cap B x r) e^ b).
  Proof. destruct e. exact a. Defined. (* data: an argument of kan_comp *)

  (** The composite of [K] moved along [e : B1 = B2] is [K]'s composite
      at the same point, for the tube and cap moved back. *)
  Lemma kan_transport_value {Γ : Psh} {B1 B2 : CodePsh U El (elements Γ)} (e : B1 = B2)
    (K : KanStr B1) {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube B2 x φ) (b : Cap B2 x r)
    (a : PAgree (A := B2) t b)
    (a' : PAgree (A := B1) (transport (fun B => Tube B x φ) e^ t)
            (transport (fun B => Cap B x r) e^ b))
    (m : cart_cube) (f : hom m (cube (S n))) (p : ds_holds (cap_sieve n r') f)
    : (kan_comp (transport KanStr e K) x xn r r' φ t b a).1 m f p
      = transport (fun B : CodePsh U El (elements Γ) => El (cpsh_ob B (m; x m f))) e
          ((kan_comp K x xn r r' φ _ _ a').1 m f p).
  Proof.
    destruct e.
    exact (ap (fun c => c.1 m f p) (kan_comp_congr K x xn xn r r' φ idpath idpath a a')).
  Qed.

  (** * 2. The functor of Kan structures *)

  Definition kan_psh_mor {a b : elements Ty} (s : hom a b) (K : KanStr a.2) : KanStr b.2
    := transport KanStr s.2 (kan_subst s.1 a.2 K).

  Lemma kan_psh_mor_value {a b : elements Ty} (s : hom a b) (K : KanStr a.2) {n : nat}
    (x : GenEl (cube (S n))) (xn : IsNaturalEl x) (r r' : dim_term n) (φ : DSieve (cube n))
    (t : Tube b.2 x φ) (b0 : Cap b.2 x r) (d : PAgree (A := b.2) t b0)
    (m : cart_cube) (f : hom m (cube (S n))) (p : ds_holds (cap_sieve n r') f)
    : (kan_comp (kan_psh_mor s K) x xn r r' φ t b0 d).1 m f p
      = transport (fun B : CodePsh U El (elements b.1) => El (cpsh_ob B (m; x m f))) s.2
          ((kan_comp K (genel_push s.1 x) (isnaturalel_push s.1 xn) r r' φ
              (pfam_push s.1 a.2 xn (transport (fun B => Tube B x φ) s.2^ t))
              (pfam_push s.1 a.2 xn (transport (fun B => Cap B x r) s.2^ b0))
              (pagree_transport s.2 d)).1 m f p).
  Proof.
    exact (kan_transport_value s.2 (kan_subst s.1 a.2 K) x xn r r' φ t b0 d
             (pagree_transport s.2 d) m f p).
  Qed.

  Lemma kan_psh_id (a : elements Ty) (K : KanStr a.2) : kan_psh_mor (cat_id a) K = K.
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b c m f p.
    refine (kan_psh_mor_value _ K x xn r r' φ t b c m f p @ _).
    unshelve refine (transport_El_code _ _ _ _ @ _); [exact idpath |].
    refine (ap (fun d => d.1 m f p) (kan_comp_congr K x _ xn r r' φ _ _ _ c));
      apply path_pfam; intros m' f' h; cbn [pfam_push pr1].
    - match goal with
      | |- (transport _ ?e _).1 _ _ _ = _ => refine (tube_transport_value e t m' f' h @ _)
      end.
      unshelve refine (transport_El_code _ _ _ _ @ _); [exact idpath | reflexivity].
    - match goal with
      | |- (transport _ ?e _).1 _ _ _ = _ => refine (cap_transport_value e b m' f' h @ _)
      end.
      unshelve refine (transport_El_code _ _ _ _ @ _); [exact idpath | reflexivity].
  Qed.

  Lemma kan_psh_comp {a b c : elements Ty} (s : hom a b) (u : hom b c) (K : KanStr a.2)
    : kan_psh_mor (cat_comp s u) K = kan_psh_mor u (kan_psh_mor s K).
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b0 d m f p.
    rewrite !kan_psh_mor_value.
    rewrite !(transport_compose El (fun B => cpsh_ob B _)). rewrite <- transport_pp.
    apply transport_El_eq.
    refine (ap (fun e => e.1 m f p) (kan_comp_congr K _ _ _ r r' φ _ _ _ _));
      apply path_pfam; intros m' f' h; cbn [pfam_push pr1].
    - rewrite !tube_transport_value. cbn [pfam_push pr1]. rewrite ?tube_transport_value.
      rewrite !(transport_compose El (fun B => cpsh_ob B _)). rewrite <- transport_pp.
      apply transport_El_any.
    - rewrite !cap_transport_value. cbn [pfam_push pr1]. rewrite ?cap_transport_value.
      rewrite !(transport_compose El (fun B => cpsh_ob B _)). rewrite <- transport_pp.
      apply transport_El_any.
  Qed.

  Definition kan_psh : Functor (elements Ty) hset_precategory
    := Build_Functor (elements Ty) hset_precategory (fun a => Build_HSet (KanStr a.2))
         (fun a b s => kan_psh_mor s) (fun a => path_forall _ _ (kan_psh_id a))
         (fun a b c s u => path_forall _ _ (kan_psh_comp s u)).

  (** * 3. The cwf of fibrant types *)

  Definition fib_cwf : CwF PSh := str_cwf (psh_cwf U El cart_cube) kan_psh.

  Example fib_cwf_ty (Γ : PSh)
    : cwf_ty fib_cwf Γ = {A : CodePsh U El (elements Γ) & KanStr A} :> Type
    := idpath.

  (** A substituted fibrant type carries the substituted Kan structure. *)
  Example fib_ty_subst {Γ Δ : PSh} (σ : NatTrans Δ Γ) (A : cwf_ty fib_cwf Γ)
    : (ty_subst (cwf_ty fib_cwf) σ A).2 = kan_subst σ A.1 A.2 := idpath.

  Example fib_cwf_tm (Γ : PSh) (A : cwf_ty fib_cwf Γ)
    : cwf_tm fib_cwf (Γ; A) = cwf_tm (psh_cwf U El cart_cube) (Γ; A.1) := idpath.

  Example fib_proj_ty (Γ : PSh) (A : cwf_ty fib_cwf Γ)
    : cm_ty (str_proj (psh_cwf U El cart_cube) kan_psh) A = A.1 := idpath.

End KanCwF.
