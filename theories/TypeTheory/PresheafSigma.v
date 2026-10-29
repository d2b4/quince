(** Σ-types in the presheaf model of dependent type theory: the type
    former. Over a universe [(U, El)] of sets with codes [σ(u, b)] for
    families [b : El u -> U], decoded as the pairs
    [{x : El u & El (b x)}], the type [Σ(A, B)] in a presheaf [Γ] has
    the code [σ(A (I, γ), x ↦ B (I, (γ, x)))] at each element [(I, γ)]
    of [Γ], and acts along [f] on both components,
    [(x, y) ↦ (A f x, B (f, x) y)]. It is stable under substitution,
    with the weakening [(δ, x) ↦ (s δ, x)] first and then the general
    [s⁺].

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 4.2 (page 46): the
    presheaf model has Σ-types, defined pointwise. The codes enter as
    hypotheses on the universe, as in [CwFFamiliesSigma].

    Contents:
    1. The fibres and their action
    2. The presheaf of codes
    3. Stability under substitution

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafLift; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms PresheafCwF
  PresheafLift.

Section PresheafSigma.

  Context `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)}).

  Local Notation PSh := (presheaf_precategory K).
  Local Notation Psh := (Functor (opposite K) hset_precategory).
  Local Notation M := (psh_cwf U El K).

  (** * 1. The fibres and their action *)

  Section Fibres.

    Context {Γ : Psh} (A : CodePsh U El (elements Γ))
      (B : CodePsh U El (elements (psh_ext U El K Γ A))).

    Definition psh_sig_fib (a : elements Γ) : Type
      := {x : El (cpsh_ob A a) & El (cpsh_ob B (psh_ext_el U El K A a x))}.

    (** [(x, y) ↦ (A f x, B (f, x) y)]. *)
    Definition psh_sig_act {a b : elements Γ} (f : hom a b) (z : psh_sig_fib a)
      : psh_sig_fib b
      := (cpsh_mor A f z.1; cpsh_mor B (psh_lift U El K A f z.1) z.2).

    Example psh_sig_act_fst {a b : elements Γ} (f : hom a b) (z : psh_sig_fib a)
      : (psh_sig_act f z).1 = cpsh_mor A f z.1 := idpath.

    Lemma psh_sig_act_id (a : elements Γ) (z : psh_sig_fib a)
      : psh_sig_act (cat_id a) z = z.
    Proof.
      snapply path_sigma; [exact (cpsh_id A a z.1) |].
      refine (cpsh_mor_ext_transport U El K B (psh_lift U El K A (cat_id a) z.1) (cat_id _) _
                idpath _ z.2 @ _); [reflexivity |].
      exact (cpsh_id B _ _).
    Qed.

    Lemma psh_sig_act_comp {a b c : elements Γ} (f : hom a b) (g : hom b c)
      (z : psh_sig_fib a)
      : psh_sig_act (cat_comp f g) z = psh_sig_act g (psh_sig_act f z).
    Proof.
      snapply path_sigma; [exact (cpsh_comp A f g z.1) |].
      refine (cpsh_mor_ext_transport U El K B (psh_lift U El K A (cat_comp f g) z.1)
                (cat_comp (psh_lift U El K A f z.1) (psh_lift U El K A g _)) _ idpath _
                z.2 @ _); [reflexivity |].
      exact (cpsh_comp B _ _ _).
    Qed.

  End Fibres.

  (** * 2. The presheaf of codes *)

  Definition psh_sig_code {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El K Γ A))) (a : elements Γ) : U
    := sigc (cpsh_ob A a) (fun x => cpsh_ob B (psh_ext_el U El K A a x)).

  Definition psh_sig_ty {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El K Γ A))) : CodePsh U El (elements Γ).
  Proof.
    refine (Build_CodePsh U El (elements Γ) (psh_sig_code A B)
              (fun a b f w => (El_sigc _ _)^-1 (psh_sig_act A B f (El_sigc _ _ w))) _ _).
    - intros e w. cbn.
      exact (ap _ (psh_sig_act_id A B e _) @ eissect _ w).
    - intros a0 b c f g w. cbn.
      refine (ap _ (psh_sig_act_comp A B f g _) @ _).
      exact (ap (fun z => (El_sigc _ _)^-1 (psh_sig_act A B g z)) (eisretr _ _)^).
  Defined. (* data: the Σ-type of the presheaf model *)

  Example psh_sig_ty_ob {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El K Γ A))) (I : K) (γ : Γ I)
    : cpsh_ob (psh_sig_ty A B) (I; γ)
      = sigc (cpsh_ob A (I; γ)) (fun x => cpsh_ob B (I; (γ; x)))
    := idpath.

  (** * 3. Stability under substitution *)

  (** [Σ(A, B)[s] = Σ(A[s], B[(δ, x) ↦ (s δ, x)])]. *)
  Lemma psh_sig_ty_subst_wk {Γ Δ : Psh} (s : NatTrans Δ Γ) (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El K Γ A)))
    : psh_ty_mor U El K s (psh_sig_ty A B)
      = psh_sig_ty (psh_ty_mor U El K s A) (psh_ty_mor U El K (psh_wk U El K s A) B).
  Proof.
    unshelve refine (path_codepsh U El _ _ _ _); [exact idpath |].
    intros a b f w. refine (ap (El_sigc _ _)^-1 _).
    snapply path_sigma; [reflexivity |].
    apply (ap (fun g => cpsh_mor B g _)). apply path_elem_mor. reflexivity.
  Qed.

  Definition psh_sig_ty_subst {Γ Δ : PSh} (s : hom Δ Γ) (A : cwf_ty M Γ)
    (B : cwf_ty M (cwf_ext M Γ A))
    : ty_subst (cwf_ty M) s (psh_sig_ty A B)
      = psh_sig_ty (ty_subst (cwf_ty M) s A) (ty_subst (cwf_ty M) (cwf_weaken M s A) B)
    := psh_sig_ty_subst_wk s A B
       @ ap (fun t => psh_sig_ty (ty_subst (cwf_ty M) s A) (ty_subst (cwf_ty M) t B))
            (psh_weaken_eq U El K s A)^.

End PresheafSigma.
