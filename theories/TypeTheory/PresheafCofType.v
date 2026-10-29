(** Restricted contexts and partial elements in the presheaf model over
    the Cartesian cubes. A map [φ : Γ → F] into the presheaf of
    cofibrations holds at [ρ : Γ c] when the decidable sieve [φ ρ]
    contains the identity of [c]; this is stable under restriction, so
    it is a type [[φ]] in [Γ], a proposition at each element, once [U]
    has codes [cofc b] for the propositions [b = true]. The restricted
    context [Γ, φ] is its comprehension: its elements at [c] are the
    [ρ] at which [φ] holds, and a map [σ : Δ → Γ] gives a map
    [Δ, φσ → Γ, φ]. [Γ, 1] is [Γ] and [Γ, 0] is empty. The partial
    elements of [T] of extent [φ], for [T] a type in [Γ, φ], form the
    Π-type of the presheaf model over [[φ]], and each of these is
    stable under substitution.

    Original over PresheafCwF, PresheafPi and CubeSieve, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a
    constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, "Composition structure", p. 19:
    [ρ ∈ (Γ, φ)(I)] iff [ρ ∈ Γ(I)] and [φρ = 1]; [Γ, 1 = Γ] and [Γ, 0]
    empty; [σ : Δ → Γ] gives [Δ, φσ → Γ, φ]; a partial element of [A] of
    extent [φ] is an element of [Ter(Γ, φ; Aι)]. Here [Γ, φ] is a comprehension, not a
    subpresheaf, so that it is a context of the presheaf model, and
    [φρ = 1] is the identity's membership of the sieve [φρ].

    Contents:
    1. Where a cofibration holds
    2. The type of a cofibration
    3. Restricted contexts
    4. Partial elements

    Layer: TypeTheory.
    Dependencies: CwF, CwFWeaken, PresheafTypes, PresheafTerms,
    PresheafCwF, PresheafPiData, PresheafPi, PresheafPiSubst,
    CartesianCube, CubeSieve; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CwFWeaken PresheafTypes PresheafTerms PresheafCwF
  PresheafPiData PresheafPi PresheafPiSubst CartesianCube CubeSieve.

Section CofType.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).

  #[local] Instance ishprop_El_cofc (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Where a cofibration holds *)

  (** [φρ = 1]: the sieve [φρ] contains the identity. *)
  Definition cof_at {Γ : Psh} (φ : NatTrans Γ cof_psh) (a : elements Γ) : Bool
    := ds_mem (φ a.1 a.2) (cat_id (a.1 : cart_cube)).

  Lemma cof_at_mor {Γ : Psh} (φ : NatTrans Γ cof_psh) {a b : elements Γ} (f : hom a b)
    : cof_at φ a = true -> cof_at φ b = true.
  Proof.
    intro p. unfold cof_at.
    refine (ap (fun r => ds_mem (φ b.1 r) (cat_id (b.1 : cart_cube))) f.2^ @ _).
    refine (ap (fun ψ => ds_mem ψ (cat_id (b.1 : cart_cube))) (ap10 (nt_natural φ f.1) a.2)
              @ _).
    change (ds_mem (φ a.1 a.2) (cat_comp (cat_id (b.1 : cart_cube))
                                  (f.1 : @hom cart_cube _ b.1 a.1)) = true).
    exact (ap (ds_mem (φ a.1 a.2)) (id_left _ @ (id_right _)^)
           @ ds_closed (φ a.1 a.2) (f.1 : @hom cart_cube _ b.1 a.1) (cat_id (a.1 : cart_cube)) p).
  Qed.

  (** The cofibrations [1] and [0] in every context. *)
  Definition cof_top (Γ : Psh) : NatTrans Γ cof_psh.
  Proof.
    snapply (Build_NatTrans _ _ Γ cof_psh (fun c _ => ds_top c)).
    intros c d u. apply path_forall; intro ρ. exact (ds_pull_top u)^.
  Defined. (* data: [cof_at] of it computes to [true] *)

  Definition cof_bot (Γ : Psh) : NatTrans Γ cof_psh.
  Proof.
    snapply (Build_NatTrans _ _ Γ cof_psh (fun c _ => ds_bot c)).
    intros c d u. apply path_forall; intro ρ. exact (ds_pull_bot u)^.
  Defined. (* data: [cof_at] of it computes to [false] *)

  Example cof_at_top_bot {Γ : Psh} (a : elements Γ)
    : (cof_at (cof_top Γ) a = true) * (cof_at (cof_bot Γ) a = false) := (idpath, idpath).

  (** * 2. The type of a cofibration *)

  (** [[φ]]: at [ρ], a code for [φρ = 1]. *)
  Definition psh_cof_ty {Γ : Psh} (φ : NatTrans Γ cof_psh) : CodePsh U El (elements Γ)
    := Build_CodePsh U El (elements Γ) (fun a => cofc (cof_at φ a))
         (fun a b f x => (El_cofc _)^-1 (cof_at_mor φ f (El_cofc _ x)))
         (fun _ _ => path_ishprop _ _) (fun _ _ _ _ _ _ => path_ishprop _ _).

  Example psh_cof_ty_ob {Γ : Psh} (φ : NatTrans Γ cof_psh) (a : elements Γ)
    : cpsh_ob (psh_cof_ty φ) a = cofc (cof_at φ a) := idpath.

  (** [[φ][σ] = [φσ]]. *)
  Lemma psh_cof_ty_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    : psh_ty_mor U El cart_cube s (psh_cof_ty φ) = psh_cof_ty (nattrans_comp s φ).
  Proof.
    unshelve refine (path_codepsh U El (psh_ty_mor U El cart_cube s (psh_cof_ty φ))
      (psh_cof_ty (nattrans_comp s φ)) idpath _).
    intros a b f x. apply path_ishprop.
  Qed.

  (** * 3. Restricted contexts *)

  (** [Γ, φ], the comprehension of [[φ]], with its inclusion into [Γ]. *)
  Definition psh_restrict (Γ : Psh) (φ : NatTrans Γ cof_psh) : Psh
    := psh_ext U El cart_cube Γ (psh_cof_ty φ).

  Definition psh_restrict_incl (Γ : Psh) (φ : NatTrans Γ cof_psh)
    : NatTrans (psh_restrict Γ φ) Γ
    := psh_p U El cart_cube Γ (psh_cof_ty φ).

  (** The elements of [Γ, φ] at [c] are the [ρ] at which [φ] holds. *)
  Definition psh_restrict_equiv (Γ : Psh) (φ : NatTrans Γ cof_psh) (c : opposite cart_cube)
    : psh_restrict Γ φ c <~> {ρ : Γ c & cof_at φ (c; ρ) = true}
    := equiv_functor_sigma_id (fun ρ => El_cofc _).

  Example psh_restrict_equiv_first (Γ : Psh) (φ : NatTrans Γ cof_psh) (c : opposite cart_cube)
    (z : psh_restrict Γ φ c)
    : (psh_restrict_equiv Γ φ c z).1 = psh_restrict_incl Γ φ c z := idpath.

  (** [σ : Δ, φσ → Γ, φ]. *)
  Definition psh_restrict_mor {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    : NatTrans (psh_restrict Δ (nattrans_comp s φ)) (psh_restrict Γ φ).
  Proof.
    snapply (Build_NatTrans _ _ (psh_restrict Δ (nattrans_comp s φ)) (psh_restrict Γ φ)
               (fun c z => (s c z.1; z.2))).
    intros c d u. apply path_forall; intros [δ x].
    snapply path_sigma; [exact (ap10 (nt_natural s u) δ) | apply path_ishprop].
  Defined. (* data: its components are computed with *)

  Example psh_restrict_mor_component {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (c : opposite cart_cube) (z : psh_restrict Δ (nattrans_comp s φ) c)
    : psh_restrict_mor s φ c z = (s c z.1; z.2) := idpath.

  Lemma psh_restrict_mor_incl {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    : nattrans_comp (psh_restrict_mor s φ) (psh_restrict_incl Γ φ)
      = nattrans_comp (psh_restrict_incl Δ (nattrans_comp s φ)) s.
  Proof. apply path_nattrans; intro c. reflexivity. Qed.

  (** [Γ, 1 = Γ]: the inclusion is a bijection at every stage. *)
  Lemma isequiv_restrict_top (Γ : Psh) (c : opposite cart_cube)
    : IsEquiv (psh_restrict_incl Γ (cof_top Γ) c).
  Proof.
    srefine (isequiv_adjointify _ (fun ρ => (ρ; (El_cofc true)^-1 idpath)) _ _).
    - intro ρ. reflexivity.
    - intros [ρ x]. snapply path_sigma; [reflexivity | apply path_ishprop].
  Defined. (* data: the inverse pairs [ρ] with the code of [true = true] *)

  (** [Γ, 0] is empty. *)
  Lemma restrict_bot_empty (Γ : Psh) (c : opposite cart_cube)
    : psh_restrict Γ (cof_bot Γ) c -> Empty.
  Proof. intros [ρ x]. exact (false_ne_true (El_cofc false x)). Qed.

  (** * 4. Partial elements *)

  Context (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W).

  Local Notation PiTy := (psh_pi_ty U El cart_cube pshpic El_pshpic).

  (** Cohen et al.'s partial elements of [A] of extent [φ], the terms of
      [A] restricted to [Γ, φ]. *)
  Definition PshPartial {Γ : Psh} (φ : NatTrans Γ cof_psh) (A : Ty Γ) : Type
    := PshTm U El cart_cube (psh_restrict Γ φ) (psh_ty_mor U El cart_cube (psh_restrict_incl Γ φ) A).

  (** A term of [A] restricts to a partial element of every extent. *)
  Definition psh_partial_of {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ}
    (u : PshTm U El cart_cube Γ A) : PshPartial φ A
    := pshtm_pre U El cart_cube (psh_restrict_incl Γ φ) u.

  Example psh_partial_of_value {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ}
    (u : PshTm U El cart_cube Γ A) (c : cart_cube) (z : psh_restrict Γ φ c)
    : (psh_partial_of φ u).1 (c; z) = u.1 (c; z.1) := idpath.

  (** The type [[φ] → T] of partial elements of [T] in [Γ, φ]; at [ρ],
      the partial elements of [T] along [y c → Γ] of extent [φρ]. *)
  Definition psh_partial_ty {Γ : Psh} (φ : NatTrans Γ cof_psh)
    (T : Ty (cwf_ext M Γ (psh_cof_ty φ))) : Ty Γ
    := PiTy (psh_cof_ty φ) T.

  Example psh_partial_ty_ob {Γ : Psh} (φ : NatTrans Γ cof_psh)
    (T : Ty (cwf_ext M Γ (psh_cof_ty φ))) (c : cart_cube) (ρ : Γ c)
    : cpsh_ob (psh_partial_ty φ T) (c; ρ)
      = pshpic c (pd_at U El cart_cube (psh_cof_ty φ) T (yoneda_inv cart_cube Γ c ρ))
    := idpath.

  Lemma psh_pi_ty_transport {Γ : Psh} {X X' : Ty Γ} (e : X = X') (B : Ty (cwf_ext M Γ X))
    : PiTy X B = PiTy X' (transport (fun Y => Ty (cwf_ext M Γ Y)) e B).
  Proof. destruct e. reflexivity. Qed.

  (** [([φ] → T)[σ] = [φσ] → T[σ⁺]]. *)
  Lemma psh_partial_ty_subst {Γ Δ : Psh} (s : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    (T : Ty (cwf_ext M Γ (psh_cof_ty φ)))
    : ty_subst Ty (s : hom (A := presheaf_precategory cart_cube) Δ Γ) (psh_partial_ty φ T)
      = psh_partial_ty (nattrans_comp s φ)
          (transport (fun Y => Ty (cwf_ext M Δ Y)) (psh_cof_ty_subst s φ)
             (ty_subst Ty (cwf_weaken M s (psh_cof_ty φ)) T)).
  Proof.
    exact (psh_pi_ty_subst U El cart_cube pshpic El_pshpic s (psh_cof_ty φ) T
           @ psh_pi_ty_transport (psh_cof_ty_subst s φ) _).
  Qed.

End CofType.
