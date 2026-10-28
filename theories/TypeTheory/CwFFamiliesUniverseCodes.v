(** The families model's universe closed under Π and Σ. Over a
    universe [(U, El)] of sets with codes [π(v, b)] decoding to the
    dependent functions, take a universe [u : U] with decoding
    [l : El u -> U] and a code former [π̂] on [El u] with
    [l (π̂(x, f)) = π(l x, l ∘ f)]. Then [Π̂(a, b)] is pointwise
    [γ ↦ π̂(a γ, x ↦ b (γ, x))]: its stability holds by computation, and
    U-Π-Ty, [El(Π̂(a, b)) = Π(El a, El b)], pointwise by the hypothesis.
    Σ is the same, with codes decoding to the dependent sums. The codes
    are hypotheses, as in [CwFFamiliesPi]: a universe of codes closed
    under Π is inductive-recursive, which Rocq does not provide.

    Original, following Hofmann, "Syntax and semantics of dependent
    types" (1997), preprint of 54 pages, section 2.1.6, page 13 (rules
    U-Π and U-Π-Ty; Σ by analogy), for the families model of Castellan,
    Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2
    (pages 6-7), over a universe.

    Contents:
    1. Closure under Π
    2. Closure under Σ

    Layer: TypeTheory.
    Dependencies: CwFFamilies, CwFPi, CwFSigma, CwFUniverse,
    CwFFamiliesPi, CwFFamiliesSigma, CwFFamiliesUniverse,
    CwFUniverseCodes, CwFUniverseSigma; Hierarchy Operations,
    Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.TypeTheory Require Import CwF CwFFamilies CwFPi CwFSigma CwFUniverse
  CwFFamiliesPi CwFFamiliesSigma CwFFamiliesUniverse CwFUniverseCodes CwFUniverseSigma.

Section FamiliesCodes.

  Context `{Funext} (U : HSet) (El : U -> HSet) (u : U) (l : El u -> U).

  Local Notation M := (fam_cwf U El).
  Local Notation V := (fam_univ U El u l).

  (** * 1. Closure under Π *)

  Section Pi.

  Context (pic : forall v : U, (El v -> U) -> U)
    (El_pic : forall (v : U) (b : El v -> U), El (pic v b) <~> forall x : El v, El (b x))
    (piu : forall x : El u, (El (l x) -> El u) -> El u)
    (l_piu : forall (x : El u) (f : El (l x) -> El u), l (piu x f) = pic (l x) (fun y => l (f y))).

  Definition fam_univ_pi : UnivPi V (fam_pi_str U El pic El_pic).
  Proof.
    snapply (@Build_UnivPi _ _ M V (fam_pi_str U El pic El_pic)
               (fun Γ a b γ => piu (a γ) (fun x => b (γ; x)))).
    - intros Γ Δ s a b. reflexivity.
    - intros Γ a b. apply path_forall; intro γ. exact (l_piu _ _).
  Defined. (* data: the code former is pointwise piu *)

  Example fam_univ_pi_at (Γ : HSet) (a : Γ -> El u) (b : fam_ext U El Γ (l o a) -> El u) (γ : Γ)
    : univ_pi fam_univ_pi a b γ = piu (a γ) (fun x => b (γ; x)) := idpath.

  (** Stability is by computation. *)
  Example fam_univ_pi_subst (Γ Δ : HSet) (s : Δ -> Γ) (a : Γ -> El u)
    (b : fam_ext U El Γ (l o a) -> El u)
    : univ_pi_subst fam_univ_pi s a b = idpath := idpath.

  (** U-Π-Ty at a point is the hypothesis. *)
  Lemma fam_univ_pi_el_at (Γ : HSet) (a : Γ -> El u) (b : fam_ext U El Γ (l o a) -> El u)
    (γ : Γ)
    : apD10 (univ_pi_el fam_univ_pi a b) γ = l_piu (a γ) (fun x => b (γ; x)).
  Proof. exact (apD10_path_forall _ _ _ γ). Qed.

  End Pi.

  (** * 2. Closure under Σ *)

  Section Sigma.

  Context (sigc : forall v : U, (El v -> U) -> U)
    (El_sigc : forall (v : U) (b : El v -> U), El (sigc v b) <~> {x : El v & El (b x)})
    (sigu : forall x : El u, (El (l x) -> El u) -> El u)
    (l_sigu : forall (x : El u) (f : El (l x) -> El u),
        l (sigu x f) = sigc (l x) (fun y => l (f y))).

  Definition fam_univ_sigma : UnivSigma V (fam_sig_str U El sigc El_sigc).
  Proof.
    snapply (@Build_UnivSigma _ _ M V (fam_sig_str U El sigc El_sigc)
               (fun Γ a b γ => sigu (a γ) (fun x => b (γ; x)))).
    - intros Γ Δ s a b. reflexivity.
    - intros Γ a b. apply path_forall; intro γ. exact (l_sigu _ _).
  Defined. (* data: the code former is pointwise sigu *)

  Example fam_univ_sig_at (Γ : HSet) (a : Γ -> El u) (b : fam_ext U El Γ (l o a) -> El u)
    (γ : Γ)
    : univ_sig fam_univ_sigma a b γ = sigu (a γ) (fun x => b (γ; x)) := idpath.

  Example fam_univ_sig_subst (Γ Δ : HSet) (s : Δ -> Γ) (a : Γ -> El u)
    (b : fam_ext U El Γ (l o a) -> El u)
    : univ_sig_subst fam_univ_sigma s a b = idpath := idpath.

  Lemma fam_univ_sig_el_at (Γ : HSet) (a : Γ -> El u) (b : fam_ext U El Γ (l o a) -> El u)
    (γ : Γ)
    : apD10 (univ_sig_el fam_univ_sigma a b) γ = l_sigu (a γ) (fun x => b (γ; x)).
  Proof. exact (apD10_path_forall _ _ _ γ). Qed.

  End Sigma.

End FamiliesCodes.
