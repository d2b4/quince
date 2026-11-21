(** The Hahn–Banach theorem for a complex normed space, with the prime
    filter principle as a hypothesis: a complex linear functional on a
    subspace [U], dominated there by [c · ‖·‖], extends to a complex
    linear functional on the whole space with the same bound.

    Axler, *Measure, Integration & Real Analysis* (2020), Hahn–Banach
    Theorem 6.69, stated p. 179, the case [F = C] of its proof, p. 180
    (page rendered). As there, the space is read
    as a real normed space, its scalars restricted along [C_of_R]
    ([scalar_real], [isnormed_real]); the real case,
    [HahnBanachPrime.hahn_banach_prime], extends [Re ∘ ψ] to [Φ]; and the
    extension is [φ f = Φ f − i Φ (i f)] ([complexify]), Axler's 6.70.
    Axler proves [|φ f| ≤ ‖ψ‖ ‖f‖] from
    [|φ f|² = φ (conj (φ f) f) = Φ (conj (φ f) f)]; so does
    [complexify_bound], with any [c ≥ 0] in place of [‖ψ‖], as in the
    real case. Axler leaves the [C]-linearity of [φ] to the reader; it
    is [complexify_modulehom], from the real linearity and
    [φ (i f) = i φ f], through [z = Re z + i Im z]. The real case rests on
    the prime filter principle for the subsets of [V -> R], not on Zorn's
    lemma, so that is this theorem's hypothesis too. Axler's bounded
    functional [ψ] on the subspace [U] is here a map [V -> C], additive
    and [C]-homogeneous on [U] and dominated there by [c · ‖·‖]; the
    extension's bound [c] gives Axler's [‖φ‖ = ‖ψ‖] at [c = ‖ψ‖], since
    [φ] extends [ψ].

    Contents:
    1. A complex normed space as a real one
    2. The complexified functional
    3. The theorem
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Ring.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import Submodule.
From Quince.Algebra Require Import ModuleHom.
From Quince.Analysis Require Import Complex.
From Quince.Analysis Require Import ComplexModulus.
From Quince.Functional Require Import Normed.
From Quince.Functional Require Import HahnBanachStep.
From Quince.Functional Require Import HahnBanachPrime.

Local Open Scope hierarchy_scope.

(** * 1. A complex normed space as a real one *)

Section RealReading.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsNormedModule (K := C) V Cmod nrm}.

  (** A real scalar acts as the complex number it is. *)
  Definition scalar_real : Scalar R V := fun r v => scalar (C_of_R r) v.

  Lemma isleftmodule_real : IsLeftModule R V (H5 := scalar_real).
  Proof.
    pose proof (normed_module (K := C) (abs := Cmod) (nrm := nrm)) as hm.
    split.
    - exact (lmodule_group (R := C)).
    - intros r s v. unfold scalar, scalar_real. rewrite C_of_R_plus.
      exact (scalar_plus_l _ _ _).
    - intros r u v. exact (scalar_plus_r (R := C) _ _ _).
    - intros r s v. unfold scalar, scalar_real. rewrite C_of_R_mult.
      exact (scalar_mult (R := C) _ _ _).
    - intro v. exact (scalar_one (R := C) v).
  Qed.

  Lemma isnormed_real : IsNormedModule (H5 := scalar_real) V Rabs nrm.
  Proof.
    split.
    - exact isleftmodule_real.
    - exact (normed_nonneg (K := C) (abs := Cmod)).
    - exact (normed_zero (K := C) (abs := Cmod)).
    - intros r v. unfold scalar, scalar_real.
      exact (normed_scalar (K := C) _ _ @ ap (fun t => t * nrm v) (Cmod_C_of_R r)).
    - exact (normed_triangle (K := C) (abs := Cmod)).
  Qed.

  Lemma issubmodule_real (U : V -> Type) `{!IsSubmodule (R := C) U}
    : IsSubmodule (H2 := scalar_real) U.
  Proof.
    split.
    - exact (submodule_subgroup (R := C)).
    - intros r v hv. exact (submodule_scalar (R := C) U (C_of_R r) v hv).
  Qed.

End RealReading.

(** * 2. The complexified functional *)

Section Complexify.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsNormedModule (K := C) V Cmod nrm}
    (Phi : V -> R) (hPhi : IsModuleHom (H0 := scalar_real) Phi).

  (** Axler's [φ f = Φ f − i Φ (i f)]. *)
  Definition complexify (v : V) : C := C_of_R (Phi v) - Ci * C_of_R (Phi (scalar Ci v)).

  Lemma re_complexify (v : V) : Re (complexify v) = Phi v.
  Proof.
    unfold complexify; cbn. cring_paths.
  Qed.

  Lemma complexify_plus (u v : V) : complexify (u + v) = complexify u + complexify v.
  Proof.
    pose proof (normed_module (K := C) (abs := Cmod) (nrm := nrm)) as hm.
    unfold complexify. rewrite (scalar_plus_r (R := C) Ci u v).
    rewrite (modulehom_plus (IsModuleHom := hPhi) Phi u v),
      (modulehom_plus (IsModuleHom := hPhi) Phi (scalar Ci u) (scalar Ci v)).
    rewrite !C_of_R_plus. cring_paths.
  Qed.

  Lemma complexify_real (r : R) (v : V)
    : complexify (scalar (C_of_R r) v) = C_of_R r * complexify v.
  Proof.
    pose proof (normed_module (K := C) (abs := Cmod) (nrm := nrm)) as hm.
    assert (e : scalar Ci (scalar (C_of_R r) v) = scalar (C_of_R r) (scalar Ci v)).
    { rewrite <- !(scalar_mult (R := C)). apply (ap (fun z => scalar z v)); cring_paths. }
    unfold complexify. rewrite e.
    pose proof (modulehom_scalar (IsModuleHom := hPhi) Phi r v) as p1.
    pose proof (modulehom_scalar (IsModuleHom := hPhi) Phi r (scalar Ci v)) as p2.
    change (Phi (scalar (C_of_R r) v) = r * Phi v) in p1.
    change (Phi (scalar (C_of_R r) (scalar Ci v)) = r * Phi (scalar Ci v)) in p2.
    rewrite p1, p2, !C_of_R_mult. cring_paths.
  Qed.

  Lemma complexify_i (v : V) : complexify (scalar Ci v) = Ci * complexify v.
  Proof.
    pose proof (normed_module (K := C) (abs := Cmod) (nrm := nrm)) as hm.
    assert (e : scalar Ci (scalar Ci v) = - v).
    { rewrite <- (scalar_mult (R := C)), Ci_sq, (scalar_neg_l (R := C)).
      exact (ap neg (scalar_one (R := C) v)). }
    assert (n : Phi (- v) = - Phi v).
    { exact (@modulehom_neg R _ _ _ V _ _ _ scalar_real (isleftmodule_real nrm)
               R _ _ _ _ _ Phi hPhi v). }
    unfold complexify. rewrite e, n, C_of_R_neg.
    (* [Ci * Ci] is exposed on the right, then [Ci_sq] turns it into [-1]. *)
    refine (_ @ (ap (fun t => Ci * C_of_R (Phi v) - t * C_of_R (Phi (scalar Ci v))) Ci_sq)^ @ _);
      cring_paths.
  Qed.

  Theorem complexify_modulehom : IsModuleHom (R := C) complexify.
  Proof.
    pose proof (normed_module (K := C) (abs := Cmod) (nrm := nrm)) as hm.
    split.
    - exact complexify_plus.
    - intros z v. change (complexify (scalar z v) = z * complexify v).
      rewrite (C_parts z), (scalar_plus_l (R := C)), (scalar_mult (R := C)).
      rewrite complexify_plus, complexify_real, complexify_i, complexify_real.
      cring_paths.
  Qed.

  (** Where [Φ] is [Re ∘ ψ] for a complex linear [ψ], [φ] is [ψ]: Axler's 6.70. *)
  Lemma complexify_on (U : V -> Type) `{!IsSubmodule (R := C) U} (psi : V -> C)
    (ps : forall (a : C) (u : V), U u -> psi (scalar a u) = a * psi u)
    (agree : forall u, U u -> Phi u = Re (psi u)) (u : V) (hu : U u)
    : complexify u = psi u.
  Proof.
    unfold complexify.
    rewrite (agree u hu), (agree (scalar Ci u) (submodule_scalar (R := C) U Ci u hu)),
      (ps Ci u hu).
    assert (r : Re (Ci * psi u) = - Im (psi u)) by (cbn; cring_paths).
    rewrite r, C_of_R_neg.
    refine (_ @ (C_parts (psi u))^). cring_paths.
  Qed.

  (** Axler's bound: [|φ v|² = Φ (conj (φ v) v) ≤ c |φ v| ‖v‖]. *)
  Theorem complexify_bound (c : R) (hc : 0 ≤ c)
    (hb : forall v, Rabs (Phi v) ≤ c * nrm v) (v : V)
    : Cmod (complexify v) ≤ c * nrm v.
  Proof.
    set (w := complexify v).
    pose proof (modulehom_scalar (IsModuleHom := complexify_modulehom) complexify (Cconj w) v)
      as e.
    change (complexify (scalar (Cconj w) v) = Cconj w * w) in e.
    (* [|w|² = Re (conj w * w) = Re (φ (conj w v)) = Φ (conj w v)]. *)
    assert (sq : Cmod w * Cmod w = Phi (scalar (Cconj w) v)).
    { rewrite Cmod_sq, <- re_complexify, e.
      refine (_ @ ap Re (Cmult_conj w)^ @ ap Re _); [reflexivity | cring_paths]. }
    assert (b : Phi (scalar (Cconj w) v) ≤ c * (Cmod w * nrm v)).
    { pose proof (hb (scalar (Cconj w) v)) as h1.
      rewrite (normed_scalar (K := C) (abs := Cmod) (nrm := nrm)), Cmod_conj in h1.
      pose proof (Rle_abs (Phi (scalar (Cconj w) v))). linarith. }
    assert (hcn : 0 ≤ c * nrm v)
      by exact (Rmult_le_pos _ _ hc (normed_nonneg (K := C) (abs := Cmod) v)).
    destruct (Rle_lt_dec (Cmod w) (c * nrm v)) as [le | lt]; [exact le |].
    assert (pos : 0 < Cmod w) by linarith.
    assert (m : Cmod w * Cmod w ≤ Cmod w * (c * nrm v)).
    { rewrite sq. refine (transport (fun t => _ ≤ t) _ b). cring_paths. }
    exact (Rmult_le_reg_l _ _ _ pos m).
  Qed.

End Complexify.

(** * 3. The theorem *)

Section Main.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar C V} (nrm : V -> R)
    `{!IsNormedModule (K := C) V Cmod nrm}
    (c : R) (hc : 0 ≤ c) (U : V -> Type) `{!IsSubmodule (R := C) U} (psi : V -> C)
    (pp : forall u v, U u -> U v -> psi (u + v) = psi u + psi v)
    (ps : forall (a : C) (u : V), U u -> psi (scalar a u) = a * psi u)
    (dp : forall u, U u -> Cmod (psi u) ≤ c * nrm u).

  (** [Re ∘ ψ] is real linear and dominated on [U], read as a real subspace. *)
  Lemma re_linear_on : linear_on (H2 := scalar_real) U (fun v => Re (psi v)).
  Proof.
    intros a b u v hu hv. unfold scalar, scalar_real.
    rewrite (pp _ _ (submodule_scalar (R := C) U _ u hu) (submodule_scalar (R := C) U _ v hv)).
    rewrite (ps _ u hu), (ps _ v hv). cbn. cring_paths.
  Qed.

  Lemma re_dominated_on : dominated_on nrm c U (fun v => Re (psi v)).
  Proof.
    intros u hu. pose proof (Rabs_Re_le (psi u)). pose proof (dp u hu). linarith.
  Qed.

  (** Hahn–Banach, complex case (Axler 6.69 for [F = C]), from the prime
      filter principle on the subsets of [V -> R]. *)
  Theorem hahn_banach_complex `{!HasPrimeFilters ((V -> R) -> HProp)}
    : merely {phi : V -> C & prod (prod (IsModuleHom (R := C) phi)
                                        (forall u, U u -> phi u = psi u))
                                  (forall v, Cmod (phi v) ≤ c * nrm v)}.
  Proof.
    pose proof (hahn_banach_prime (H2 := scalar_real) (IsNormed0 := isnormed_real nrm) nrm c hc U
                  (IsSubmodule0 := issubmodule_real U) (fun v => Re (psi v))
                  re_linear_on re_dominated_on) as p.
    strip_truncations. destruct p as [Phi [[hPhi agree] bound]].
    exact (tr (complexify Phi;
               ((complexify_modulehom nrm Phi hPhi,
                 complexify_on Phi U psi ps agree),
                complexify_bound nrm Phi hPhi c hc bound))).
  Qed.

End Main.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** On [C] itself, a real scalar acts by multiplication by [C_of_R r]. *)
  Example scalar_real_C (r : R) (z : C) : scalar_real (V := C) r z = C_of_R r * z
    := idpath.

  (** On [C] itself, complexifying the real part gives back the identity:
      [Re z − i Re (i z) = Re z + i Im z = z]. *)
  Example complexify_re_C (z : C) : complexify (V := C) Re z = z.
  Proof.
    unfold complexify; cbn. apply path_C; cbn; cring_paths.
  Qed.

End Examples.
