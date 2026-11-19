(** The Stone-Weierstrass theorem for complex functions: on a compact
    metric space [X], an algebra [A] of continuous complex functions
    that contains the constants, separates points and is closed under
    conjugation is uniformly dense in the continuous complex functions.
    Every continuous [f : X -> C] lies in the uniform closure of [A]
    ([stone_weierstrass_complex]).

    A predicate [A] on the complex functions on [X] is a complex
    function algebra ([IsCFunctionAlgebra A]) when it contains the
    constants and is closed under pointwise sums and products; it is
    self-adjoint ([is_self_adjoint A]) when it is closed under the
    pointwise conjugate. A complex function is continuous
    ([continuous_complex]) in the epsilon-delta sense for [Cmod], and
    then so are its real and imaginary parts. The uniform closure
    ([uniform_closure_C A]) is defined pointwise, as in
    [Topology/FunctionAlgebra], with [Cmod] for [Rabs].

    The proof is Lebl's. The real functions whose complex embeddings lie
    in [A] form a real function algebra ([real_part_alg A]). For [f] in
    a self-adjoint [A], [Re f = (f + f̄) / 2] and [Im f = (f - f̄) / 2i]
    lie in it ([real_part_alg_Re], [real_part_alg_Im]), so it separates
    points when [A] does. The real theorem approximates [Re f] by [u]
    and [Im f] by [v] within [e / 2]; then [u + i v] is in [A] and within
    [e] of [f], since [Cmod z ≤ |Re z| + |Im z|].

    Original, following Lebl, Basic Analysis II, version 6.3,
    Definition 11.7.15 and Theorem 11.7.16 (p. 188). Lebl asks that [A]
    vanish at no point; here, as in [Probability/StoneWeierstrass], [A]
    contains the constants. The file sits in Probability with the real
    theorem it applies.

    Contents:
    1. Complex function algebras
    2. Continuous complex functions and their parts
    3. The uniform closure
    4. The real members
    5. The Stone-Weierstrass theorem for complex functions
    6. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType
  ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Complex ComplexModulus.
From Quince.Topology Require Import Space Metric RealMetric Compact RealContinuous
  FunctionAlgebra.
From Quince.Probability Require Import StoneWeierstrass.

Local Open Scope hierarchy_scope.

(** * 1. Complex function algebras *)

Class IsCFunctionAlgebra {X : Type} (A : (X -> C) -> HProp) := {
  cfalg_const : forall c : C, A (fun _ => c) ;
  cfalg_plus : forall f g : X -> C, A f -> A g -> A (fun x => f x + g x) ;
  cfalg_mult : forall f g : X -> C, A f -> A g -> A (fun x => f x * g x) }.

Definition is_self_adjoint {X : Type} (A : (X -> C) -> HProp) : Type
  := forall f : X -> C, A f -> A (fun x => Cconj (f x)).

Section CFunctionAlgebra.

  Context `{Funext} {X : Type} (A : (X -> C) -> HProp) `{!IsCFunctionAlgebra A}.

  Lemma cfalg_ext (f g : X -> C) (e : forall x, f x = g x) : A f -> A g.
  Proof. exact (transport A (path_forall f g e)). Qed.

  Lemma cfalg_scal (c : C) (f : X -> C) : A f -> A (fun x => c * f x).
  Proof. intros hf. exact (cfalg_mult _ _ (cfalg_const c) hf). Qed.

  (** [a f + b f̄], for a self-adjoint [A]. *)
  Lemma cfalg_conj_comb (sa : is_self_adjoint A) (a b : C) (f : X -> C)
    : A f -> A (fun x => a * f x + b * Cconj (f x)).
  Proof.
    intros hf. exact (cfalg_plus _ _ (cfalg_scal a f hf) (cfalg_scal b _ (sa f hf))).
  Qed.

End CFunctionAlgebra.

(** * 2. Continuous complex functions and their parts *)

Section ContinuousComplex.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_Xc : Open X := open_metric d.
  #[local] Existing Instance open_R.

  Definition continuous_complex `{lem : ExcludedMiddle} `{ua : Univalence} (f : X -> C) : Type
    := forall (x : X) (e : R), 0 < e
       -> merely {r : R & (0 < r) * (forall y, d x y < r -> Cmod (f y - f x) < e)}%type.

  Lemma continuous_complex_Re `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> C) (cf : continuous_complex f)
    : IsContinuous (fun x => Re (f x)).
  Proof.
    apply (snd (continuous_real_iff d _)). intros x e p. pose proof (cf x e p) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    pose proof (Rabs_Re_le (f y - f x)) as k. pose proof (h y b). cbn in k. linarith.
  Qed.

  Lemma continuous_complex_Im `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> C) (cf : continuous_complex f)
    : IsContinuous (fun x => Im (f x)).
  Proof.
    apply (snd (continuous_real_iff d _)). intros x e p. pose proof (cf x e p) as h.
    strip_truncations. destruct h as [r [q h]]. refine (tr (r; (q, fun y b => _))).
    pose proof (Rabs_Im_le (f y - f x)) as k. pose proof (h y b). cbn in k. linarith.
  Qed.

  Lemma continuous_complex_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : C) : continuous_complex (fun _ => c).
  Proof.
    intros x e p. refine (tr (1; (Rlt_0_1, fun y _ => _))).
    assert (e1 : c - c = 0) by (apply path_C; cbn; cring_paths).
    rewrite e1. assert (e2 : Cmod 0 = 0).
    { exact (Cmod_C_of_R 0 @ Rabs_R0). }
    rewrite e2. exact p.
  Qed.

End ContinuousComplex.

(** * 3. The uniform closure *)

Definition uniform_closure_C `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (A : (X -> C) -> HProp) (f : X -> C) : HProp
  := Build_HProp (forall e : R, 0 < e
                  -> merely {g : X -> C & (A g * forall x, Cmod (g x - f x) < e)%type}).

(** * 4. The real members *)

(** The real functions whose complex embeddings lie in [A]. *)
Definition real_part_alg {X : Type} (A : (X -> C) -> HProp) (u : X -> R) : HProp
  := A (fun x => C_of_R (u x)).

Section RealMembers.

  Context `{Funext} {X : Type} (A : (X -> C) -> HProp) `{!IsCFunctionAlgebra A}.

  Global Instance isfunctionalgebra_real_part_alg `{ua : Univalence}
      : IsFunctionAlgebra (real_part_alg A).
  Proof.
    split.
    - intros c. exact (cfalg_const (C_of_R c)).
    - intros f g hf hg. refine (cfalg_ext A _ _ _ (cfalg_plus _ _ hf hg)).
      intros x. exact (C_of_R_plus _ _)^.
    - intros f g hf hg. refine (cfalg_ext A _ _ _ (cfalg_mult _ _ hf hg)).
      intros x. exact (C_of_R_mult _ _)^.
  Defined. (* data: an instance whose fields are computed with *)

  Context (sa : is_self_adjoint A).

  (** [Re f = (f + f̄) / 2]. *)
  Lemma real_part_alg_Re `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> C) (hf : A f) : real_part_alg A (fun x => Re (f x)).
  Proof.
    refine (cfalg_ext A _ _ _ (cfalg_conj_comb A sa (C_of_R (1 / 2)) (C_of_R (1 / 2)) f hf)).
    intros x. apply path_C; cbn; cfield_paths; apply Rlt_neq; exact Rlt_0_2.
  Qed.

  (** [Im f = (f - f̄) / 2i]. *)
  Lemma real_part_alg_Im `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : X -> C) (hf : A f) : real_part_alg A (fun x => Im (f x)).
  Proof.
    refine (cfalg_ext A _ _ _
              (cfalg_conj_comb A sa (Build_C 0 (- (1 / 2))) (Build_C 0 (1 / 2)) f hf)).
    intros x. apply path_C; cbn; cfield_paths; apply Rlt_neq; exact Rlt_0_2.
  Qed.

  (** If [A] separates points, so do its real members: a member with
      distinct values at two points has distinct real or imaginary
      parts there. *)
  Lemma real_part_alg_separates `{lem : ExcludedMiddle} `{ua : Univalence}
    (sep : forall x y : X, x <> y -> merely {g : X -> C & (A g * (g x <> g y))%type})
    : separates_points (real_part_alg A).
  Proof.
    intros x y ne. pose proof (sep x y ne) as h. strip_truncations. destruct h as [g [hg n]].
    destruct (R_decpaths (Re (g x)) (Re (g y))) as [p | np].
    - refine (tr ((fun t => Im (g t)); (real_part_alg_Im g hg, fun q => _))).
      exact (n (path_C _ _ p q)).
    - exact (tr ((fun t => Re (g t)); (real_part_alg_Re g hg, np))).
  Qed.

End RealMembers.

(** * 5. The Stone-Weierstrass theorem for complex functions *)

Section StoneWeierstrassComplex.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_Xs : Open X := open_metric d.
  #[local] Existing Instance open_R.

  Lemma real_part_alg_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : (X -> C) -> HProp) (hA : forall g, A g -> continuous_complex d g)
      (u : X -> R) (hu : real_part_alg A u) : IsContinuous u.
  Proof. exact (continuous_complex_Re d _ (hA _ hu)). Qed.

  Theorem stone_weierstrass_complex `{lem : ExcludedMiddle} `{ua : Univalence}
      (cK : IsCompact (⊤ : X -> HProp)) (A : (X -> C) -> HProp)
      `{IsCFunctionAlgebra0 : !IsCFunctionAlgebra A} (hA : forall g, A g -> continuous_complex d g)
      (sep : forall x y : X, x <> y -> merely {g : X -> C & (A g * (g x <> g y))%type})
      (sa : is_self_adjoint A) (f : X -> C) (cf : continuous_complex d f)
    : uniform_closure_C A f.
  Proof.
    intros e p. assert (p2 : 0 < e / 2) by linarith.
    pose proof (stone_weierstrass d cK (real_part_alg A) (real_part_alg_continuous A hA)
                  (real_part_alg_separates A sa sep) _ (continuous_complex_Re d f cf) _ p2) as hu.
    pose proof (stone_weierstrass d cK (real_part_alg A) (real_part_alg_continuous A hA)
                  (real_part_alg_separates A sa sep) _ (continuous_complex_Im d f cf) _ p2) as hv.
    strip_truncations. destruct hu as [u [au bu]], hv as [v [av bv]].
    refine (tr ((fun x => C_of_R (u x) + Ci * C_of_R (v x)); (_, fun x => _))).
    - exact (cfalg_plus _ _ au (cfalg_scal A Ci _ av)).
    - refine (Rle_lt_trans _ _ _ (Cmod_le_parts _) _).
      assert (e1 : Re (C_of_R (u x) + Ci * C_of_R (v x) - f x) = u x - Re (f x))
        by (cbn; cring_paths).
      assert (e2 : Im (C_of_R (u x) + Ci * C_of_R (v x) - f x) = v x - Im (f x))
        by (cbn; cring_paths).
      rewrite e1, e2. pose proof (bu x). pose proof (bv x). linarith.
  Qed.

End StoneWeierstrassComplex.

(** * 6. Examples *)

Example is_self_adjoint_at {X : Type} (A : (X -> C) -> HProp)
  : is_self_adjoint A = forall f : X -> C, A f -> A (fun x => Cconj (f x)) := idpath.

Example real_part_alg_at {X : Type} (A : (X -> C) -> HProp) (u : X -> R)
  : real_part_alg A u = A (fun x => C_of_R (u x)) := idpath.

Example uniform_closure_C_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (A : (X -> C) -> HProp) (f : X -> C)
  : uniform_closure_C A f
    = Build_HProp (forall e : R, 0 < e
                   -> merely {g : X -> C & (A g * forall x, Cmod (g x - f x) < e)%type})
  := idpath.

Example continuous_complex_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}
  (f : X -> C)
  : continuous_complex d f
    = forall (x : X) (e : R), 0 < e
      -> merely {r : R & (0 < r) * (forall y, d x y < r -> Cmod (f y - f x) < e)}%type
  := idpath.

(** All complex functions form a self-adjoint complex function algebra. *)
Global Instance iscfunctionalgebra_all {X : Type}
  : IsCFunctionAlgebra (fun _ : X -> C => Build_HProp Unit).
Proof. split; intros; exact tt. Defined. (* data: an instance whose fields are computed with *)

Example is_self_adjoint_all {X : Type} : is_self_adjoint (fun _ : X -> C => Build_HProp Unit)
  := fun _ _ => tt.
