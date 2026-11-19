(** Stokes's theorem for chains. A [k]-chain in [R]ⁿ is a list of cubes
    ([singular_cube]) with real coefficients ([cube_chain]); a form
    integrates over it linearly ([chain_integral]). Sjamaar's chains are
    formal linear combinations, in which [c + c] is [2 c]; as lists they
    are two chains, with the same integrals. The boundary of a [(k+1)]-cube is the
    chain of its [2(k+1)] faces, [face c i 1] with sign [(-1)^i] and
    [face c i 0] with sign [-(-1)^i] ([cube_boundary]): Sjamaar's
    [∂c = Σᵢ Σ_ρ (-1)^(i+ρ) c_{i,ρ}], his places counted from [1], so
    that with places counted from [0] the sign of [c_{i,ρ}] is
    [(-1)^(i+1+ρ)]. The
    boundary of a chain is the sum of its cubes' boundaries with their
    coefficients ([chain_boundary]). When every cube is of class [C²] on
    all of [R^(k+1)] with its Jacobian read from its partials
    ([IsStokesCube]), and [w] of class [C¹] on all of [R]ⁿ, StokesCube's
    [stokes_cube] cube by cube gives [∫_s d w = ∫_{∂s} w]
    ([stokes_chain]); Sjamaar's cubes are smooth on [[0,1]^(k+1)] and his
    form smooth on an open [U] containing their images; StokesCubeOn's
    [stokes_chain_on] takes [w] on an open [U], and cubes of class [C²]
    on an open set containing [[0,1]^(k+1)].

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), section 5.1, p. 65 (cubes, chains and their
    integrals), section 5.2, pp. 66–67 (boundaries), and Theorem 5.11,
    pp. 70–71; Hulak, Ramos and de Queiroz,
    "Stokes' Theorem for Smooth Singular Cubes in Lean 4", arXiv
    2605.01028v1, section 2, for the shape.

    Contents:
    1. Chains and their integrals
    2. Boundaries
    3. Stokes's theorem for chains
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List ListPairs FinSets FinNat Operations Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Differential Require Import Forms ExtDeriv StokesCube.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Chains and their integrals *)

(** A [k]-cube in [R]ⁿ: a map on [R^k] with its Jacobian. *)
Definition singular_cube (n k : nat) : Type
  := {c : fvec (R := R) k -> fvec (R := R) n & fvec (R := R) k -> matrix (R := R) n k}.

Definition cube_chain (n k : nat) : Type := list (R * singular_cube n k).

Section Integral.


  Definition chain_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (s : cube_chain n k) (w : form n k) : R
    := fold_right (fun a acc => fst a * cube_integral (snd a).1 (snd a).2 w + acc) 0 s.

  Lemma chain_integral_app `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (s s' : cube_chain n k) (w : form n k)
    : chain_integral (s ++ s') w = chain_integral s w + chain_integral s' w.
  Proof.
    induction s as [| a s IH]; cbn.
    - unfold chain_integral. cring_paths.
    - unfold chain_integral in *. rewrite IH. cring_paths.
  Qed.

  Lemma chain_integral_fin_list `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (m : nat) (f : Fin m -> R * singular_cube n k)
    (w : form n k)
    : chain_integral (fin_list m f) w
      = sum_fin m (fun i => fst (f i) * cube_integral (snd (f i)).1 (snd (f i)).2 w).
  Proof.
    induction m as [| m IH]; cbn.
    - reflexivity.
    - unfold chain_integral in *. rewrite IH. cring_paths.
  Qed.

End Integral.

(** * 2. Boundaries *)

Definition chain_scale {n k : nat} (a : R) (s : cube_chain n k) : cube_chain n k
  := list_map (fun b => (a * fst b, snd b)) s.

(** The faces of a [(k+1)]-cube with their signs. *)
Definition cube_boundary {n k : nat} (c : singular_cube n k.+1) : cube_chain n k
  := fin_list k.+1 (fun i => (pow (- 1) (fin_to_nat i), (face c.1 i 1; face_jacobian c.2 i 1)))
     ++ fin_list k.+1 (fun i => (- pow (- 1) (fin_to_nat i), (face c.1 i 0; face_jacobian c.2 i 0))).

Fixpoint chain_boundary {n k : nat} (s : cube_chain n k.+1) : cube_chain n k
  := match s with
     | nil => nil
     | a :: s' => chain_scale (fst a) (cube_boundary (snd a)) ++ chain_boundary s'
     end.

Section Boundary.


  Lemma chain_integral_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (a : R) (s : cube_chain n k) (w : form n k)
    : chain_integral (chain_scale a s) w = a * chain_integral s w.
  Proof.
    induction s as [| b s IH]; cbn.
    - unfold chain_integral. cring_paths.
    - unfold chain_integral, chain_scale in *. rewrite IH. cring_paths.
  Qed.

  Lemma chain_integral_cube_boundary `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (c : singular_cube n k.+1) (w : form n k)
    : chain_integral (cube_boundary c) w
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * (cube_integral (face c.1 i 1) (face_jacobian c.2 i 1) w
             - cube_integral (face c.1 i 0) (face_jacobian c.2 i 0) w)).
  Proof.
    unfold cube_boundary. rewrite chain_integral_app, !chain_integral_fin_list.
    rewrite <- sum_fin_plus. apply sum_fin_ext. intro i. cbn. cring_paths.
  Qed.

End Boundary.

(** * 3. Stokes's theorem for chains *)

(** A [(k+1)]-cube of class [C²] on all of [R^(k+1)] whose Jacobian is
    read from its partials. *)
Definition IsStokesCube `{lem : ExcludedMiddle} `{ua : Univalence}
    {n k : nat} (c : singular_cube n k.+1) : Type
  := {Pc : Fin n -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R
      & prod (forall r, prod (IsIteratedPartialsOn (fun _ => Build_HProp Unit) 2
                                (fun t => c.1 t r) (Pc r))
                              (PartialsContinuousOn (fun _ => Build_HProp Unit) 2 (Pc r)))
             (c.2 = fun t r q => Pc r [q] t)}.

Section Chains.

  Context `{HasTrChoice 0 nat}.

  Theorem stokes_chain `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (w : form n k) (Pw : list (Fin n) -> form n k)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hPw : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w Pw)
    (s : cube_chain n k.+1) (hs : for_all (fun a => IsStokesCube (snd a)) s)
    : chain_integral s (ext_deriv (fun l => Pw [l])) = chain_integral (chain_boundary s) w.
  Proof.
    induction s as [| [a [c J]] s IH]; [reflexivity |].
    destruct hs as [[Pc [hPc p]] hs]. cbn in p. destruct p^.
    change (a * cube_integral c (fun t r q => Pc r [q] t) (ext_deriv (fun l => Pw [l]))
            + chain_integral s (ext_deriv (fun l => Pw [l]))
            = chain_integral (chain_scale a (cube_boundary (c; fun t r q => Pc r [q] t))
                              ++ chain_boundary s) w).
    rewrite chain_integral_app, chain_integral_scale, chain_integral_cube_boundary, (IH hs).
    rewrite (stokes_cube c Pc hPc w Pw hw hPw). reflexivity.
  Qed.

End Chains.

(** * 4. Examples *)

(** A chain of one cube scaled by [2] has coefficient [2 a]. *)
Example chain_scale_one {n k : nat} (a : R) (c : singular_cube n k)
  : chain_scale 2 ((a, c) :: nil) = (2 * a, c) :: nil.
Proof. reflexivity. Qed.

(** The boundary of a [1]-cube, a path [c], is [c(1) - c(0)]: two
    [0]-cubes with signs [1] and [-1]. *)
Example cube_boundary_path {n : nat} (c : singular_cube n 1)
  : cube_boundary c
    = (pow (- 1) 0, (face c.1 (inr tt) 1; face_jacobian c.2 (inr tt) 1))
      :: (- pow (- 1) 0, (face c.1 (inr tt) 0; face_jacobian c.2 (inr tt) 0)) :: nil.
Proof. reflexivity. Qed.
