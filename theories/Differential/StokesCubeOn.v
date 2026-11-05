(** Stokes's theorem for cubes and chains, for a form on an open [U].
    A cube [c] is now of class [C²] only on an open [W] containing the
    unit cube, and maps [W] into [U], where [w] is of class [C¹]. The
    proof of StokesCube's [stokes_cube] goes through on [W]:
    PullbackExtDeriv's [pullback_ext_deriv_on] and PullbackPartials'
    [isformpartialson_pullback] with [W] for their [U], StokesBoxOn's
    [stokes_unit_cube_on] for the cube, and the clamp of StokesBoxOn to
    integrate each face, whose points lie in the unit cube
    ([stokes_cube_on]). Chains of such cubes, each with its own [W]
    ([IsStokesCubeOn]), satisfy [∫_s d w = ∫_{∂s} w] ([stokes_chain_on]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem 5.11, p. 70, for a form on an open set and
    cubes into it.

    Contents:
    1. Stokes's theorem for a cube into [U]
    2. Stokes's theorem for chains into [U]
    3. Examples

    Layer: Differential.
    Dependencies: StokesChain, StokesCube, StokesBoxOn, StokesBox,
    PullbackPartials, PullbackExtDeriv, Pullback, VecInsert, ExtDeriv,
    Forms; Tensor IteratedPartialsOpen, WedgeOne; Measure Integrable,
    IndicatorReal, VecSigma, LebesgueVec, BoxContinuous; Topology Space,
    RealMetric; Analysis OpenVec,
    OpenSubsets; Algebra FreeModule, Matrix; Combinatorics ListSum;
    Reals Axioms, Derived, Ring, Order, Inequalities, Pow; Hierarchy List, FinSets,
    FinNat, Operations, Notations, Projective; HoTT Basics, Types,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space RealMetric.
From Quince.Measure Require Import Integrable IndicatorReal VecSigma LebesgueVec BoxContinuous.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import Forms ExtDeriv Pullback PullbackExtDeriv PullbackPartials
  VecInsert StokesBox StokesBoxOn StokesCube StokesChain.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance BoxContinuous.open_vec.

(** * 1. Stokes's theorem for a cube into [U] *)

Section Cube.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** Sjamaar's Theorem 5.11 for one cube [c] of class [C²] on an open
      [W] containing the unit cube, mapping [W] into the open [U] where
      [w] is of class [C¹]. *)
  Theorem stokes_cube_on {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (W : fvec (R := R) k.+1 -> HProp) (oW : IsOpenVec W)
    (hW : forall y, unit_cube k.+1 y -> W y)
    (c : fvec (R := R) k.+1 -> fvec (R := R) n) (hc : MapsInto W U c)
    (Pc : Fin n -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
    (hPc : forall r, prod (IsIteratedPartialsOn W 2 (fun t => c t r) (Pc r))
                          (PartialsContinuousOn W 2 (Pc r)))
    (w : form n k) (Pw : list (Fin n) -> form n k)
    (hw : IsFormOn U w) (hPw : IsFormPartialsOn U 1 w Pw)
    : let J := fun t r q => Pc r [q] t in
      cube_integral c J (ext_deriv (fun l => Pw [l]))
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * (cube_integral (face c i 1) (face_jacobian J i 1) w
             - cube_integral (face c i 0) (face_jacobian J i 0) w)).
  Proof.
    intro J. unfold cube_integral.
    set (P := pullback_partials c Pc w Pw).
    pose proof (isformpartialson_pullback W oW U oU c hc Pc hPc w Pw hw hPw) as hP.
    transitivity (integral (lebesgue_vec k.+1)
                    (fun t => rind (unit_cube k.+1) t
                              * ext_deriv (fun j => P [j]) t (fun q => fbasis k.+1 q))).
    { apply ap, path_forall. intro t.
      destruct (LEM (unit_cube k.+1 t) _) as [ct | ct];
        [| rewrite (rind_out _ _ ct); ring_paths].
      apply ap.
      exact (ap10 (pullback_ext_deriv_on W oW U oU c hc Pc hPc w Pw hw hPw P hP t (hW t ct))^ _). }
    rewrite (stokes_unit_cube_on W oW hW (pullback c J w) P (isformon_pullback W U c J hc w hw) hP).
    apply sum_fin_ext. intro i. apply ap.
    set (f := fun y => pullback c J w y (fun l => fbasis k.+1 (fskip k i l))).
    pose proof (iscontinuous_clamp f
                  (fun y cy => continuous_at_form_coeff_on W oW _ P hP _ y (hW y cy))) as cf.
    pose proof (Rlt_le_incl _ _ Rlt_0_1) as p01.
    (** On the cube, the faces of [c] read [f] at points of the cube. *)
    assert (e : forall s, 0 ≤ s -> s ≤ 1
               -> (fun t => rind (unit_cube k) t * f (cube_clamp k.+1 (vec_insert k i s t)))
                  = (fun t => rind (unit_cube k) t
                              * pullback (face c i s) (face_jacobian J i s) w t
                                  (fun q => fbasis k q))).
    { intros s s0 s1. apply path_forall. intro t.
      destruct (LEM (unit_cube k t) _) as [ct | ct]; [| rewrite (rind_out _ _ ct); ring_paths].
      rewrite (cube_clamp_id _ _ (unit_cube_vec_insert k i s t ct s0 s1)).
      exact (ap (fun r => _ * r) (pullback_face c J w i s t)^). }
    refine (_ @ integral_face_minus (fun y => f (cube_clamp k.+1 y)) (IsContinuous0 := cf) i
              @ _).
    - apply ap, path_forall. intro t.
      destruct (LEM (unit_cube k t) _) as [ct | ct]; [| rewrite (rind_out _ _ ct); ring_paths].
      rewrite (cube_clamp_id _ _ (unit_cube_vec_insert k i 1 t ct p01 (Rle_refl _))),
        (cube_clamp_id _ _ (unit_cube_vec_insert k i 0 t ct (Rle_refl _) p01)).
      reflexivity.
    - rewrite (e 1 p01 (Rle_refl _)), (e 0 (Rle_refl _) p01). reflexivity.
  Qed.

End Cube.

(** * 2. Stokes's theorem for chains into [U] *)

(** A [(k+1)]-cube of class [C²] on an open [W] containing the unit
    cube, mapping [W] into [U], whose Jacobian is read from its
    partials. *)
Definition IsStokesCubeOn `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp)
  (c : singular_cube n k.+1) : Type
  := {W : fvec (R := R) k.+1 -> HProp & {Pc : Fin n -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R
      & prod (prod (IsOpenVec W) (forall y, unit_cube k.+1 y -> W y))
             (prod (MapsInto W U c.1)
                   (prod (forall r, prod (IsIteratedPartialsOn W 2 (fun t => c.1 t r) (Pc r))
                                         (PartialsContinuousOn W 2 (Pc r)))
                         (c.2 = fun t r q => Pc r [q] t)))}}.

Section Chains.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Theorem stokes_chain_on {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (w : form n k) (Pw : list (Fin n) -> form n k)
    (hw : IsFormOn U w) (hPw : IsFormPartialsOn U 1 w Pw)
    (s : cube_chain n k.+1) (hs : for_all (fun a => IsStokesCubeOn U (snd a)) s)
    : chain_integral s (ext_deriv (fun l => Pw [l])) = chain_integral (chain_boundary s) w.
  Proof.
    induction s as [| [a [c J]] s IH]; [reflexivity |].
    destruct hs as [[W [Pc [[oW hW] [hc [hPc p]]]]] hs]. cbn in hc, hPc, p. destruct p^.
    change (a * cube_integral c (fun t r q => Pc r [q] t) (ext_deriv (fun l => Pw [l]))
            + chain_integral s (ext_deriv (fun l => Pw [l]))
            = chain_integral (chain_scale a (cube_boundary (c; fun t r q => Pc r [q] t))
                              ++ chain_boundary s) w).
    rewrite chain_integral_app, chain_integral_scale, chain_integral_cube_boundary, (IH hs).
    rewrite (stokes_cube_on U oU W oW hW c hc Pc hPc w Pw hw hPw). reflexivity.
  Qed.

End Chains.

(** * 3. Examples *)

(** On all of [R]ⁿ, with [W] all of [R^(k+1)], the data of
    StokesChain's [IsStokesCube] give that of [IsStokesCubeOn]. *)
Example isstokescubeon_full `{Funext} {n k : nat} (c : singular_cube n k.+1)
  (hc : IsStokesCube c)
  : IsStokesCubeOn (fun _ => Build_HProp Unit) c.
Proof.
  destruct hc as [Pc [hPc p]].
  exact ((fun _ => Build_HProp Unit); (Pc; ((isopenvec_full, fun _ _ => tt),
                                            ((fun _ _ => tt), (hPc, p))))).
Qed.
