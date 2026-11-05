(** The partials of a differential form on an open set are forms, and
    finite sums of derivatives and of continuous maps. Two maps equal on
    an open set [U] have the same partials at its points, since a
    partial is fixed by the map on a ball. So the partial along [i] of
    the coefficient [z ↦ P u z v] of a multilinear alternating family
    is again multilinear and alternating in [v]: the sum, scalar and
    zero relations the family satisfies on [U] pass to the limit. A
    finite sum over any finite type of derivable or continuous maps is
    derivable or continuous, through an enumeration of the type.

    Original, over [Differential/Forms] and [Analysis/PartialIncrement].

    Contents:
    1. Finite sums of derivatives and of continuous maps
    2. The partials of a form are forms

    Layer: Differential.
    Dependencies: Forms; Tensor IteratedPartialsOpen, Multilinear,
    Alternating; Analysis Derivatives, FrechetDerivative, OpenVec,
    PartialIncrement, LineDerivative, ContinuityVec; Algebra Module,
    FreeModule; Combinatorics ListSum, FiniteTypes, FiniteSum; Reals
    Axioms, Ring; Hierarchy List, FinSets, Operations, Notations,
    Orders, Monoid, Ring, Update; HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Orders Monoid Ring
  Update.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives FrechetDerivative OpenVec PartialIncrement
  LineDerivative ContinuityVec.
From Quince.Tensor Require Import Multilinear Alternating IteratedPartialsOpen.
From Quince.Differential Require Import Forms.

Local Open Scope hierarchy_scope.

(** Sums of reals use the ring's commutative monoid, as in [Tensor/Wedge]. *)
#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Finite sums of derivatives and of continuous maps *)

Section FiniteSums.

  Context `{Funext}.

  Lemma derivable_pt_lim_fsum {X : Type} `{Finite X} (F : X -> R -> R) (L : X -> R) (t : R)
    (h : forall x, derivable_pt_lim (F x) t (L x))
    : derivable_pt_lim (fun s => fsum (fun x => F x s)) t (fsum L).
  Proof.
    refine (Trunc_rec (fun e => _) (merely_equiv_fin X)).
    rewrite (fsum_enum _ e L).
    refine (derivable_pt_lim_ext _ _ _ _ (fun s => (fsum_enum _ e (fun x => F x s))^) _).
    exact (derivable_pt_lim_sum_fin _ _ _ t (fun j => h _)).
  Qed.

  Lemma continuous_at_vec_fsum {X : Type} `{Finite X} {n m : nat}
    (F : X -> fvec (R := R) n -> fvec (R := R) m) (x : fvec n)
    (cF : forall s, continuous_at_vec (F s) x)
    : continuous_at_vec (fun z i => fsum (fun s => F s z i)) x.
  Proof.
    refine (Trunc_rec (fun e => _) (merely_equiv_fin X)).
    assert (q : (fun z (i : Fin m) => fsum (fun s => F s z i))
                = fun z i => sum_fin _ (fun l => F (e^-1 l) z i))
      by (apply path_forall; intro z; apply path_forall; intro i; exact (fsum_enum _ e _)).
    rewrite q. exact (continuous_at_vec_sum (fun l => F (e^-1 l)) x (fun l => cF _)).
  Qed.

End FiniteSums.

(** * 2. The partials of a form are forms *)

Section FormPartials.

  Context `{Funext}.

  (** Two maps equal on [U] have the same partials at points of [U]. *)
  Lemma rpartial_unique_on {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f g : fvec (R := R) n -> R) (y : fvec n) (u : U y) (i : Fin n) (l l' : R)
    (hfg : forall z, U z -> f z = g z) (hf : rpartial f y i l) (hg : rpartial g y i l')
    : l = l'.
  Proof.
    refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
    exact (uniqueness_limite _ 0 _ _
             (rpartial_local f g y i l r pr (fun k hk => hfg _ (hr k hk)) hf) hg).
  Qed.

  Lemma isformon_partials {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (w : form n k) (P : list (Fin n) -> form n k) (hw : IsFormOn U w)
    (hP : IsFormPartialsOn U K w P)
    : forall u, (length u <= K)%nat -> IsFormOn U (P u).
  Proof.
    intro u; induction u as [| i u IH]; intros hl y uy.
    - assert (e : P nil y = w y)
        by (apply path_forall; intro v; exact (fst (fst (hP v)) y uy)).
      rewrite e. exact (hw y uy).
    - pose (d := fun v => snd (fst (hP v)) u hl y uy i).
      pose (hu := fun z (uz : U z) => IH (leq_succ_l hl) z uz).
      split.
      + constructor.
        * intros v a p q.
          refine (rpartial_unique_on U oU _
                    (fun z => P u z (update v a p) + P u z (update v a q)) y uy i _ _ _ (d _)
                    (derivable_pt_lim_plus _ _ 0 _ _ (d _) (d _))).
          intros z uz.
          exact (@multilinear_plus R k (fun _ => fvec n) _ _ R _ _ (P u z) (fst (hu z uz))
                   v a p q).
        * intros v a r p.
          refine (rpartial_unique_on U oU _ (fun z => r * P u z (update v a p)) y uy i _ _ _
                    (d _) (derivable_pt_lim_scal r _ 0 _ (d _))).
          intros z uz.
          exact (@multilinear_scalar R k (fun _ => fvec n) _ _ R _ _ (P u z) (fst (hu z uz))
                   v a r p).
      + intros v a b nab e.
        refine (rpartial_unique_on U oU _ (fun _ => 0) y uy i _ _ _ (d v)
                  (derivable_pt_lim_const 0 0)).
        intros z uz. exact (@alternating_eq _ _ _ _ (P u z) (snd (hu z uz)) v a b nab e).
  Qed.

End FormPartials.
