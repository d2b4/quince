(** A function of a finitely valued sample is measurable. For [h] with
    values in a finite type [D] whose level sets [h = d] are measurable,
    and measurable [g d] for each [d], the map [z ↦ g (h z) z] is
    measurable: the set where it exceeds [t] is the finite union over
    [d] of the level set [h = d] met with the set where [g d] exceeds
    [t]. A finite union is a union over [Fin m], by induction on [m].
    Likewise the maximum over a finite type of measurable maps is
    measurable: it exceeds [t] where one of them does.

    Original; the measurability of a function of a discrete random
    variable, as in FormalML's [rv_qmin1] (QLearn/Tsitsiklis), for the
    statement.

    Contents:
    1. Finite unions
    2. Functions of a finitely valued map
    3. Maxima over a finite type

    Layer: Measure.
    Dependencies: MeasurableReal, SigmaAlgebra, Borel, MeasurableMap;
    Analysis FiniteArgmax; Reals Axioms, Derived, Order; Hierarchy
    Operations, Notations, Orders, HPropLattice, Subsets, FinInduction,
    FinNat, FinSeq, FinSets; Combinatorics FiniteTypes; HoTT Basics,
    Types, Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets FinNat FinInduction FinSeq
  Operations Notations Orders HPropLattice Subsets.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Analysis Require Import FiniteArgmax.
From Quince.Measure Require Import SigmaAlgebra Borel MeasurableMap MeasurableReal.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Select.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}.

  (** * 1. Finite unions *)

  Lemma measurable_fin_exists (m : nat) (U : Fin m -> X -> HProp) (mU : forall j, is_measurable (U j))
    : is_measurable (fun z => Build_HProp (merely {j : Fin m & U j z})).
  Proof.
    induction m as [| m IH].
    - refine (measurable_ext ⊥ _ (fun z e => Empty_rec e) (fun z e => _) measurable_bot).
      strip_truncations. destruct e as [[] _].
    - refine (measurable_ext ((fun z => Build_HProp (merely {j : Fin m & U (inl j) z})) ⊔ U (inr tt)) _ _ _
                (measurable_join _ _ (IH (fun j => U (inl j)) (fun j => mU (inl j))) (mU (inr tt)))).
      + intros z e. strip_truncations. destruct e as [e | e].
        * strip_truncations. destruct e as [j u]. exact (tr (inl j; u)).
        * exact (tr (inr tt; e)).
      + intros z e. strip_truncations. destruct e as [[j | []] u].
        * exact (tr (inl (tr (j; u)))).
        * exact (tr (inr u)).
  Qed.

  (** * 2. Functions of a finitely valued map *)

  Theorem measurable_select {D : Type} `{Finite D} (h : X -> D)
    (mh : forall d, is_measurable (fun z => Build_HProp (h z = d)))
    (g : D -> X -> R) (mg : forall d, IsMeasurableMap (g d))
    : IsMeasurableMap (fun z => g (h z) z).
  Proof.
    apply measurable_real_of_gt. intros t.
    pose proof (merely_equiv_fin D) as e. revert e. refine (Trunc_rec _). intros e.
    refine (measurable_ext (fun z => Build_HProp (merely {j : Fin (fcard D)
                              & Build_HProp (h z = e^-1 j) ⊓ level_gt (g (e^-1 j)) t z})) _ _ _
              (measurable_fin_exists _ _ (fun j => measurable_meet _ _ (mh _) (measurable_real_gt (g (e^-1 j)) t)))).
    - intros z u. strip_truncations. destruct u as [j [p l]]. cbn in p, l. change (t < g (h z) z).
      rewrite p. exact l.
    - intros z l. refine (tr (e (h z); ((eissect e (h z))^, _))). cbn.
      change (t < g (e^-1 (e (h z))) z). rewrite (eissect e (h z)). exact l.
  Qed.

  (** * 3. Maxima over a finite type *)

  Theorem measurable_amax {D : Type} `{Finite D} (g : D -> X -> R) (mg : forall d, IsMeasurableMap (g d))
    (d0 : merely D)
    : IsMeasurableMap (fun z => amax (fun d => g d z) d0).
  Proof.
    apply measurable_real_of_gt. intros t.
    pose proof (merely_equiv_fin D) as e. revert e. refine (Trunc_rec _). intros e.
    refine (measurable_ext (fun z => Build_HProp (merely {j : Fin (fcard D) & level_gt (g (e^-1 j)) t z})) _ _ _
              (measurable_fin_exists _ _ (fun j => measurable_real_gt (g (e^-1 j)) t))).
    - intros z u. revert u. refine (Trunc_rec _). intros [j l].
      exact (Rlt_le_trans _ _ _ l (amax_ge (fun d => g d z) d0 (e^-1 j))).
    - intros z l. refine (Trunc_rec _ (amax_attained (fun d => g d z) d0)).
      intros [d [_ p]]. refine (tr (e d; _)). cbn. rewrite (eissect e d).
      change (t < g d z). rewrite <- p. exact l.
  Qed.

End Select.
