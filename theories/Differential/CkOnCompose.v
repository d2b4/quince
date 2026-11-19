(** Products and composition of [Cᵏ] maps on an open subset [U] of
    [Rⁿ], for Differential/CkOn's [IsCkOn] and [IsCkMapOn]. Under
    [ExcludedMiddle], which Analysis/OpenSubsets' derivative from
    continuous partials uses: a [C^{K+1}] map is continuous on [U]
    ([isckon_continuous]); products of [Cᴷ] maps are [Cᴷ]
    ([isckon_mult]), by the Leibniz rule [∂ⱼ(f g) = (∂ⱼ f) g + f (∂ⱼ g)]
    ([rpartial_mult]) and induction on [K]; and for [f] [Cᴷ] on [U]
    mapping it into an open [V] and [g] [Cᴷ] on [V], [g ∘ f] is [Cᴷ] on
    [U] ([isckon_compose]), by induction on [K] with
    [∂ⱼ(g ∘ f) = Σₗ (∂ₗ g ∘ f) ∂ⱼ fₗ], whose [∂ₗ g ∘ f] is [Cᴷ] by the
    induction hypothesis (Sjamaar's Theorem B.2). The file defines
    nothing, so it has no examples.

    Original, following Sjamaar, *Manifolds and Differential Forms*,
    revised edition (2017), Theorem B.2 (p. 148), for composition: the
    maps are total on [Rⁿ] and [Rᵐ] with [MapsInto U V f], where
    Sjamaar's [φ : U → V] and [ψ] are defined on [U] and [V] only, and
    his formula [D(ψ ∘ φ)(x) = Dψ(φ(x)) Dφ(x)] is used in the partials
    form of Analysis/OpenSubsets' [rpartial_compose_on].

    Contents:
    1. The Leibniz rule
    2. Products and composition

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteDecidable.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives FrechetDerivative OpenVec PartialIncrement
  DirectionalDerivative ContinuityVec OpenSubsets.
From Quince.Differential Require Import CkOn.

Local Open Scope hierarchy_scope.

(** * 1. The Leibniz rule *)

Section Leibniz.

  (** The Leibniz rule for one partial. *)
  Lemma rpartial_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (f g : fvec (R := R) n -> R) (y : fvec n) (j : Fin n)
    (l m : R) (hf : rpartial f y j l) (hg : rpartial g y j m)
    : rpartial (fun z => f z * g z) y j (l * g y + f y * m).
  Proof.
    pose proof (derivable_pt_lim_mult _ _ 0 l m hf hg) as hp.
    assert (e : y + scalar 0 (fbasis n j) = y).
    { apply path_forall; intro i. change (y i + 0 * fbasis n j i = y i :> R). cring_paths. }
    cbn beta in hp. rewrite e in hp. exact hp.
  Qed.

End Leibniz.

(** * 2. Products and composition *)

Section CkOnLEM.

  (** A [C^{K+1}] map is continuous at each point of [U], as a map into
      [R¹]: its first partials are continuous there. *)
  Lemma isckon_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (hf : IsCkOn U (S K) f)
    : forall y, U y -> continuous_at_vec (fun z (_ : Fin 1) => f z) y.
  Proof.
    intros y u. pose proof (partials_of_isckon U oU K f hf) as hD. strip_truncations.
    destruct hD as [D [hD hc]].
    exact (continuous_of_partials_on U oU (fun z (_ : Fin 1) => f z) (fun z _ j => D j z)
             (fun y u _ j => hD y u j) (fun y u _ => hc y u) y u).
  Qed.

  Lemma isckmapon_continuous `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> fvec (R := R) m) (hf : IsCkMapOn U (S K) f)
    : forall y, U y -> continuous_at_vec f y.
  Proof.
    intros y u.
    pose proof (finite_choice _ (fun _ => tt) (fun i => partials_of_isckon U oU K _ (hf i)))
      as hD.
    strip_truncations.
    exact (continuous_of_partials_on U oU f (fun z i j => (hD i).1 j z)
             (fun y u i j => fst (hD i).2 y u j) (fun y u i => snd (hD i).2 y u) y u).
  Qed.

  (** Products: [∂ⱼ(f g) = (∂ⱼ f) g + f (∂ⱼ g)], whose two terms are
      [Cᴷ] by the induction hypothesis. *)
  Theorem isckon_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (f g : fvec (R := R) n -> R) (hf : IsCkOn U K f) (hg : IsCkOn U K g)
    : IsCkOn U K (fun y => f y * g y).
  Proof.
    revert f g hf hg. induction K as [| K IH]; intros f g hf hg; [exact (isckon_zero U _)|].
    pose proof (isckon_continuous U oU K f hf) as cf0.
    pose proof (isckon_continuous U oU K g hg) as cg0.
    pose proof (partials_of_isckon U oU K f hf) as hDf.
    pose proof (partials_of_isckon U oU K g hg) as hDg.
    strip_truncations. destruct hDf as [Df [hDf cf]], hDg as [Dg [hDg cg]].
    apply (isckon_of_partials U oU K _ (fun j z => Df j z * g z + f z * Dg j z)).
    - intros y u j. exact (rpartial_mult f g y j _ _ (hDf y u j) (hDg y u j)).
    - intros y u.
      refine (transport (fun F => continuous_at_vec F y) _
                (continuous_at_vec_plus (fun z j => g z * Df j z) (fun z j => f z * Dg j z) y
                   (continuous_at_vec_scale g _ y (cg0 y u) (cf y u))
                   (continuous_at_vec_scale f _ y (cf0 y u) (cg y u)))).
      apply path_forall; intro z; apply path_forall; intro j.
      change (g z * Df j z + f z * Dg j z = Df j z * g z + f z * Dg j z :> R). cring_paths.
    - intro j.
      exact (isckon_plus U oU K _ _
               (IH _ _ (partials_isckon U oU K f (tr hf) Df hDf j) (isckon_le U K g (tr hg)))
               (IH _ _ (isckon_le U K f (tr hf)) (partials_isckon U oU K g (tr hg) Dg hDg j))).
  Qed.

  (** Composition (Sjamaar's Theorem B.2): [g ∘ f] is [Cᴷ] on [U] for
      [f] [Cᴷ] on [U] mapping it into [V] and [g] [Cᴷ] on [V]. Its
      partials are [Σₗ (∂ₗ g ∘ f) ∂ⱼ fₗ]; [∂ₗ g ∘ f] is [Cᴷ] by the
      induction hypothesis, [∂ⱼ fₗ] since [fₗ] is [C^{K+1}]. *)
  Theorem isckon_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (K : nat)
    (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> R)
    (hfU : MapsInto U V f) (hf : IsCkMapOn U K f) (hg : IsCkOn V K g)
    : IsCkOn U K (fun z => g (f z)).
  Proof.
    revert f g hfU hf hg.
    induction K as [| K IH]; intros f g hfU hf hg; [exact (isckon_zero U _)|].
    pose proof (isckmapon_continuous U oU K f hf) as cf0.
    pose proof (finite_choice _ (fun _ => tt) (fun i => partials_of_isckon U oU K _ (hf i)))
      as hDf.
    pose proof (partials_of_isckon V oV K g hg) as hDg.
    strip_truncations. destruct hDg as [Dg [hDg cg]].
    set (Df := fun i => (hDf i).1).
    apply (isckon_of_partials U oU K _ (fun j z => sum_fin m (fun l => Dg l (f z) * Df l j z))).
    - intros y u j.
      exact (rpartial_compose_on U oU V oV f g hfU (fun z i j => Df i j z) (fun z l => Dg l z)
               (fun y u i j => fst (hDf i).2 y u j) (fun y u i => snd (hDf i).2 y u)
               hDg cg y u j).
    - intros y u. refine (continuous_at_vec_sum (fun l z j => Dg l (f z) * Df l j z) y _).
      intro l.
      exact (continuous_at_vec_scale (fun z => Dg l (f z)) _ y
               (continuous_at_vec_compose f (fun w (_ : Fin 1) => Dg l w) y (cf0 y u)
                  (continuous_at_vec_coord _ (f y) l (cg (f y) (hfU y u))))
               (snd (hDf l).2 y u)).
    - intro j. apply (isckon_sum U oU K). intro l. apply (isckon_mult U oU K).
      + exact (IH f (Dg l) hfU (isckmapon_le U K f hf)
                 (partials_isckon V oV K g (tr hg) Dg hDg l)).
      + exact (partials_isckon U oU K _ (hf l) (Df l) (fst (hDf l).2) j).
  Qed.

  Theorem isckmapon_compose `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (K : nat)
    (f : fvec (R := R) n -> fvec (R := R) m) (g : fvec (R := R) m -> fvec (R := R) k)
    (hfU : MapsInto U V f) (hf : IsCkMapOn U K f) (hg : IsCkMapOn V K g)
    : IsCkMapOn U K (fun z => g (f z)).
  Proof. intro i. exact (isckon_compose U oU V oV K f (fun w => g w i) hfU hf (hg i)). Qed.

End CkOnLEM.
